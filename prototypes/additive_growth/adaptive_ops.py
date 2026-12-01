"""Adaptive selection of algebraic operators inside a complete DPLL (positive 1-in-3).

Two strictly separated layers:
  1. APPLICABILITY (mathematics, exact): can the operator close this node at all?
     F_p linear certificate needs a weighted row combination with all variable coefficients 0 mod p.
     A row holding a variable whose coefficient is nonzero mod p in no other remaining row must get weight 0,
     so it is peeled; repeat. Empty core  =>  no certificate exists (exact; no Gauss needed).
     On a nonempty core Gauss decides: certificate  <=>  rank(A_core) < rank([A_core | b]).
  2. ECONOMICS (policy, heuristic): given applicability, is running the operator worth its cost here?
     Per structure class: hit rate (Laplace), mean check cost, mean subtree time saved on a hit.
     Run iff  explore  or  P(hit) * saved > cost.

Completeness: the classical branching is never skipped; an operator only closes a node with a certificate
that the independent checker (exact_one_proof_dpll.check) verifies. Skipping an operator never changes an answer.
Transfer: Operator (applicable/run) and Policy (decide/update) only see features, costs and outcomes.
"""
import sys, time, random, statistics, math
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from exact_one_proof_dpll import check as check_proof, reduce3


def residual(cls, val, p):
    rows = []
    for i, c in enumerate(cls):
        free = [u for u in c if val[u] == -1]
        if not free:
            continue
        co = {}
        for u in free:
            co[u] = (co.get(u, 0) + 1) % p
        co = {u: k for u, k in co.items() if k}
        rows.append((co, (1 - sum(val[u] == 1 for u in c)) % p, i))
    return rows


def peel_core(rows):
    """exact applicability filter: remove rows that contain a variable occurring in no other remaining row"""
    occ = {}
    for r, (co, _, _) in enumerate(rows):
        for u in co:
            occ.setdefault(u, set()).add(r)
    alive = set(range(len(rows)))
    stack = [u for u, s in occ.items() if len(s) == 1]
    while stack:
        u = stack.pop()
        if len(occ[u]) != 1:
            continue
        (r,) = occ[u]
        alive.discard(r)
        for w in rows[r][0]:
            occ[w].discard(r)
            if len(occ[w]) == 1:
                stack.append(w)
    core = [rows[r] for r in sorted(alive)]
    trivial = [row for row in core if not row[0] and row[1]]       # 0 = nonzero: immediate certificate
    return core, trivial


def gauss(rows, p):
    """returns (certificate weights or None, rank of coefficient matrix)"""
    piv = {}
    for co, r, i in rows:
        co = dict(co); comb = {i: 1}
        while co:
            k = min(co)
            if k not in piv:
                break
            pco, pr, pcomb = piv[k]; f = co[k] * pow(pco[k], p - 2, p) % p
            for d, src in ((co, pco), (comb, pcomb)):
                for kk, vv in src.items():
                    nv = (d.get(kk, 0) - f * vv) % p
                    if nv: d[kk] = nv
                    else: d.pop(kk, None)
            r = (r - f * pr) % p
        if co:
            piv[min(co)] = (co, r, comb)
        elif r:
            return comb, len(piv)
    return None, len(piv)


class LinOp:
    """F_p linear certificate operator"""
    def __init__(self, p): self.p = p; self.name = f"F{p}"

    def applicable(self, cls, val):
        rows = residual(cls, val, self.p)
        core, trivial = peel_core(rows)
        vars_core = {u for co, _, _ in core for u in co}
        feats = {"rows": len(rows), "core_rows": len(core), "core_vars": len(vars_core),
                 "excess": len(core) - len(vars_core)}
        return bool(core), feats, (core, trivial)

    def run(self, data):
        core, trivial = data
        if trivial:
            return {trivial[0][2]: 1}, None
        cert, rank = gauss(core, self.p)
        return cert, rank


def bucket(x): return 0 if x <= 0 else int(math.log2(x)) + 1


class Policy:
    """economic decision per (operator, structure class); knows nothing about the mathematics"""
    def __init__(self, explore=3):
        self.explore = explore; self.stats = {}

    def key(self, op, f):
        return (op.name, bucket(f["core_rows"]), (f["excess"] > 0) - (f["excess"] < 0))

    def decide(self, op, f, saved_est):
        s = self.stats.get(self.key(op, f))
        if s is None or s["n"] < self.explore:
            return True
        p_hit = (s["hits"] + 1) / (s["n"] + 2)
        return p_hit * saved_est > s["cost"] / s["n"]

    def update(self, op, f, cost, hit):
        s = self.stats.setdefault(self.key(op, f), {"n": 0, "hits": 0, "cost": 0.0})
        s["n"] += 1; s["hits"] += hit; s["cost"] += cost


def solve(n, cls, mode="classic", ops=(), policy=None):
    """mode: classic | always | adaptive. Returns (proof, stats)."""
    occ = [[] for _ in range(n)]
    for i, c in enumerate(cls):
        for v in set(c): occ[v].append(i)
    val = [-1] * n
    st = {"nodes": 0, "closed": {}, "checks": 0, "applicable": 0, "check_time": 0.0, "gate_time": 0.0, "gates": 0}
    sub_time = {}
    gate_next, miss = {}, {}                        # gate back-off: after j consecutive empty cores wait 2^j nodes                                   # depth bucket -> EMA of subtree time (saved-time estimate)

    def prop(v0, b0):
        forced, stack = [], [(v0, b0, None)]
        while stack:
            v, b, why = stack.pop()
            if val[v] == b: continue
            if val[v] != -1: return forced, why
            val[v] = b; forced.append((v, b, why))
            for ci in occ[v]:
                c = cls[ci]; ones = sum(val[u] == 1 for u in c); free = [u for u in c if val[u] == -1]
                if ones > 1 or (ones == 0 and not free): return forced, ci
                if ones == 1: stack += [(u, 0, ci) for u in set(free)]
                elif len(free) == 1: stack.append((free[0], 1, ci))
        return forced, None

    def rec(depth):
        st["nodes"] += 1; t_in = time.perf_counter()
        if mode != "classic":
            for op in ops:
                if mode == "always_full":                     # permanent check without the applicability gate
                    t = time.perf_counter(); cert, _ = gauss(residual(cls, val, op.p), op.p); dt = time.perf_counter() - t
                    st["checks"] += 1; st["check_time"] += dt
                    if cert is not None:
                        st["closed"][op.name] = st["closed"].get(op.name, 0) + 1
                        return ("LIN", op.p, cert)
                    continue
                if mode == "adaptive" and st["nodes"] < gate_next.get(op.name, 0):
                    continue                                  # economic back-off of the gate itself
                t = time.perf_counter()
                ok, f, data = op.applicable(cls, val)
                st["gate_time"] += time.perf_counter() - t; st["gates"] += 1
                if mode == "adaptive":
                    miss[op.name] = 0 if ok else miss.get(op.name, 0) + 1
                    gate_next[op.name] = st["nodes"] + (2 ** miss[op.name] if miss[op.name] else 0)
                if not ok:
                    continue                                  # mathematically excluded: no cost beyond the gate
                st["applicable"] += 1
                if mode == "adaptive" and not policy.decide(op, f, sub_time.get(bucket(depth), 0.0)):
                    continue
                t = time.perf_counter(); cert, _ = op.run(data); dt = time.perf_counter() - t
                st["checks"] += 1; st["check_time"] += dt
                if policy: policy.update(op, f, dt, cert is not None)
                if cert is not None:
                    st["closed"][op.name] = st["closed"].get(op.name, 0) + 1
                    return ("LIN", op.p, cert)
        free = [v for v in range(n) if val[v] == -1]
        if not free: return ("SAT", val[:])
        v = max(free, key=lambda u: len(occ[u])); kids = []
        for b in (1, 0):
            forced, bad = prop(v, b)
            end = ("CONFLICT", bad) if bad is not None else rec(depth + 1)
            for u, _, _ in forced: val[u] = -1
            if end[0] == "SAT": return end
            kids.append((b, forced[1:], end))
        d = bucket(depth); el = time.perf_counter() - t_in
        sub_time[d] = el if d not in sub_time else 0.8 * sub_time[d] + 0.2 * el
        return ("SPLIT", v, kids[1], kids[0])
    return rec(0), st


def run_all(name, n, cls):
    res = {}
    for mode in ("classic", "always_full", "always", "adaptive"):
        ops = (LinOp(2), LinOp(3)); pol = Policy() if mode == "adaptive" else None
        t = time.perf_counter(); pf, st = solve(n, cls, mode, ops, pol); dt = time.perf_counter() - t
        assert check_proof(n, cls, pf), (name, mode)
        res[mode] = (pf[0] == "SAT", dt, st)
    assert len({r[0] for r in res.values()}) == 1, name
    return res


if __name__ == "__main__":
    # exactness of the gate: core empty => Gauss finds no certificate (random small systems)
    random.seed(1)
    for _ in range(3000):
        p = random.choice((2, 3)); nv = random.randint(3, 7)
        rows = []
        for i in range(random.randint(1, 8)):
            co = {}
            for u in random.sample(range(nv), random.randint(1, 3)):
                k = random.randint(1, p - 1); co[u] = k
            rows.append((co, random.randint(0, p - 1), i))
        core, triv = peel_core(rows)
        full, _ = gauss(rows, p)
        assert (full is not None) == (bool(triv) or (bool(core) and gauss(core, p)[0] is not None))
    print("gate exactness: 3000 random systems, core-Gauss == full-Gauss")

    K4 = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
    r = run_all("K4", 4, K4)
    for m, (s, dt, st) in r.items(): print(f"K4 {m}: sat={s} nodes={st['nodes']} closed={st['closed']}")
    assert r["adaptive"][2]["nodes"] == 1 and r["adaptive"][2]["closed"].get("F3") == 1

    rnd = lambda n, m: [tuple(x*random.choice((1,-1)) for x in random.sample(range(1,n+1),3)) for _ in range(m)]
    def embed_k4(n, ratio):                       # satisfiable-ish random part + one K4 block on fresh vars
        nv, c = reduce3(n, rnd(n, round(ratio*n))); a = nv
        return nv + 4, c + [(a,a+1,a+2),(a,a+1,a+3),(a,a+2,a+3),(a+1,a+2,a+3)]
    random.seed(5)
    families = [("random 4.26", lambda n: reduce3(n, rnd(n, round(4.26*n))), (20, 30, 40, 50)),
                ("random 5.5", lambda n: reduce3(n, rnd(n, round(5.5*n))), (20, 30, 40, 50)),
                ("random 3.0 + K4", lambda n: embed_k4(n, 3.0), (20, 30, 40))]
    M = ("classic", "always_full", "always", "adaptive")
    print("\nfamily n | time ms median: classic / always_full / always(gated) / adaptive | nodes | closed full/gated/adaptive | checks full/gated/adaptive | adaptive overhead share")
    for fam, gen, ns in families:
        for n in ns:
            rows = []
            for _ in range(7):
                nv, cls = gen(n); rows.append(run_all(fam, nv, cls))
            med = lambda m, f: statistics.median(f(r[m]) for r in rows)
            T = {m: med(m, lambda x: x[1]) * 1e3 for m in M}
            N = {m: med(m, lambda x: x[2]["nodes"]) for m in M}
            cl = {m: sum(sum(r[m][2]["closed"].values()) for r in rows) for m in M[1:]}
            ck = {m: sum(r[m][2]["checks"] for r in rows) for m in M[1:]}
            share = sum(r["adaptive"][2]["check_time"] + r["adaptive"][2]["gate_time"] for r in rows) / sum(r["adaptive"][1] for r in rows)
            print(f"{fam} n={n} | " + " / ".join(f"{T[m]:.0f}" for m in M) + " | " + "/".join(f"{N[m]:.0f}" for m in M)
                  + " | " + "/".join(str(cl[m]) for m in M[1:]) + " | " + "/".join(str(ck[m]) for m in M[1:]) + f" | {share:.0%} | gates gated/adaptive " + str(sum(r['always'][2]['gates'] for r in rows)) + "/" + str(sum(r['adaptive'][2]['gates'] for r in rows)), flush=True)
