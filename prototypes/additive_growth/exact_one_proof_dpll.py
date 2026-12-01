"""Positive 1-in-3 DPLL that returns a checkable proof object; F2/F3 linear certificates; independent checker.
proof   := ("SAT", assignment) | refute
refute  := ("LIN", p, {clause: weight}) | ("SPLIT", v, branch0, branch1)
branch  := (b, [(var, val, reason_clause)...], end)    # decision v=b, then forced values in derivation order
end     := ("CONFLICT", clause) | refute
"""
import random, statistics, time, itertools

def lin_cert(rows, p):
    """Gaussian elimination mod p with clause-weight tracking. rows: (coef dict, rhs, clause id). Returns weights or None."""
    piv = {}
    for co, r, i in rows:
        co = {k: v % p for k, v in co.items() if v % p}; comb = {i: 1}
        while co:
            k = min(co)
            if k not in piv: break
            pco, pr, pcomb = piv[k]; f = co[k] * pow(pco[k], p - 2, p) % p
            for d, src in ((co, pco), (comb, pcomb)):
                for kk, vv in src.items():
                    nv = (d.get(kk, 0) - f * vv) % p
                    if nv: d[kk] = nv
                    else: d.pop(kk, None)
            r = (r - f * pr) % p
        if co: piv[min(co)] = (co, r, comb)
        elif r: return comb
    return None

def solve(n, cls, primes=(), on_node=None):
    occ = [[] for _ in range(n)]
    for i, c in enumerate(cls):
        for v in set(c): occ[v].append(i)
    val = [-1] * n; st = {"nodes": 0, "lin": 0}
    def prop(v0, b0):
        """returns (forced list, conflict clause or None); undoing is the caller's job via the forced list"""
        forced, stack = [], [(v0, b0, None)]
        while stack:
            v, b, why = stack.pop()
            if val[v] == b: continue
            if val[v] != -1: return forced, why            # why is violated now
            val[v] = b; forced.append((v, b, why))
            for ci in occ[v]:
                c = cls[ci]; ones = sum(val[u] == 1 for u in c); free = [u for u in c if val[u] == -1]
                if ones > 1 or (ones == 0 and not free): return forced, ci
                if ones == 1: stack += [(u, 0, ci) for u in set(free)]
                elif len(free) == 1: stack.append((free[0], 1, ci))
        return forced, None
    def residual(p):
        rows = []
        for i, c in enumerate(cls):
            free = [u for u in c if val[u] == -1]
            if not free: continue
            co = {}
            for u in free: co[u] = co.get(u, 0) + 1
            rows.append((co, (1 - sum(val[u] == 1 for u in c)) % p, i))
        return rows
    def rec():
        st["nodes"] += 1
        if on_node: on_node({v: val[v] for v in range(n) if val[v] != -1})
        for p in primes:
            w = lin_cert(residual(p), p)
            if w is not None: st["lin"] += 1; return ("LIN", p, w)
        free = [v for v in range(n) if val[v] == -1]
        if not free: return ("SAT", val[:])
        v = max(free, key=lambda u: len(occ[u])); kids = []
        for b in (1, 0):
            forced, bad = prop(v, b)
            end = ("CONFLICT", bad) if bad is not None else rec()
            for u, _, _ in forced: val[u] = -1
            if end[0] == "SAT": return end
            kids.append((b, forced[1:], end))          # forced[0] is the decision itself
        return ("SPLIT", v, kids[1], kids[0])          # branch for v=0, branch for v=1
    return rec(), st

# ---------- independent checker: only the clauses and the proof ----------
def check(n, cls, proof):
    if proof[0] == "SAT":
        a = proof[1]; return all(sum(a[u] for u in c) == 1 for c in cls)
    def ref(a, r):
        if r[0] == "LIN":
            _, p, w = r; co = {}; rhs = 0
            for ci, wt in w.items():
                rhs += wt
                for u in cls[ci]:
                    if u in a: rhs -= wt * a[u]
                    else: co[u] = (co.get(u, 0) + wt) % p
            return all(x == 0 for x in co.values()) and rhs % p != 0
        _, v, br0, br1 = r
        return v not in a and all(branch(a, v, b, fl, end) for (b, fl, end), want in ((br0, 0), (br1, 1)) if b == want) \
            and br0[0] == 0 and br1[0] == 1
    def branch(a, v, b, fl, end):
        a = dict(a); a[v] = b
        for u, x, ci in fl:                             # each forced value must follow from its clause under a
            c = cls[ci]; ones = sum(a.get(t) == 1 for t in c); free = [t for t in c if t not in a]
            if u in a: return False
            if x == 0 and not (ones == 1 and u in free): return False
            if x == 1 and not (ones == 0 and free == [u]): return False
            a[u] = x
        if end[0] == "CONFLICT":
            c = cls[end[1]]; ones = sum(a.get(t) == 1 for t in c)
            return ones > 1 or (ones == 0 and all(t in a for t in c))
        return ref(a, end)
    return ref({}, proof)

def size(r, memo=None):
    """(tree size, distinct textually identical subproofs). Sharing is only an upper bound: a reused subproof must be re-checked in its context."""
    seen = set()
    def walk(r):
        key = repr(r); new = key not in seen; seen.add(key)
        if r[0] == "LIN": return 1 + len(r[2])
        _, v, *brs = r; t = 1
        for b, fl, end in brs: t += 1 + len(fl) + (1 if end[0] == "CONFLICT" else walk(end))
        return t
    t = walk(r)
    def distinct(r, s):
        k = repr(r)
        if k in s: return 0
        s.add(k)
        if r[0] == "LIN": return 1 + len(r[2])
        return 1 + sum(1 + len(fl) + (1 if e[0] == "CONFLICT" else distinct(e, s)) for b, fl, e in r[2:])
    return t, distinct(r, set())

def reduce3(n, cl):
    nv = 2*n + 2; Z, T = 2*n, 2*n+1
    out = [(Z, Z, T)] + [(i, n+i, Z) for i in range(n)]
    lit = lambda l: (abs(l)-1) if l > 0 else n + abs(l) - 1
    for (p, q, r) in cl:
        a, b, c, d = nv, nv+1, nv+2, nv+3; nv += 4
        out += [(lit(-p), a, b), (b, lit(q), c), (c, d, lit(-r))]
    return nv, out

if __name__ == "__main__":
    K4 = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
    for pr in ((), (2,), (2, 3)):
        pf, st = solve(4, K4, pr); print("K4 primes", pr, pf[0], "nodes", st["nodes"], "size", size(pf) if pf[0] != "SAT" else "-", "check", check(4, K4, pf))
    print("K4 F3 proof:", solve(4, K4, (2, 3))[0])
    # checker negative tests: tampered proofs must be rejected
    pf, _ = solve(4, K4, (3,)); bad = ("LIN", 3, {0: 1, 1: 1, 2: 1}); assert check(4, K4, pf) and not check(4, K4, bad)
    pf, _ = solve(4, K4, ()); assert check(4, K4, pf)
    _, v, b0, b1 = pf; assert not check(4, K4, ("SPLIT", v, b0, b0))
    # brute-force cross-check on small reduced instances
    random.seed(5)
    rnd = lambda n, m: [tuple(x*random.choice((1,-1)) for x in random.sample(range(1,n+1),3)) for _ in range(m)]
    for _ in range(40):
        n = 6; cl = rnd(n, 30); nv, c = reduce3(n, cl)
        truth = any(all(any((s[abs(l)-1] if l > 0 else 1-s[abs(l)-1]) for l in cc) for cc in cl) for s in itertools.product((0,1), repeat=n))
        for pr in ((), (2, 3)):
            pf, _ = solve(nv, c, pr); assert (pf[0] == "SAT") == truth and check(nv, c, pf)
    print("40 instances: answers = brute force, all proofs checked")
    for ratio in (4.26, 5.5):
        for n in (20, 30, 40, 50):
            rows = {(): [], (2, 3): []}
            for _ in range(9):
                nv, c = reduce3(n, rnd(n, round(ratio*n)))
                for pr in rows:
                    t = time.perf_counter(); pf, st = solve(nv, c, pr); dt = time.perf_counter() - t
                    ok = check(nv, c, pf)
                    rows[pr].append((pf[0] == "SAT", st["nodes"], st["lin"], dt, size(pf) if pf[0] != "SAT" else None, ok))
            def med(pr, k): return statistics.median(r[k] for r in rows[pr])
            uns = [r for r in rows[()] if not r[0]]
            assert [r[0] for r in rows[()]] == [r[0] for r in rows[(2,3)]] and all(r[5] for pr in rows for r in rows[pr])
            line = f"ratio {ratio} n={n}: unsat {len(uns)}/9 | nodes plain {med((),1):.0f} / +F2F3 {med((2,3),1):.0f} | lin-closed {sum(r[2] for r in rows[(2,3)])} | time plain {med((),3)*1e3:.1f}ms / +F2F3 {med((2,3),3)*1e3:.1f}ms"
            if uns: line += f" | unsat proof size tree/distinct median {statistics.median(r[4][0] for r in uns):.0f}/{statistics.median(r[4][1] for r in uns):.0f}"
            print(line + " | all proofs checked", flush=True)
