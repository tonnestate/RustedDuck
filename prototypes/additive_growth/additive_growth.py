"""PNP-001 directive 2026-12-01: additive growth R_{i+1} = R_i ∪ (R_i + a_i) over F_3^m, stabilizers, quotients.
Positive Exact-One: column a_i = clause incidence of variable i (multiplicity mod 3), b = all-ones. SAT <=> b in R_n.
Vectors are ints with 3-bit slots per coordinate (values 0..2)."""
import sys, json, random, itertools, time, statistics
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from exact_one_proof_dpll import solve as dpll

class V3:
    def __init__(s, m):
        s.m = m
        s.M1 = sum(1 << (3*k) for k in range(m))
    def add(s, x, y):
        z = x + y                                   # slot values 0..4
        ge3 = ((z >> 2) & s.M1) | (z & (z >> 1) & s.M1)  # 1 where slot >= 3
        return z - 3 * ge3
    def neg(s, x):                                  # -x = 2x
        return s.add(x, x)
    def vec(s, coords):
        v = 0
        for k, c in coords.items(): v += (c % 3) << (3*k)
        return v

def columns(nv, cls):
    col = [dict() for _ in range(nv)]
    for j, c in enumerate(cls):
        for u in c: col[u][j] = col[u].get(j, 0) + 1
    return col

def stabilizer(sp, R, H):
    """H(R) given a known subgroup H ⊆ H(R) (monotone along growth). Returns list of generators' span as a set."""
    Rl = list(R); sample = Rl[:64] if len(Rl) > 64 else Rl
    Hs = set(H); new = True
    while new:
        new = False
        for h in R:
            if h in Hs: continue
            if all(sp.add(r, h) in R for r in sample) and all(sp.add(r, h) in R for r in Rl):
                # close span(H ∪ {h})
                gen = [h, sp.neg(h)]; add = set()
                for g in gen:
                    for x in Hs: add.add(sp.add(x, g))
                Hs |= add; new = True
                break
    return Hs

def grow(sp, cols, order, cap=2_000_000, track=True):
    """explicit growth with stabilizer chain. Returns stats or None if cap exceeded."""
    R = {0}; H = {0}; cost_q = 0; max_q = 1; max_R = 1; dims = []
    for i in order:
        a = cols[i]
        R = R | {sp.add(r, a) for r in R}
        if len(R) > cap: return None
        if track and len(R) <= 60000:
            H = stabilizer(sp, R, H)
        q = len(R) // len(H)
        cost_q += q; max_q = max(max_q, q); max_R = max(max_R, len(R))
        dims.append(round(__import__("math").log(len(H), 3)))
    return {"R": len(R), "dimH": dims[-1] if dims else 0, "max_quot": max_q, "sum_quot": cost_q, "max_R": max_R,
            "Rset": R, "dims": dims}

def analyse(name, nv, cls, orders=("given", "maxdeg", "reverse", "rand1", "rand2")):
    m = len(cls); sp = V3(m); col = columns(nv, cls)
    cols = [sp.vec(c) for c in col]
    b = sp.vec({j: 1 for j in range(m)})
    deg = [len(c) for c in col]
    ords = {"given": list(range(nv)), "reverse": list(range(nv))[::-1],
            "maxdeg": sorted(range(nv), key=lambda u: -deg[u])}
    rng = random.Random(hash(name) & 0xffff)
    for k in ("rand1", "rand2"):
        o = list(range(nv)); rng.shuffle(o); ords[k] = o
    out = {"name": name, "n": nv, "m": m, "assign": 2**nv}
    ref, _ = dpll(nv, cls, ())
    out["sat_ref"] = ref[0] == "SAT"
    best = None
    for k in orders:
        g = grow(sp, cols, ords[k])
        if g is None: out[k] = "cap"; continue
        out[k] = {x: g[x] for x in ("R", "dimH", "max_quot", "sum_quot", "max_R")}
        out["sat_R"] = b in g["Rset"]
        if best is None or g["max_quot"] < best: best = g["max_quot"]
    # meet in the middle (bidirectional): b in R_A + R_B  <=> exists r in R_A with b - r in R_B
    h = nv // 2; A = grow(sp, cols, list(range(h)), track=False); B = grow(sp, cols, list(range(h, nv)), track=False)
    if A and B:
        out["mitm"] = len(A["Rset"]) + len(B["Rset"])
        out["sat_mitm"] = any(sp.add(b, sp.neg(r)) in B["Rset"] for r in A["Rset"])
    out["best_max_quot"] = best
    return out

if __name__ == "__main__":
    tests = []
    # exactness of addition
    sp = V3(5)
    for _ in range(2000):
        x = [random.randrange(3) for _ in range(5)]; y = [random.randrange(3) for _ in range(5)]
        assert sp.add(sp.vec(dict(enumerate(x))), sp.vec(dict(enumerate(y)))) == sp.vec({k: (x[k]+y[k]) % 3 for k in range(5)})
    print("F3 slot arithmetic checked")
