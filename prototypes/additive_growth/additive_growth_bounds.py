"""Check: 2^r <= |R| <= min(2^n, 3^r), r = rank_F3(A);  |R/H| >= 2^(r - dim H);  nontrivial H explained by twin columns?"""
import sys, json, random, math
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from additive_growth import V3, columns, grow
from adaptive_ops import gauss
def rank3(nv, cls):
    rows = []
    col = columns(nv, cls)
    # rank of the m x n incidence matrix = rank of its columns as rows
    for i, c in enumerate(col): rows.append(({j: v % 3 for j, v in c.items() if v % 3}, 0, i))
    return gauss(rows, 3)[1]
L = __import__("os").environ.get("PNP_CORES", "lab/review-2026-11-19/")  # blind-core lists from the PNP-001 lab
viol = 0; tot = 0; twin_expl = 0; nontriv = 0; tight = 0
random.seed(0)
cases = []
for f, k in (("cgrank2_n7.json", 549), ("cgrank2_n8.json", 300), ("cgrank2_n9.json", 300)):
    cores = json.load(open(L + f))["cores"]
    for c in (cores if len(cores) <= k else random.sample(cores, k)):
        cl = [tuple(x) for x in c["clauses"]]; cases.append((1 + max(max(x) for x in cl), cl))
for n in (12, 16, 20):
    for t in range(10):
        rng = random.Random(7*n + t); cases.append((n, [tuple(rng.sample(range(n), 3)) for _ in range(round(0.65*n))]))
for nv, cl in cases:
    sp = V3(len(cl)); col = columns(nv, cl); cols = [sp.vec(c) for c in col]
    g = grow(sp, cols, list(range(nv)), track=True)
    r = rank3(nv, cl); R = g["R"]; d = g["dimH"]; q = R // 3**d
    tot += 1
    if not (2**r <= R <= min(2**nv, 3**r)) or q < 2**(r - d): viol += 1
    if R == 2**r: tight += 1
    if d > 0:
        nontriv += 1
        if len(set(cols)) < nv: twin_expl += 1
print(f"{tot} instances: violations of 2^r<=|R|<=min(2^n,3^r) or |R/H|>=2^(r-dimH): {viol}; |R|=2^r exactly: {tight}; "
      f"nontrivial H: {nontriv}, of which with twin columns: {twin_expl}")
