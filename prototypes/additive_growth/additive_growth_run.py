import sys, json, random, statistics, time
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from additive_growth import analyse
L = __import__("os").environ.get("PNP_CORES", "lab/review-2026-11-19/")  # blind-core lists from the PNP-001 lab
res = []
def show(o):
    keys = ("given", "maxdeg", "reverse", "rand1", "rand2")
    mq = {k: (o[k]["max_quot"] if isinstance(o.get(k), dict) else o.get(k)) for k in keys}
    g = o["given"] if isinstance(o["given"], dict) else {}
    print(f"{o['name']}: n={o['n']} m={o['m']} 2^n={o['assign']} |R|={g.get('R')} dimH={g.get('dimH')} max|R_i/H_i| by order {mq} "
          f"MITM={o.get('mitm')} sat ref/R/mitm={o['sat_ref']}/{o.get('sat_R')}/{o.get('sat_mitm')}", flush=True)
K4 = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
G10 = [(0,1,2),(0,3,4),(0,7,8),(1,3,5),(1,4,5),(4,6,8),(5,6,9)]
F16 = [(0,1,9),(0,4,15),(1,2,7),(2,9,10),(3,6,9),(3,8,11),(4,9,11),(5,6,14),(5,7,9),(9,12,15),(10,12,13)]
for nm, n, C in (("K4", 4, K4), ("G10", 10, G10), ("F16", 16, F16)):
    o = analyse(nm, n, C); show(o); res.append(o)
# blind cores (summary stats)
for f, k in (("cgrank2_n7.json", 549), ("cgrank2_n8.json", 400), ("cgrank2_n9.json", 400)):
    d = json.load(open(L + f)); cores = d["cores"]; random.seed(0); pick = cores if len(cores) <= k else random.sample(cores, k)
    st = []
    for c in pick:
        cl = [tuple(x) for x in c["clauses"]]; nv = 1 + max(max(x) for x in cl)
        o = analyse("core", nv, cl, orders=("given", "maxdeg"))
        assert o["sat_ref"] == o["sat_R"] == o["sat_mitm"] == False
        st.append((o["given"]["R"], o["given"]["dimH"], o["best_max_quot"], o["assign"]))
    print(f"blind cores {f}: {len(st)} | |R| median {statistics.median(s[0] for s in st)} | dimH>0 in {sum(s[1]>0 for s in st)} | "
          f"max|R/H| median {statistics.median(s[2] for s in st)} | 2^n median {statistics.median(s[3] for s in st)} | ref=R=MITM all UNSAT", flush=True)
# random positive exact-one near threshold, and planted SAT
for n in (12, 16, 20, 22):
    for ratio in (0.6, 0.7):
        rows = []
        for t in range(6):
            rng = random.Random(1000*n + t); m = round(ratio*n)
            C = [tuple(rng.sample(range(n), 3)) for _ in range(m)]
            o = analyse(f"rand n={n} r={ratio}", n, C, orders=("given", "maxdeg"))
            assert o["sat_ref"] == o["sat_R"] == o.get("sat_mitm", o["sat_ref"])
            rows.append(o)
        g = lambda key: statistics.median(o["given"][key] for o in rows)
        print(f"random n={n} m={round(ratio*n)}: SAT {sum(o['sat_ref'] for o in rows)}/6 | |R| med {g('R'):.0f} (2^n={2**n}) | dimH med {g('dimH')} | "
              f"max|R_i/H_i| best-order med {statistics.median(o['best_max_quot'] for o in rows):.0f} | MITM med {statistics.median(o['mitm'] for o in rows):.0f}", flush=True)
