# T258 — Additive growth, stabilizers and quotient elimination for positive Exact-One over F₃ (owner P0 directive, 2026-12-01)

Status labels as in T183. Code: `checks/additive_growth.py`, `additive_growth_run.py`, `additive_growth_bounds.py`.
Astra's earlier computations were not found locally (searched PNP-001, /root/fruits, /root/contracts). They are not used here.

## 1. Setting

- Positive Exact-One instance: clauses c_1..c_m (multisets of size 3) over variables x_1..x_n.
- a_i ∈ F₃^m is the incidence column of x_i (multiplicities mod 3), A = (a_1 … a_n), b = (1,…,1).
- Reachable space R_n = Σ_i {0, a_i} = {Ax : x ∈ {0,1}^n} ⊂ F₃^m, grown by R_{i+1} = R_i ∪ (R_i + a_{i+1}).
- r = rank_{F₃}(A). Stabilizer H(R) = {h : R + h = R}.

## 2. Theorems (PROVED)

**Theorem 258.1 (exact criterion).** SAT ⇔ b ∈ R_n.
- Proof: a clause sum over ℤ lies in {0,1,2,3}. Exactly the value 1 is ≡ 1 mod 3.

**Theorem 258.2 (stabilizer structure).**
- (a) H(R) is an F₃-subspace, and R is a union of H(R)-cosets, so 3^{dim H} divides |R|.
- (b) Along growth H(R_i) ⊆ H(R_{i+1}). So along any order the dimension increases at most r times.
- (c) H(R_n) ⊆ span(A).
- Proof:
  - (a) H is closed under addition and contains 0. In F₃^m, 2h = h + h, so additive subgroups are subspaces. R + H = R gives the coset decomposition.
  - (b) R_i and R_i + a are both unions of H(R_i)-cosets, hence so is their union.
  - (c) 0 ∈ R, so h = 0 + h ∈ R ⊆ span(A).

**Theorem 258.3 (saturation quotient with witness reconstruction).** Let S be a subfamily with Σ_{s∈S}{0,s} = W, a subspace. Then:
- R_n = W + R_rest, and b ∈ R_n ⇔ b + W ∈ (R_rest + W)/W.
- A quotient witness x_rest gives the residual w = b − A_rest x_rest ∈ W. The S-part is recovered by a subset-sum table over S, with ≤ min(2^{|S|}, |S|·|W|) entries.
- Twins (a_i = a_j ≠ 0) give W = span(a_i) = {0, a, 2a}, with reconstruction c ↦ (x_i, x_j) ∈ {(0,0), (1,0), (1,1)}.
- Proof: substitute. The table enumerates Σ_S{0,s} = W with back-pointers.

**Lemma 258.4 (saturation needs dependence).**
- If S is linearly independent and nonempty, then |Σ_S{0,s}| = 2^{|S|}, which is not a power of 3. So it is never a subspace.
- In general, Σ_S{0,s} = W forces |S| ≥ log₂3 · dim W.
- Proof: Σ x_s s = Σ y_s s with x, y ∈ {0,1}^S gives Σ (x_s − y_s) s = 0 with coefficients in {−1,0,1} ⊂ F₃. Independence forces x = y. The count gives the second claim.

**Theorem 258.5 (quotient size).** 2^{r − dim H} ≤ |R_n / H(R_n)|, and 2^r ≤ |R_n| ≤ min(2^n, 3^r).
- Proof:
  - Take a basis subfamily B ⊆ {a_i} of size r. By Lemma 258.4 its 2^r subset sums are distinct and lie in R_n. The upper bounds are trivial.
  - In F₃^m/H the images of the a_i span dimension r − dim H, by 258.2(c). Their reachable set is R_n/H. Apply the same argument there.

**Corollary 258.6 (entry point and order independence).**
- Every exact algorithm that stores R_i up to its stabilizer (any growth order, any entry point, any recursive composition that ends in R_n) holds at least 2^{r − dim H(R_n)} classes at the end.
- A polynomial bound for this method class therefore requires dim H(R_n) ≥ r − O(log n).
- Scope: methods that represent the reachable set exactly. A decision procedure that never represents R_n is not covered.

**Remark (composition, FROM MEMORY).** For R = R_A + R_B, H(R_A) + H(R_B) ⊆ H(R). By Kneser's theorem (1953), |R_A + R_B| ≥ |R_A + H| + |R_B + H| − |H| with H = H(R). A stabilizer can appear only at the level of the whole sum. This is established additive combinatorics, not new.

## 3. Computations (VERIFIED by execution; finite, not asymptotic)

All answers agreed across three methods: the reference DPLL with checked proofs, b ∈ R_n, and meet-in-the-middle.

| Instance | n | m | 2^n | \|R_n\| | dim H | min over 5 orders of max_i \|R_i/H_i\| | MITM \|R_A\|+\|R_B\| |
|---|---|---|---|---|---|---|---|
| K4 | 4 | 4 | 16 | 15 | 0 | 15 | 8 |
| G10 (blind, resists NS₂) | 10 | 7 | 1024 | 841 | 0 | 841 | 62 |
| F16 (blind, resists PC₂) | 16 | 11 | 65536 | 53809 | 0 | 53809 | 512 |
| blind cores n=7 (549, all) | 7 | | 128 (median) | 127 (median) | >0 in 12 | 127 | |
| blind cores n=8 (400 sampled) | 8 | | 256 | 255 | >0 in 14 | 255 | |
| blind cores n=9 (400 sampled) | 9 | | 512 | 485 | >0 in 11 | 485 | |
| random, n=22, m=15 (6) | 22 | 15 | 4.19·10⁶ | 4.5·10⁵ | ≥ 0.5 (median) | 2.9·10⁵ | 1856 |

- Medians are over the listed instances. For |R| > 60000 the stabilizer was not recomputed, so dim H there is a lower bound, by 258.2(b).
- Bounds check: on 1179 instances (blind cores n=7..9 and random ones), Theorem 258.5 had **0 violations**.
- **Every one of the 47 instances with nontrivial H(R_n) has twin columns.** No saturation beyond Theorem 258.3's twin case was observed.
- On blind cores |R_n| is close to 2^n: the subset-sum map {0,1}^n → F₃^m is nearly injective.

## 4. Exact failure point of the additive-saturation route

- Saturation (nontrivial H) needs additive dependence (Lemma 258.4). On every tested hard object it came only from twins, which Theorem 258.3 removes in one step.
- After that, dim H = 0, and Theorem 258.5 gives cost ≥ 2^r for every order and entry point.
- Bidirectional growth (MITM) lowers this to about 2^{n/2}, which is the classical Horowitz–Sahni bound and still exponential.
- So "exhaustive coverage by structural operations" is polynomial for this method class exactly when R_n is, up to poly(n) cosets, a subspace. That is the regime Gaussian elimination already decides.
- Open: a decision procedure for b ∈ R_n that does not represent R_n, or that represents it in another compressed form (decision diagrams, sum-of-products, Fourier). Corollary 258.6 does not cover these. Their known general limits are the proof-complexity and OBDD lower bounds already recorded in the graph (T98 chain; G10/F16 for NS₂/PC₂).

## 5. Status

- New in this file: 258.2(b) monotonicity, 258.4, 258.5 and 258.6 as stated for this growth process. The proofs are elementary, and no novelty claim is made. The rank bound is a standard subset-sum fact.
- **P = NP is NOT established. P ≠ NP is NOT established.**
- Positive Exact-One ∈ P is not shown. The additive-saturation method class provably needs ≥ 2^{r − dim H} classes, and on all tested hard instances dim H = 0 after twin removal.

COMBINATIONS:
- Decide b ∈ R_n with a compressed representation that is not coset-based, such as a decision diagram over clause order or a Fourier transform over F₃^m. Measure the size on G10, F16 and blind cores against 2^r. Corollary 258.6 does not apply there.
- Characterize H(R_n) ≠ 0 exactly. Conjecture (observed 47/47, OPEN): for clause families without twin columns, H(R_n) = 0.
