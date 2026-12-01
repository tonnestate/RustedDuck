# Adaptive operator selection (reference prototype)

Python reference for a mechanism that decides, per search node, whether an algebraic operator is
(1) mathematically applicable and (2) worth running. Target: port to RustedDuck / PyAsm.
Origin: PNP-001 research (positive 1-in-3 SAT). Empirical prototype; no proof claims.

## Two separated layers

| Layer | Decides | Basis |
|---|---|---|
| Applicability (exact) | can an F_p linear certificate exist at this node? | peel rows holding a variable that occurs in no other row (such a row must get weight 0); empty core ⇒ no certificate. Otherwise certificate ⇔ rank(A_core) < rank([A_core \| b]), Gauss on the core only. |
| Economics (heuristic) | is running it worth the cost? | gate back-off (after j empty cores, skip 2^j nodes); per structure class (operator, core size, over/under-determined): Laplace hit rate, mean cost, estimated saved subtree time. Run iff P(hit)·saved > cost. |

Completeness is unchanged: branching always happens; an operator closes a node only with a certificate that the
independent checker (`exact_one_proof_dpll.check`) verifies. Skipping an operator never changes an answer.

Transfer interface: `Operator.applicable(state) -> (bool, features, data)`, `Operator.run(data) -> certificate`,
`Policy.decide(op, features, saved_est)`, `Policy.update(op, features, cost, hit)`. The policy knows no mathematics.

## Run

    python3 -I adaptive_ops.py

Self-checks: gate exactness on 3000 random F2/F3 systems (core-Gauss == full-Gauss); K4 closes at the root;
answers identical across modes; every proof object verified.

## Measured (2026-12-01, medians of 7 instances, ms)

| family, n | classic | always, no gate | always, gated | adaptive |
|---|---|---|---|---|
| random 3-SAT→1-in-3, 4.26, n=50 | 62 | 1685 | 422 | 94 |
| random 3-SAT→1-in-3, 5.5, n=50 | 74 | 3012 | 545 | 119 |
| random 3.0 + embedded K4, n=40 | 6626 | 101 | 5 | 5 |

Not yet exercised: the per-class hit-rate policy (cores were either empty or closed immediately on these families).
Next: incremental residual maintenance for the gate; degree-2 operator as a third, expensive operator.
