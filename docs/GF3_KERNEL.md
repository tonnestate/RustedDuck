# Ternary execution kernel (GF(3))

Source: PNP-001 T258, especially Theorems 258.1 and 258.3, retained in the
research branch `cc/additive-growth-stabilizer` at
`prototypes/additive_growth/THEORY-T258.md`.

The public Rust module `gf3` implements exact Boolean-column reachability:
given columns a_i and target b in F3^m, decide whether sum_i x_i a_i = b
with x_i in {0,1}. This is an existence computation; it does not preserve
multiplicities of witnesses or implement a general SQL predicate optimizer.

## Mathematical reductions

* Two bitplanes represent up to 128 ternary coordinates. Coordinate-wise
  addition is exact, with no carry between coordinates.
* Two nonzero collinear columns a and c*a (c in {1,2}) saturate their line.
  For c=1, the sums include 0,a,2a; for c=2, they include 0,a,2a as well.
  Therefore the pair can be removed after quotienting every remaining
  column and the target by that line. Choose a normalized pivot vector w,
  with w[p]=1, and apply Q(v)=v-v[p]*w. Its kernel is precisely the line.
  The quotient can expose additional collinear pairs.
* In reverse quotient order, reconstruct binary choices by testing the
  four possible pair sums in the projected pivot coordinate. All later
  choices are already fixed. Verify the resulting witness in the original
  coordinates, independently of the quotient representation.
* Connected components of the residual column/coordinate incidence graph
  are direct summands. A target is reachable iff each component's target
  is reachable and its uncovered coordinates are zero. Process components
  separately; the state tables need not coexist.
* Gaussian elimination over F3 rejects inconsistent linear targets. Choose
  r independent columns B and represent the remaining d=n-r columns as
  B*C, and the target as B*y. The exact Boolean feasibility condition is
  y-C*z in {0,1}^r for some z in {0,1}^d. The pivot assignment is unique
  given z. Independent columns and targets with a Boolean basis
  representation need no subset enumeration. Basis-coordinate bitplanes
  use r slots rather than original column indices, including for n>128.
* In the basis-coordinate system, connect coordinates when a free column
  has nonzero coefficients in both. Each connected component contains
  all the coordinates of each incident free column. Because pivot
  variables are unit coordinate vectors, separate components share no
  variables and feasibility factors exactly. This can expose direct
  summands hidden by the original coordinate representation.
* Before residual search, propagate rows with at most two free variables.
  A row with constant t and free-column sum s admits exactly those
  choices for which t-s is 0 or 1 modulo three. With zero free variables
  a forbidden residual is an exact contradiction. With one free variable,
  if just one Boolean value is allowed, substitute it throughout the
  system. With two free variables, contract only when the exact allowed
  relation is equality or disequality. Equality substitutes z_b=z_a,
  replacing columns c_a,c_b by c_a+c_b. Disequality substitutes
  z_b=1-z_a, replacing the pair by c_a-c_b and the target by y-c_b.
  These transformations preserve feasibility in both directions. Each
  removes one free representative; revisiting affected low-degree rows
  reaches a fixed point without recursion. Union-by-size parity links
  reconstruct every original Boolean value, including complemented
  representatives. A remaining zero column may be assigned false.
  Other two-variable relations are not contracted. The final witness
  is still independently checked in the original coordinates.
* After propagation reaches a fixed point, recompute the incidence
  components of the remaining free-column supports when a variable has
  been removed. Fixed substitutions and coefficient cancellation can
  disconnect the graph. Solve the resulting components independently;
  no row can connect two distinct components. This replaces a global
  product of free assignments by a sum of independent search bounds.
* Before residual search, project constant satisfied rows and singleton
  rows that admit both choices of the incident variable: a coefficient
  one with target one, or coefficient two with target zero. The omitted
  pivot values are reconstructed from the full reduced equation.
* Normalize each nonconstant row's linear form by its first nonzero
  coefficient. The Boolean pivot restriction forbids exactly the residue
  t+1 modulo three, normalized by the same coefficient. Bitmask partition
  refinement over the free columns groups proportional forms exactly,
  without hash comparisons. Identical forbidden residues in the same
  class are duplicate restrictions; different forbidden residues are
  retained. A class forbidding all three residues is immediately
  infeasible. Projecting duplicate restrictions preserves the full set
  of feasible free assignments. Reconstruct and check all original
  pivot values after search.
* For connected residual systems, condition on one or two Boolean free
  variables whose removal disconnects at least two nonempty free-variable
  components. Candidate completeness for connectivity-changing single
  columns follows from a coordinate spanning forest: deleting a column
  that contributed no forest edge preserves the forest. Thus at most
  r-1 original forest contributors need testing. For an inclusion-minimal
  pair cut, at least one member contributes to the original forest;
  the other contributes to a forest built with that first member
  excluded. At most (r-1)^2 ordered candidate pairs are sufficient for
  inclusion-minimal pair cuts, rather than all O(n^2) column pairs.
  Actual probes are deterministic and work-budget limited. Pair planning
  is attempted after the single-column probes finish without a useful
  split. Isolated constant rows are not counted as useful free-variable
  components. This is a bounded planner, not exhaustive cut enumeration.
* For every Boolean assignment z_S of the chosen separator, substitute
  y'=y-sum(c_i*z_i) and solve the remaining components independently.
  Identical full ternary residual targets need not be examined twice.
  Within a separator invocation, a bounded cache uses the exact child
  index and ternary target, with immutable child structure implicit in
  the index. It stores exact negative results or complete local Boolean
  witnesses; cache hits replay every local variable. No hash-only
  equivalence, cross-snapshot cache or unverified result is used.
  The cache admits at most min(max_states,256) entries and 65,536
  logical witness bits per invocation; max_states=0 disables it.
  Recursive invocations have separate caches, with nesting capped at
  eight. A table-cap error on a tentative branch permits trying another
  separator assignment, but if none succeeds and a branch remains
  unresolved, the result is StateBudget, never exact infeasibility.
  WorkBudget and other errors propagate immediately. Failed tentative
  choices are cleared before each branch. Reapply algebraic propagation,
  projection and decomposition within conditioned children. The planner
  is enabled for components with at least 16 free variables; optional
  forest/probe work is bounded relative to remaining work.
* Reuse structurally identical affine subproblems through a bounded exact
  signed-permutation normal form. Center the Boolean variables:
  u=2*x-1, v=2*z-1 over F3, so that u+C*v=h with
  h=2*y-1-C*1. The centered variables take precisely the nonzero
  field values {1,2}. Complementing a free variable negates its
  column and preserves h; complementing a pivot variable negates
  its row and the corresponding entry of h. Both are invertible
  Boolean transformations, with inverse witness mapping by XOR of
  the complement bits. For a fixed signed row order, orient each
  free column by the lexicographically smaller of c and -c, then
  sort the full column multiset.
* Nonzero centered target rows have a unique sign making their
  centered target one. Zero-centered rows have no preferred sign.
  Group their coefficient rows by exact proportionality modulo sign.
  Within such a projective twin class, restricting all rows to the
  same oriented coefficients preserves a representative of every
  complement-equivalence orbit. Enumerate the two common orientations
  of each class, except that one orientation is fixed in each
  support component whose entire centered target is zero. Simultaneous
  negation of that component's rows then negates only its incident
  columns, which are already canonically oriented. This removes
  an independent redundant sign choice per unanchored component.
  All-zero coefficient rows require no sign enumeration.
* Partition rows by their invariant zero/nonzero centered target
  and nonzero coefficient count. For each admitted sign configuration,
  enumerate permutations within these signature classes; exactly
  identical signed coefficient rows within a class are interchangeable.
  Enumerate the multiset of twin classes, not individual twins, while
  retaining distinct original pivot indices. Take the least complete
  key (rank, centered target, sorted signed free-column multiset).
  This is complete under pivot/free permutations and Boolean
  complements whenever the full restricted enumeration fits.
  Neither degree signatures nor hashes establish equivalence.
  This signed-permutation fallback does not cover changes of the
  selected column basis.
* Before fixed-basis normalization, attempt a complete projective
  frame normal form for rank r<=4. Treat the centered equation
  [I C]s=h as a multiset of all n Boolean columns, including the
  pivot columns. Group proportional nonzero columns up to sign,
  retaining every occurrence and its complement bit. Enumerate
  ordered independent frames among the distinct projective lines.
  Transform every column and h into each frame's coordinates.
  Orient nonzero target coordinates to one, enumerate the remaining
  row signs, orient and sort nonpivot columns, and select the least
  complete key. Identical projective copies are interchangeable as
  frame representatives, not removed from the equation. For h=0
  global row negation is a redundant gauge. The complete result is
  invariant under invertible equation transformations, choice of
  column basis, column permutations, and Boolean complements.
* If the primal frame attempt is not admitted, try a dual affine
  normal form for nullity d<=4. The full centered solution space
  consists of the coordinates (h-C*v,v). Write each original
  coordinate as an affine function f_i(v)=a_i+L_i*v. Group identical
  affine functions up to sign, retaining the offsets. Select ordered
  independent linear parts from these classes. Use their actual
  affine function values, with enumerated signs, as the new
  parameter coordinates. This incorporates the affine translation
  when exchanging free and pivot variables. Express each dependent
  coordinate in the new frame, orient and sort the full dependent
  row multiset, then reconstruct a centered equation and inverse
  variable/complement map. Constant functions, including forbidden
  constant zero, remain explicit. This yields a complete normal
  form under the same transformations when the dual orbit fits.
* Each frame attempt is optional. For m eligible projective classes
  and frame dimension k, admission uses the conservative bound
  2^k*m*(m-1)*...*(m-k+1)<=720 and charged work at most
  min(200,000, remaining_work/8). Dependent frames are skipped.
  A completed frame form is used preferentially; otherwise try the
  next exact normalization path. Equality of full keys is sound
  across paths, but equivalent systems may miss the cache when
  work or frame limits differ. The inverse map identifies every
  original variable, even when the selected basis changes.
* The scoped canonical cache is shared across the original residual
  components and, separately, across children of each separator
  invocation. It admits exact negative outcomes and complete Boolean
  witnesses in canonical index order. Positive cache admission and
  replay independently check the witness in the centered canonical
  equation and the receiving original affine equation. The inverse
  mapping includes every variable's complement bit as well as its
  permutation. No resource error is memoized. Normalization is
  optional; the fixed-basis fallback is capped at 720 total distinct
  signed row orders across all sign configurations and a charged work allowance of
  min(200,000, remaining_work/8) per attempt. Exceeding a cap abandons
  the entire partial normal form and solves without canonical reuse.
  Cache limits remain min(max_states,128) entries and 128 KiB charged
  logical bytes per scope (not allocator telemetry). max_states=0
  disables this cache. No persisted or global cross-query cache.
* For each reduced affine component, compare the remaining free assignment bound 2^d
  with the reachable-state upper bound 3^r. When the conservative
  enumeration work bound fits the remaining work budget and the free
  search is favored (or the state cap is smaller than the upper bound),
  enumerate free Boolean choices with an incremental binary counter.
  A residual is accepted exactly when it has no coefficient two.
  At most 2^d assignments and fewer than 3*2^d charged enumeration
  steps are needed; the working state is O(d+r) rather than a table
  of all states. The planning bound excludes basis construction and
  propagation and subsequent witness replay. It is not a guarantee of total runtime.
* Otherwise dependent components use bounded exact union growth in
  the independent basis coordinates
  R_{i+1}=R_i union (R_i+a_i), recording one predecessor per new state.
  Old state count is frozen at each step; a column cannot be used twice.
  A resource cap returns an error, never a false infeasibility result.

## API

- `TritVector::from_planes`, `from_trits`, `add`, `sub`, `neg`.
- `reach_boolean(width, columns, target, limits)` returns a Boolean witness
  or exact infeasibility, with rank, quotient and state-table diagnostics.
- `verify_boolean` independently checks a positive witness.
- `solve_exact_one(variables, clauses, limits)` converts positive clauses of
  exactly three variable occurrences (including repetitions) into incidence
  columns. On Boolean assignments the integer clause sum is in {0,1,2,3};
  equality to one is equivalent to congruence to one modulo three.
  It also checks the returned witness against the original integer clauses.

The default caps are 65,536 columns, 1,000,000 residual states per component,
and 50,000,000 charged work units. A zero table-state cap permits the affine
search when its enumeration bound fits; it forbids the table fallback. These are admission and operation-count
bounds, not precise allocator or runtime measurements.

## Incremental basis index

The public module `gf3::incremental` exposes `IncrementalReach`,
`ColumnEdit`, `UpdateStats` and `IndexedReachResult`. Stable u64
column IDs identify variable occurrences, including duplicate columns.
The index maintains an independent column basis, its echelon
representation and the exact coordinates of every original column.
Limits are fixed when the index is constructed.

- Inserting a dependent column needs only its own elimination.
  An independent insertion extends the basis; old coordinates already
  have zero in the new slot and are not rewritten.
- Deleting a nonbasis column leaves all surviving coordinates intact.
  When deleting a basis column B_k, a surviving column with coordinate
  vector a and a_k != 0 can replace B_k. For every old coordinate
  vector c, the new coefficient at k is q=c_k/a_k and every other
  coefficient is c_j-q*a_j. Rebuild the echelon representation only
  from the independent columns and transform the stored coordinates
  directly. If no replacement exists, all surviving c_k are zero;
  remove that dimension and move the last basis slot into the gap.
  Rank falls by exactly one. No full elimination of every surviving
  original column is needed.
- Replacing a nonbasis column by another column in the span is a local
  edit. General replacements stage a copy. `apply` stages one copy
  for an ordered sequence of insert/remove/replace edits under one
  aggregate work cap. Invalid IDs, invalid shapes or budget failures
  leave the original index and current-target cache unchanged.
- `target_coordinates` checks span membership using the maintained
  basis. `solve` can reject an out-of-span target or return a Boolean
  basis witness without scanning every column. Other targets use
  stored affine coordinates, component partitioning and existing
  exact affine reductions. This path does not redo the cold
  saturation-quotient preprocessing; the standalone cold solver
  remains available and can be preferable for saturation-heavy cases.
- A bounded exact current-target cache (up to min(max_states,128)
  entries and 128 KiB charged logical bytes) is invalidated on
  successful structural edits, not failed edits. The separate canonical
  cache may retain results across successful edits: lookup requires
  equality of the complete current normal key and positive witnesses
  are reconstructed and verified in current coordinates.
  Both caches are local to the index. They retain no resource errors.
  `clear_cache` discards both. Returned positive results are checked
  against the current original columns and stable IDs.

A pivot deletion has a linear scan of the stored columns and a basis
rebuild with at most r independent columns, not a fresh elimination of
all n columns against r pivots. For fixed 128-coordinate bitplanes, the
coordinate transformation costs one field-vector update per surviving
column. This gives a structural O(n+r^2) charged algebraic update bound,
excluding map lookup and allocation costs; the nonbasis edit path
requires no such scan. Batch staging uses O(n) additional index storage.

Prepared regression tests cover stable IDs, pivot exchange, rank loss,
dependent edits, rank-128 append, repeated-target and canonical cache
reuse, failed-batch atomicity, and 6,561 cold-versus-incremental target
comparisons after edits to three-column systems. They have not been
executed in the current environment.

## Reusable saturation quotient

The incremental index also exposes `solve_saturated(target)` as an
explicit alternative to the existing maintained-basis `solve(target)`.
Its elimination plan depends on columns only, not on the target.
Each pair of nonzero collinear projected columns saturates a full
ternary line. Removing the pair and projecting the other columns
preserves Boolean existence, with an exact reverse lifting map.

The index retains the old snapshot on successful edits and marks it
dirty. On the next saturated query, match the old sorted stable IDs
to the new sorted IDs, checking original vector equality as well as
ID equality. Reuse the maximal valid elimination prefix until the
first pair whose original column changed or disappeared. This prefix
is sound even if newly inserted columns could have produced a different
elimination order. Reproject the remaining columns and find further
saturations. If the entire old prefix survives, unchanged residual
columns (including projected zeros) are reused without repeating
their projection. Dense positions are remapped after each refresh;
there are no ever-growing deleted-ID tombstones. Failed edits leave
the current plan valid; a failed refresh does not publish a partial
plan. Unchanged-target and canonical caches of the ordinary solve
remain separate; saturated queries reuse their structural plan, not
an old target result.

For an elimination sequence of length k, let T(v) be the k-vector
of eliminated pivot coefficients during forward projection of v.
T is linear. Precompute T(a_i) and T(b_i) for both original consumed
columns of every pair. Their coefficients after their own elimination
step are zero. During lifting, compute T(missing) once, choose the
Boolean pair at the last remaining trace coordinate, then subtract
the selected pair's precomputed traces. Repeat in reverse order.
Both the remaining trace and the original residual must be zero
at termination; the public result is independently verified against
current stable IDs and original column values.

At most k<=128 independent directions can be saturated. For fixed
128-coordinate bitplanes, the lifting trace changes the per-target
reverse lifting bound from O(k^2) to O(k), excluding the residual
solve and original-column verification. Preparation takes O(k^2)
charged field-vector steps for a new plan; an unchanged prefix needs
no lifting-trace reconstruction. These are structural operation
bounds, not measured runtimes. Residual affine bases and partitions are now retained in memory by
the prepared quotient plan. They are separate from disk persistence.

### Incremental residual preparation

The residual plan stores each projected coordinate direct summand,
its compact echelon basis (only occupied pivot rows), and its
target-independent affine partition. A query reduces only the
target against the prepared basis and restricts its basis coordinates
to the prepared affine groups. It does not eliminate all original
columns again or reconstruct unchanged connectivity.

During refresh, compare old and new projected columns using stable
ID mapping and exact vector equality. New columns dirty their full
support; removed columns dirty their old support; changed vectors
dirty both. Close this region over every intersecting old component.
Because old component supports are disjoint and every changed edge
is already included, no unchanged edge can connect the resulting
region to a clean component. Rebuild connectivity only within the
dirty region. Clean components retain their exact basis and affine
groups, remapping variable positions. Merges and splits are handled
by rebuilding the affected components. Global membership comparison
still scans the projected columns; this is not a fully sublinear
dynamic connectivity data structure.

The structural canonical cache survives refresh through exact full
keys. Each unchanged component also retains up to min(max_states,4)
local target outcomes, limited to 16 KiB logical bytes per component.
Positive witnesses use the component's column order and are remapped
on slot changes, then independently verified on replay. Negative
outcomes are reused only with an unchanged component. A changed
component discards its local target memo; a resource error is never
stored as a negative result. Optional memo copying may be skipped
under a tight work budget. max_states=0 disables local memoization.
The total positive memo witness length is at most four times the
residual column count, with additional bounded entry metadata.

Diagnostics: quotient_residual_partition_columns,
quotient_residual_basis_builds, quotient_residual_basis_reused,
quotient_residual_columns_reused, quotient_residual_target_reductions,
quotient_residual_target_hits, quotient_residual_target_entries.
Prepared regressions compare all 6,561 targets of small three-column
systems and 243 targets of a changed five-coordinate fixture against
the cold solver. Other fixtures cover merges, splits, stable-slot
remapping and invalidation of negative outcomes. No native test
execution or measured performance improvement is claimed.

Diagnostics: quotient_plan_builds, quotient_plan_hits,
quotient_prefix_reused, quotient_columns_reused, saturated_dimensions,
residual_columns and zero_columns. Prepared regressions include
stable-ID insertion/deletion with full and partial prefix reuse,
reuse of projected zeros, nonorthogonal triangular lifting, and
196,830 cold-versus-refreshed comparisons (729 original triples,
30 possible single edits, 9 targets). Native execution has not
been performed.

### Target delta propagation

For each prepared residual basis B, echelon reduction is a linear map
E(t)=(r(t),c(t)), where t=r(t)+B*c(t). The residual r(t) records the
part not eliminated by the chosen basis; membership is equivalent to
r(t)=0. Prepare E(e_i) for covered ambient coordinates i when the
optional work budget allows. For a new target t'=t+delta,

    E(t') = E(t) + sum_i delta_i E(e_i).

Retain the previous exact reduction even for out-of-span targets.
When fewer coordinates change than the number of stored pivot rows,
use the sparse unit responses; otherwise use ordinary echelon
reduction. A repeated target can reuse its previous reduction
directly. Preparation costs O(m*r) charged row steps for m covered
coordinates and r basis rows, with O(m) bitplane response records.
A sparse update uses O(s) charged vector updates for s nonzero delta
coordinates, with additional lookup costs. This is not a wall-clock
bound or a claim that solving the resulting Boolean constraints is
linear.

The complete saturation projection Q is also linear. With at least
two saturated directions and sufficient optional work, prepare all
128 unit responses Q(e_i). For sparse target changes, apply
Q(t')=Q(t)+Q(delta); otherwise replay the full quotient. Preserve
this transfer map and the last exact projection only when the
entire old elimination sequence survives without an appended step.
The map costs O(128*k) preparation for k saturated directions;
an admitted sparse change costs O(s) vector operations instead of
O(k) projection steps.

Inside each ambient component, maintain one rolling exact outcome
for each independent affine group. An unchanged local basis target
replays its verified Boolean witness (or its exact negative result)
without repeating that group's solver. Changed groups are evaluated
normally. These rolling entries are separate from the four-entry
component-local target memo and continue working after that memo is
full. Each positive group entry is capped at 16,384 logical witness
bits; the groups have disjoint variables, so total rolling witness
length is at most the residual column count. max_states=0 disables
rolling group entries. Budget errors are never stored as negative
results. Final verification remains in the current original
coordinates. Clean components retain their reduction state and
remapped group witnesses across structural edits; affected
components rebuild. Optional state copying may be skipped under
tight budgets.

Diagnostics: quotient_delta_transfer_builds,
quotient_delta_reductions, quotient_delta_coordinates,
quotient_delta_group_hits, quotient_delta_group_solves,
quotient_delta_group_entries, quotient_delta_projection_builds,
quotient_delta_projection_hits, quotient_delta_projection_coordinates.

Prepared regressions compare all 243 targets of a rank-four,
five-coordinate connected ambient system against full linear
reduction, including out-of-span targets. Further fixtures cover
independent affine groups hidden within one ambient component,
negative group outcomes, more than four distinct component targets,
slot remapping, and sparse quotient projection across a retained
elimination sequence. Native execution and performance measurements
remain outstanding.

### Delta lifting and adaptive execution

Keep the last verified saturated-pair choices and the exact missing
vector m that they represent. Given a new residual witness, let m'
be its remaining original-coordinate target. The pair witness need
only repair the difference d=m'-m. Compute the triangular trace T(d),
using sparse unit responses when fewer ambient coordinates changed
than there are saturated directions. The unit traces and quotient
unit projections are computed together in one preparation pass.

For the highest nonzero trace coordinate i, the new pair contribution
must equal the old contribution plus T(d)_i modulo three. Choose one
of the four Boolean pair assignments attaining that residue. Subtract
the difference of the chosen original columns and their precomputed
traces. Because a consumed pair has zero trace in all later
coordinates, this repair cannot reintroduce an already cleared
higher coordinate. Continue until the trace vanishes. The original
difference must also vanish before publishing the new lifting state.
Infeasible queries and lifting budget failures do not replace the
last exact pair witness. Reuse across edits requires an unchanged
complete elimination sequence and unchanged consumed original
columns. The public API still verifies the returned witness against
current stable IDs and original values.

For s changed ambient coordinates and h affected pair decisions,
admitted sparse algebraic repair costs O(s+h) charged bitplane
operations. h can exceed s when directions are nonorthogonal.
Returning a full witness, cloning pair choices and independent
verification still require scans; the full query is not claimed to
have this sparse complexity. Dense differences use the ordinary
linear trace calculation.

IncrementalReach::solve_adaptive(target) now shares a single work
counter between planning and execution. Cached targets, out-of-span
targets, Boolean basis representations and independent systems use
the existing affine path. Otherwise a valid prepared nonempty
quotient is preferred. Without a prepared plan, an optional
projective-pair probe is admitted when nullity is at least eight and
the column scan fits one eighth of remaining work. Collinearity in
the maintained basis is equivalent to collinearity in the original
span. A discovered pair selects saturation; no pair selects the
affine path. The already computed target reduction is passed to the
affine solver rather than charged twice. The threshold is a
conservative heuristic, not a measured cost model. Resource errors
are returned as errors; the planner does not retry another route
with a fresh budget. Existing explicit solve and solve_saturated
entry points remain available.

Diagnostics include quotient_lift_delta_coordinates,
quotient_lift_full_trace_steps, quotient_lift_pairs_changed,
quotient_lift_pairs_reused, quotient_lift_delta_hits,
adaptive_basis_queries, adaptive_saturation_queries,
adaptive_plan_probes and adaptive_prepared_hits.

Prepared regressions cover one changed direction among 32 independent
saturated pairs, all 81 ordered target transitions in a two-direction
nonorthogonal example, state retention after infeasible targets and
stable-ID edits, exact adaptive routing, and a three-unit budget
that detects duplicate initial reduction. Native execution has not
been performed.

### Algebraic target families

The incremental index exposes `solve_many_saturated(&[TritVector])`
and `check_many_saturated(&[TritVector])`. Both retain input order,
including duplicates, and share one prepared saturation plan and one
aggregate work budget. They admit at most 4,096 targets; the witness
API additionally bounds the product of target count and original
column count by 1,048,576 logical witness slots. These are conservative
admission limits, not allocator measurements. A resource or shape error
returns no partial batch result; internally completed exact cache
entries and prepared structure may remain available for later queries.

For the saturated subspace H and its quotient projection Q,
Q(t)=Q(u) iff t-u belongs to H. Each removed pair saturates its
line, with a triangular lifting certificate. Consequently feasibility
is constant over every Q-fiber. Group targets by exact projected
bitplanes and evaluate each distinct projected target once. No hash
collision assumption is involved.

Further factor the projected target family across independent residual
coordinate components. For each component, group all still-possible
targets by their local projection. Solve each distinct local target
once, independently verify its projected witness, and distribute the
result to every corresponding global target. An exact local negative
result rejects the entire corresponding subset; budget errors remain
errors. This batching does not depend on the capacity of the rolling
local memo. If the admitted projected targets form a Cartesian product
of local families of sizes q_i, at most sum_i q_i local solver calls
are required instead of (number of components)*product_i q_i.
Grouping, copying and final witness verification incur separate work.

The witness API combines the local witnesses, computes one original
residual contribution per positive quotient class, and lifts each
distinct original target. Exact duplicate targets copy the completed
result. Every returned stable-ID witness is checked in the original
system. The feasibility-only API neither materializes full batch
witnesses nor performs saturated-pair lifting. It still verifies
positive local residual witnesses using a reusable scratch vector;
feasibility follows from saturation and the direct-sum factorization.
It does not count assignments.

Diagnostics: batch_targets, batch_projection_classes,
batch_projection_reuses, batch_residual_solves (distinct projected
classes considered, not independent cold solves), batch_negative_classes,
batch_lift_solves, batch_duplicate_targets, batch_component_solves,
batch_component_reuses and batch_component_negative_classes.

Prepared regressions cover positive and negative quotient classes,
duplicate targets, stable-ID results after edits, work/shape admission,
and a 25-target Cartesian product of two five-target components
requiring ten local solves rather than fifty. Feasibility-only
batches perform zero lifting steps. These are structural expectations;
native execution and performance measurements remain outstanding.

### Symbolic reachable target spaces

`IncrementalReach::compile_target_space()` returns an immutable
`gf3::symbolic::TargetSpace` snapshot and compilation statistics.
The snapshot supports exact membership and exact distinct-target
cardinality, independently of later edits to the source index.

Let H be the saturated subspace of dimension k and let Q denote
the quotient projection. The residual affine basis decomposes
into independent coordinate factors. In a factor of rank r, the
independent pivot variables contribute the Boolean cube B={0,1}^r.
For every remaining free column c, the reachable set updates by

    S <- S union (S+c), initially S=B.

Dependent factors use reduced ordered ternary decision diagrams.
A node tests one ternary coordinate with three outgoing branches.
Identical children eliminate that node; equal full node records
are interned. Translation rotates the appropriate branches and
recursively translates the children; Boolean union uses a memoized
ordered apply operation. Both are exact. Missing levels allow all
three coordinate values. Independent Boolean factors remain implicit,
and a full ternary factor becomes an implicit full-space factor.
Compilation stops with StateBudget or WorkBudget if a cap is
exceeded; it never exposes a partially compiled target space as exact.

Within one compilation, the exact key (rank, sorted multiset of
densely renumbered free columns) identifies reusable local diagrams.
Duplicate column occurrences remain in the multiset. The immutable
diagram and its cardinality are shared via Arc while each factor
retains its own coordinate map. This covers identical ordered
coordinate patterns, not arbitrary graph isomorphisms or basis changes.
The aggregate max_states bound counts all distinct nonterminal nodes
allocated during compilation, including intermediate nodes.
Unreachable intermediate nodes are discarded on finishing a diagram.
The per-operation memo tables are also bounded. Fully independent
Boolean cubes and already saturated quotient directions require no
decision nodes and work with max_states=0.

For distinct local factor cardinalities N_i (one per independent
factor occurrence), the original reachable target cardinality is

    |R| = 3^k * product_i N_i.

A shared diagram still contributes its count once per independent
factor occurrence. Counts are evaluated on the diagram DAG,
multiplying each edge contribution by 3 for each skipped level.
A checked four-limb unsigned TargetCount covers every possible
width-128 cardinality, since 3^128 < 2^203. Its decimal Display,
limbs and checked as_u128 conversion expose the exact count without
a floating-point approximation. These are counts of distinct
reachable targets, NOT counts of Boolean assignments, bag rows or
witnesses. Membership projects a supplied target, reduces it in the
prepared residual bases, and checks its factor diagrams. It does
not rerun the Boolean solver or enumerate the target space.

Diagnostics: symbolic_factors, symbolic_boolean_dimensions,
symbolic_full_dimensions, symbolic_nodes_built,
symbolic_nodes_retained and symbolic_shared_factors. Node diagnostics
count distinct allocated or retained nonterminal records, not the
number of represented target vectors or allocator bytes.

Prepared tests cover full-width 3^128 and 2^128 spaces with zero
decision nodes; a mixed 128-dimensional fixture with 32 saturated
directions, 32 independent Boolean directions and 32 seven-element
rank-two factors, representing 3^32 * 2^32 * 7^32 distinct targets
using one shared three-node dependent diagram; exact count and
membership checks on all 729 three-column width-two systems
(6,561 targets); 729 factor-level translation comparisons; snapshot
isolation and compilation budget rejection. Native execution and
runtime or memory benchmarks remain outstanding.

### Symbolic set algebra across different bases

The factorized `TargetSpace` can be converted to an ambient
`SymbolicSet` via `to_set(limits)`. Unlike a Boolean reachable
space, a symbolic set may exclude zero or be empty. It is an
immutable reduced ordered ternary diagram in original coordinate
order. `TargetSpace::combine` accepts two factorized snapshots of
equal width, even if their saturation sequences, selected bases and
partitions differ. Both conversions share one arena and work budget.
The original snapshots remain unchanged.

The conversion is a linear predicate pullback, not an enumeration
of ambient targets. Evaluate the quotient and residual basis
reduction on each ambient unit vector. Transpose these exact linear
maps to scalar forms. Enforce zero on coordinates outside residual
coverage and on the unrepresented residual of each basis reduction.
These are required even when all local coordinate factors are full.

For a scalar ternary linear form f(x), build the three predicates
f(x)=0, f(x)=1 and f(x)=2 using a suffix automaton with three residue
states per participating coordinate. If a form has support size s,
at most 3*s nonterminal records are needed before interning and
reduction. Pull back Boolean factor coordinates by accepting only
residues zero and one. For a dependent factor, process the local
diagram in child-before-parent order and replace each ternary test
with a disjunction of its three scalar predicates conjoined with
the corresponding already-transformed child. Full factors need no
constraint. Conjoin all pulled-back restrictions. Exact scalar
forms share their predicates within the compilation.

`SetOp` exposes Union, Intersection, Difference and
SymmetricDifference. For ambient diagrams, `SymbolicSet::combine`
interns both operands into one arena and uses ordered Boolean apply.
`translated(delta,limits)` shifts by a fixed vector; this is a
singleton Minkowski sum, not a general Minkowski sum.
`complement(limits)` is relative to the full ambient F3^width.
Membership and cardinality remain exact, including skipped levels.
A full ambient space and its empty complement require no nodes.
General pullbacks and set operations can increase the decision
diagram size exponentially; their node and work limits return
resource errors, not partial or approximate sets.

`SymbolicSet::relation` additionally counts the intersection
directly across the two input diagrams, without allocating an
intersection diagram. For each pair of decision nodes, memoize the
number of accepted suffix assignments from the earliest decision
level. Sum the three corresponding branch pairs and multiply for
skipped coordinates. Each memoized pair is exact. Bounded memo
admission may cause recomputation within the same work budget.
The resulting SetRelation contains the intersection count and the
two exclusive counts obtained by checked 256-bit subtraction.
These three disjoint cardinalities decide equality, both inclusion
directions, and disjointness. The pair traversal allocates no new
decision nodes.

Additional diagnostics: symbolic_linear_forms,
symbolic_overlap_pairs and symbolic_overlap_memo_hits.
Prepared tests compare all 729 three-column width-two systems
(6,561 targets) after ambient pullback, and all 6,561 ordered pairs
of two-column systems for exact overlap and all four Boolean set
operations (236,196 membership checks). Other fixtures cover
nonorthogonal saturated spaces, unrepresented residuals, translation,
full-width count arithmetic, empty complements and budget rejection.
Native execution and measured runtime remain outstanding.

### Symbolic Minkowski sums and additive stabilization

The ambient SymbolicSet and factorized TargetSpace expose
`minkowski_sum(other,limits)`, which computes the distinct support
of {a+b} over F3, not the number of representations of each sum.
For ambient suffix decision nodes A and B, the output branch t is

    C_t = union_{u in F3} (A_u + B_{t-u}).

Memoize exact unordered node pairs and reuse the Boolean-union
memo within one convolution. Empty operands annihilate the sum;
a full suffix plus any nonempty suffix is full. When either operand
skips the next coordinate, the output is unrestricted at that
coordinate, so only three suffix sums are required instead of nine.
The result is interned and reduced in the same decision order.
Factorized inputs with different bases use the existing exact
ambient pullback, unless one input already represents the full
ambient space. No target-pair enumeration is required, although
diagram size and work can still grow exponentially.

`SymbolicSet::sum_power(n,limits)` computes the exact n-fold sum
with repetitions. The zeroth power is {0}, even for an empty
input. Binary powering reuses a single bounded arena and aggregate
work counter. Canonical equality of a block and its square proves
idempotence, allowing all remaining positive powers of that block
to collapse to one. This is exact root equality inside one arena,
not a hash or cardinality heuristic.

`affine_hull(limits)` derives the smallest affine space containing
a nonempty ambient set directly from its decision DAG. Every live
node has one accepted suffix representative. Differences between
the representatives of its nonempty outgoing branches, and unit
vectors for skipped levels, generate the direction space. Each
generator extends to a difference of actual complete members
because every retained node has a reachable prefix. Conversely,
telescoping along an accepted path expresses the difference to the
root representative using these generators. Thus no full set
enumeration is needed. The empty set returns no affine hull.

`additive_closure(limits)` adds the root representative to those
generators and returns their exact linear span, with origin zero.
The empty set has closure {0}, because finite sums include the
empty sum. AffineHull stores at most 128 independent echelon
vectors, supports membership and exact 256-bit cardinality, and
can optionally be converted to an ambient SymbolicSet by linear
predicate pullback. A nonempty finite set satisfies S+S=S exactly
when it equals its additive closure. Since S is contained in the
closure, equality of exact cardinalities suffices to decide this.
The empty set is separately idempotent under Minkowski addition.

A stronger identity holds for any original Boolean-column image
R=A{0,1}^n in F3:

    R+R = A F3^n = im(A).

Every ternary coefficient is the sum of two Boolean coefficients.
All further positive sums with at least two summands remain
im(A), since 0 is in R and im(A) is a subspace. TargetSpace therefore
computes its additive closure directly from the saturated rows and
the projected residual echelon bases. They span im(A) by the
quotient decomposition. For n>=2, TargetSpace::sum_power bypasses
convolution and converts this compact closure under the same work
counter. Call additive_closure directly to avoid ambient diagram
conversion altogether. This identity concerns repeated use of
the same columns; it does not assert saturation of the original
single-use reachable set or preserve witness multiplicities.

Diagnostics: symbolic_sum_pairs, symbolic_sum_memo_hits,
symbolic_sum_free_levels, symbolic_sum_steps,
symbolic_sum_fixed_points, symbolic_hull_vectors and
symbolic_hull_rank. Work and node caps still apply to all
convolution and optional diagram conversion steps.

Prepared regressions cover all 6,561 ordered pairs of width-two
two-column reachable sets for Minkowski addition (59,049 membership
checks), all 512 subsets of F3^2 for exact affine and additive
closure, and all 729 three-column width-two systems for the
twofold Boolean-image saturation identity. Additional fixtures
exercise translated affine lines, empty and singleton powers,
u64::MAX powering, and full-width implicit closure. Native
execution and measured speed or memory improvements remain
outstanding.

### Exact translation transporters and maximal stabilizer quotients

For ambient symbolic sets A and B of equal width, define

    E(A,B) = { d : A+d=B },
    H(A) = E(A,A).

H(A) is a linear subspace over F3, and E(A,B) is empty or an
affine coset of H(A). This holds for arbitrary sets, including
the empty set, whose stabilizer is the entire ambient space.
The public translation_coset and translation_stabilizer methods
return a compact AffineHull, not an enumerated set of shifts.

For nonterminal diagram nodes at the same earliest decision
coordinate p, fix the translation at p to t. The admissible
suffix translations are exactly

    E_t = intersection_{u in F3} E(A_u,B_{u+t}).

Translation preserves dependence on the earliest coordinate,
so unequal earliest decision levels cannot be transported into
each other. Equal terminals allow all suffix translations;
different terminals, or a terminal and a nonterminal, do not.
Skipped earlier coordinates are unrestricted. Memoize ordered
node pairs as exact empty answers or affine equation systems.

Intersections are computed in reduced echelon form over F3.
If all three E_t are empty, the answer is empty. If one is
nonempty, append the equation fixing d_p to that residue.
Exactly two nonempty fibers would contradict the affine-coset
theorem and is an invariant error. With three nonempty fibers,
their direction space is the common intersection of the three
child stabilizers, independent of t. Thus their canonical
homogeneous equation rows agree, and the RHS is affine in t.
For each row L(d_suffix)=b_t, impose

    L(d_suffix)-(b_1-b_0)*d_p=b_0,

checking b_2=b_0+2*(b_1-b_0) exactly. This constructs the full
transporter without a new decision diagram or enumerating
ambient translations. Convert the final equations to an affine
basis. Work remains bounded; memo admission is limited to
max_states entries and 65,536 retained equation rows per call.
A resource error never denotes an empty transporter.

Every nonempty set is a disjoint union of stabilizer cosets,
so 3^dim(H) divides its exact cardinality. A cardinality not
divisible by three proves H={0} without diagram traversal.
This uses exact four-limb arithmetic. Divisibility alone does
not prove any nontrivial stabilizer.

TargetSpace::translation_stabilizer avoids ambient diagram
conversion altogether. Its existing saturation directions
are included. In each residual independent coordinate factor,
Boolean cubes have trivial stabilizers, full ternary factors
have all coordinate directions, and dependent diagrams use
the exact transporter algorithm (with the count shortcut).
The independent product has the direct sum of these local
stabilizers. Invert the residual echelon coefficient matrix
to lift every local direction to its original projected
column span, then combine with the original saturated rows.
A stabilizer of a reachable target space cannot leave the
column span because the set contains zero. Full factors'
coordinate masks are recovered as the complement of the
other factors' masks and checked against their dimensions.

SymbolicSet::translation_quotient constructs the quotient by
the complete H, including non-coordinate periods. Use the
highest-pivot echelon basis of H to define the unique section
with zero in all pivot coordinates. Restrict the original
diagram to those zero coordinates and renumber the remaining
coordinates densely. Each H-coset has exactly one such
representative, and H-invariance makes membership constant
on the coset. The returned TranslationQuotient exposes its
stabilizer, representative set, projection, embedding and
original-coordinate membership. Verify the exact identity

    |A| = |H| * |representatives|.

The representative set has no nontrivial translation period
in its reduced ambient coordinates. Empty and full sets
reduce to width zero with respectively zero and one accepted
representatives. The quotient is an immutable mathematical
snapshot; no original witness multiplicity is implied.

Diagnostics: symbolic_transport_pairs,
symbolic_transport_memo_hits, symbolic_transport_equations,
symbolic_stabilizer_rank, symbolic_stabilizer_count_shortcuts
and symbolic_quotient_dimensions. The exact algorithms remain
subject to work and node caps. Tests are prepared for all 512
subsets of F3^2, all 48,620 ordered equal-cardinality pairs of
those subsets, complete quotient membership, and all 729
width-two three-column images for direct factorized versus
ambient stabilizers. Additional fixtures include two parallel
oblique lines (a nonaffine periodic set), 64 correlated
periods in width 128, and empty/full zero-node quotients.
Native compilation, test execution and measured performance
remain outstanding.

## Structural consequences and validation scope

Basis-independent normal forms have prepared regressions for all
729 two-coordinate matrices and targets, checking every ordered
independent column basis and each of the 16 Boolean assignments,
both through the primal frame and through the dual frame. The
dual fixture with 97 variables, rank 96 and nullity one exchanges
a pivot and free coordinate without changing the relation or the
canonical key. It uses a one-dimensional affine parameter frame
rather than enumerating 96-dimensional equation bases. Additional
fixtures retain projective duplicate occurrences, distinguish
different projective multisets, and preserve constant-zero
contradictions. These are unexecuted regression specifications.

ReachStats adds normal_basis_forms, normal_basis_frames,
normal_basis_projective_copies, normal_dual_forms, normal_dual_frames,
and normal_dual_twins. Frame diagnostics count normal-form work,
not a measured throughput improvement.


Complement normalization regression fixtures cover all 729 matrices
and targets with two pivot coordinates and two free columns, each
under all 16 Boolean complement combinations (11,664 transformed
systems). Every transformed system checks all 16 Boolean assignments
against the original and centered canonical relations. Other fixtures
cover positive and negative signed-cache reuse, rejection of a
corrupted canonical witness, 32 zero-centered projective twin rows
requiring only one sign pattern, and 12 independent zero-centered
support components with only one necessary sign configuration
rather than 2^12. The independent row-permutation cap still applies
after sign reduction. These are prepared regression cases and
mathematical structural bounds, not measured execution.

ReachStats adds normal_sign_patterns, normal_complemented_variables
and normal_projective_twins. Sign-pattern and twin diagnostics count
normalization work or symmetry reductions, not eliminated equations.

Sixteen disjoint affine blocks with the same two-coordinate restriction
and one free column have the same normal form despite distinct original
coordinate and variable indices. The prepared regression expects one
actual affine solve and 15 verified witness replays. A 32-row twin
fixture has only one distinct row order instead of 32!; the normal
matrix retains all 32 rows. Further fixtures exercise all 36 row and
column permutations of a three-coordinate cycle, distinct matrices
with identical degree signatures, negative-result reuse, and bounded
fallback on a symmetric eight-coordinate cycle. These are source-level
regression expectations, not measured execution.

ReachStats includes normal_cache_hits, normal_cache_misses,
normal_cache_entries, normal_skipped, and normal_twin_rows. Twin-row
statistics count avoided individual permutations' interchangeable rows,
not discarded equations or a measured speedup.


A two-bridge affine fixture with 62 free variables has 20 independent
triples after both separator variables are removed. Removing either
bridge alone leaves the system connected. The decomposition bounds
flat local enumeration by 4*20*2^3=640 rather than 2^62 assignments,
before further reductions and cache reuse. It is an analytical
fixture, not a measured benchmark. A differential regression fixture
checks the successive-forest property on all 4,096 quadruples of
three-coordinate support masks. Additional cases check positive and
negative memo reuse, duplicate residual targets, and recovery of a
later feasible separator branch after an earlier table-cap error.
Diagnostics include separator_pair_splits, separator_pair_probes,
separator_cache_hits, separator_cache_misses, separator_cache_entries,
separator_duplicate_targets and separator_deferred_branches.
No native execution of these fixtures is claimed.


A direct affine fixture with 61 free variables consists of 20 triples
joined by one unforced separator. Conditioning on the separator leaves
20 independent three-variable problems. The exhaustive free-assignment
bound for this decomposition is 2*20*2^3=320, versus 2^61 for a flat
enumeration. The selected fixture's first separator assignment is
feasible. A second fixture has 17 free variables; after conditioning,
16 child variables are forced by propagation and no free enumeration
is necessary. These statements describe the mathematical fixture
structure, not a measured runtime. The spanning-forest candidate property
has a regression fixture covering all 512 triples of support masks in
three coordinates. Other fixtures cover narrow bridges, failed-branch
witness isolation and reactivated child propagation.

ReachStats includes separator_candidates, separator_probes,
separator_splits, separator_assignments, separator_children and
separator_max_depth. The planner finds separators of size at most two;
it does not compute general treewidth or claim polynomial complexity
for arbitrary connected systems.


A direct affine fixture starts with a single bridge joining 16 triples of
free variables. A private row forces the bridge. The 48 remaining free
variables split into 16 independent three-variable problems (plus one
constant pivot component). The worst-case free enumeration bound is
16*2^3=128 rather than 2^48. For the selected target, each triple needs
two assignments, giving 32 in total. Another fixture contracts a pair
whose coefficients cancel on two other rows and checks the resulting
split. These are analytical consequences of the fixtures, not measured
execution.

A 96-row fixture with 95 unrestricted singleton rows has search rank
one after projection, with three reachable states sufficient in the
remaining coordinate. Original pivot values are reconstructed, including
the rows with coefficient two. Additional fixtures cover proportional
restrictions, exact three-residue contradictions, zero projected columns,
constant-row revisits and 19,683 combinations of two free columns and
targets over three pivot coordinates.

ReachStats reports dynamic_splits, dynamic_components,
peak_search_nullity, projected_pivot_rows, projected_free_columns,
peak_search_rank, equivalent_pivot_rows and incompatible_row_classes.
The dynamic component count includes isolated constant pivot coordinates;
the peak search metrics count only components actually sent to search.


For a connected family of 96 independent basis columns and one free
column equal to their sum, the nullity is one. The target consisting of
all coefficients two forces the single free variable to one in each
row. No free assignment enumeration or state table is necessary. This is a deterministic analytical fixture, not a measured
benchmark. Another fixture uses 16 pairs of independent basis columns
sharing an ambient coordinate, each with a third column equal to its
pair's sum. The ambient support graph has one component; the affine
support graph has 16. The selected target forces one free variable per
component, so all 16 components are solved without free enumeration.

Additional fixtures cover 59,049 combinations of four columns and targets
in F3^2 directly in the residual kernel, reconstruction with original
column indices beyond 128, hidden direct summands, nullity-one search,
and state-table fallback under large nullity. New propagation fixtures
cover 6,561 combinations of three free columns and targets in two basis
coordinates, forced contradictions, equality/disequality contraction,
and lifting through a representative swap. ReachStats separately counts
forced_free_variables, contracted_free_variables, propagation_rows and
propagation_conflicts. No native test execution
is claimed.


A family of 16 disjoint two-coordinate blocks, each with columns e1,e2,e1+e2,
has seven reachable states per block and 7^16 reachable states globally.
The factorized algorithm retains at most seven states in a single block
when exploring these complete local reachable sets, rather than a global
Cartesian product. This is a mathematical state-space comparison, not a
timing or memory benchmark. A basis of 128 saturated lines requires no
residual state table at all, even though its reachable set has 3^128 points.

Regression fixtures cover ternary bitplane addition, all 6,561 combinations
of three columns and target in F3^2, quotient-induced new pairs, independent
and dependent residuals, disjoint components, positive Exact-One multisets,
K4 inconsistency, budget exhaustion and 128-coordinate saturation.
The fixtures have been written but not executed in the current environment.

This is a restricted exact optimization. It does not characterize all
stabilizers, establish a polynomial bound for arbitrary dependent inputs,
or establish P=NP or P!=NP. The GF(2) kernel and existing SQL execution
semantics are unchanged.
