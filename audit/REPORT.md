> Historical AI audit, edited for standalone paths. For later formal work see [Lean scope](../lean/README.md). For the portable audit driver see [reproduction](../REPRODUCIBILITY.md).

# Adversarial referee report on Erdős #1186

**A. Correct under the explicit premises.** Independent AI review of
[the proof](../paper/erdos1186.pdf) at
`596b43997f4ed4999430037315ea92c223c1b34b`, 2026-12-20 to 2026-12-21 (Madrid).
This excerpt preserves the mathematical review. The linked paper is the later exposition. No change to the original
evidence, dashboard or submission is part of this review.

For every integer n ≥ 1 and every map from {0,…,n−1} to {0,1}, count one
hit per pair (a,d) of integers with a ≥ 0, d ≥ 1, a+3d < n and equal
colours on a,a+d,a+2d,a+3d. Constant maps are included. Below four points
the count is zero. With f₄(n) its minimum, the argument establishes

$$
f_4(n)\ge C_*n^2-O(n),\qquad
\liminf_{n\to\infty} f_4(n)/n^2\ge C_*
>23077386096/10^{13}>1/434.
$$

The [reduced rational](fraction.txt) agrees digit for digit with the
submission. It is approximately 0.002307738609609883513050645.
The margin over 1/434 is about 0.00000359114417209549.
No existence of a limit, best constant, or growth in k follows.

| Claim | Mathematical and independent status | Formal scope | Human review | Originality |
|---|---|---|---|---|
| Ownership, charging and transfer under the two finite premises | PROVED, INDEPENDENTLY CHECKED by reconstruction below | Seven local integer lemmas only in this audit | Pending | Extends earlier packing and chain work |
| Exclusions and prices | Exhaustive computer-assisted check, INDEPENDENTLY CHECKED with a fresh tree and direct rescoring | No kernel search | Pending | Short exclusions partly known |
| All plans, tail and exact coefficient | INDEPENDENTLY CHECKED by integer and rational replay | No kernel certificate | Pending | Priority unknown |
| Bound for unrestricted four-term intervals | PARTIAL RESULT for #1186, conditional proof with both premises reproduced computationally | Full theorem unverified in Lean | Pending | No priority claim |

The two explicit premises suffice. The older abstract reciprocal-price
hypothesis only controls the cost attached to each hit. It gives no
certificate in the submitted argument that some designated offsets must
occur together with enough total bonus. The new proof explicitly supplies
the stronger low-word premise. I checked it directly. In fact F dominates
the prefix and Z dominates B, so the final profile can dispense with the
old reciprocal-price argument altogether. The replay verifies both
dominations and equality of the resulting profiles.

## 1. Independent finite search

[enumerate.cpp](enumerate.cpp) has no input files. Label bit zero as the
leftmost point. Fix it to zero, since complementation acts freely on
nonempty words and preserves the exact set of hits. Grow only to the
right, trying both colours. On adding index n, every new hit has maximum
n, and its three earlier points are n−d,n−2d,n−3d for a unique
1 ≤ d ≤ floor(n/3). The mask of these three indices is either all zero,
all one, or mixed. In the first two cases exactly one child gets that
hit. Existing hits persist. This proves the search invariant from the
one-bit root. Reject above 12, including at intermediate lengths. Every
strict violation at any target costs at most 12 and therefore survives
up to that target. The test precedes further recursion, so dead ends also
count. No reflection, shift, endpoint, or run restriction is used.

The largest index written is 49, and at most 16 masks are needed per
level. All bit operations are unsigned 64-bit. There are at most 2^49
leaves after symmetry reduction. Each rejected prefix at depth j accounts
for exactly 2^(n−j) missing nodes at depth n ≥ j. The code checks this
identity through 50, including the last eight rejected children. A second
build with undefined-behaviour checks returned the identical [tree](tree.txt).
This is a robustness test of the same algorithm.

* 1,742,145,649 live nodes. At lengths 35–43 the least costs were
  1,2,3,4,5,6,7,8,9. At 47–49 they were 10,11,12. At 50 the search
  proves ≥13, without establishing attainment.
* The 47/48/49 outputs contain 186/24/4 classes. [audit.py](audit.py)
  enumerates all APs by outer endpoints, rescoring each output by string
  slices and comparing multisets after complement normalization against
  the committed cells12.txt. It also checks the histograms through length
  16 by brute force over **both** first colours.
* In tree.txt the initial records are length, cost and unsigned word.
  A tree row gives depth, newly rejected children, then live counts at
  costs 0 through 12. The list alone would be insufficient for coverage.

Let J = {35,…,43,47,…,50}. Its rank function p(t) counts entries ≤ t.
One prefix realizes the lower guarantee p(t), including lengths 44–46,
where it is 9. Steps ≤16 suffice up to length 50. All are supported on
the primes of P = 30030.

A full width-47 window pays one per hit plus the indicated extra amounts.
The following counts are up to complement. At cost ≥13 no bonus is needed.

| Cost | Payment 13 | 14 | 15 | 16 |
|---:|---:|---:|---:|---:|
| 10 | 2 | 2 | 0 | 0 |
| 11 | 8 | 6 | 6 | 0 |
| 12 | 84 | 33 | 24 | 21 |

Each of the four prices is individually necessary with the others held
fixed for this payment rule. Each witness pays exactly 13 and contains
the indicated hit. Lowering its price by one gives 12.

| Zero-based start, step | Extra | Total price | Witness in tree encoding |
|---|---:|---:|---:|
| (15,5) | 2 | 3 | 39189263267912 |
| (16,5) | 2 | 3 | 9959428788962 |
| (9,7) | 1 | 2 | 19596779117604 |
| (9,11) | 1 | 2 | 40083026729530 |

## 2. Ownership and the local packing problem

Remove every factor supported on P from d. The remaining q is coprime
to P and d=qv with v smooth. Unique factorization forces both parts,
including units. Euclidean division a=b+qy forces b in [0,q) and y ≥ 0.
The chain of points b+qj in the interval has length m, and y+3v<m is
equivalent to a+3d<n. This gives an inverse in both directions. An AP
appearing on a different rough chain necessarily fails that chain's
smooth-step condition. Hence smooth counts, denoted H, add exactly.
One can omit q with 3q≥n. As controls, direct multiset equality on all
APs was tested at n=1,3,4,35,47,50,52,103,868,980, including the first
step 17² and the product 17·19.

For each smooth stride u split the indices j by residue modulo u. If
m=ut+b, there are b lists of length t+1 and u−b of length t, allowing
empty lists. A hit of step v can arise only when u divides v. Its start
determines exactly one list and its inner step is v/u. This is the reason
there is no u multiplier on a receipt, although one sums scores over all
u lists. Only inner steps 1 through 16 contribute, hence all products
charged are smooth. Different strides still compete for the same hit.

### Blocks and joins

For code k from 11 through 16, allow lengths l in J with floor((l−1)/3)≤k.
A nonempty multiset of lengths fits a list of size t with pairwise
intersections of size ≤3 exactly when the sum of l−3 is ≤t−3. Indeed
sorted consecutive starts advance at least l−3 for the previous block,
since each block has more than three points. Packing with equality
attains the span. Four distinct points cannot lie in the shared three.
This includes the terminal remainder of length three. A four-point
overlap already duplicates the unit AP on a constant word.

Thus unbounded knapsack by block type gives the same F_k as choosing the
first block recursively, with value p(l) and unit cap for each step ≤k.
F=F₁₆. For overlap s≥4 with a covered contiguous suffix the worst debit
is the number of APs in those s points, at least s−3. Trimming to the
remaining l−s+3 points costs at most s−3 in prefix value, so the stated
worst-debit comparison is valid in that concatenation model. It says
nothing about arbitrary colour-dependent strategies.

The bound F(m)≤13(m−3)/47 for m≥3 follows from the best value/size ratio.
At 242 the old score numerator is 661257096 and the slope numerator
4551356 already exceeds 13D/47, D=10^7. Later slopes only increase.
Direct comparison recovers precisely 79–207 and 237–239 for strict
improvement over max(p,B). Stopping at 208 would lose the second range.

### Clipping and repeated windows

In a list of length t and width L the intersection is
[max(0,s),min(t,s+L)). It reaches 35 exactly when both lengths reach 35
and 35−L≤s≤t−35. For a hit at y with step r the other constraint is
y+3r−L+1≤s≤y. Counting integers in the intersection gives the upper
bound min(t+L−69,L−3r), provided 3r<min(t,L) and t≥35. Otherwise use
zero. Each bonus offset fixes s=y−i, so add at most 4,1,1 at r=5,7,11
respectively and only for L=47 and t≥47. The resulting caps are monotone
in t and saturated by 70. This remains safe if no single hit can take
every bonus. A length-47 intersection from width 50 gets no bonus.

Each length j from 35 up to min(t,L)−1 occurs twice, and the maximum
length occurs |t−L|+1 times. This counts starts even when the point sets
coincide. Score p(j) per start except 13 for full width 47. For instance
at t=35, L=47 there are 13 starts, each scoring one. For each width
36,39,42,43,47,50 the verifier forms all intersections and **all** their
potential hit receipts for t=0,…,101. Beyond L the two ends are fixed in
shape and every added point contributes one extra full window. This
proves the linear continuation. With R_h(t)=max(0,t−h), the first four
scores are (L−34)R₃₄. The other two are 13R₃₄−4R₄₃+4R₄₆ and
16R₃₄−7R₄₃+4R₄₆ respectively. Summing a ramp on the u lists removes
the first hu positions, giving R_{hu}(m).

### Capacity audit

Multiply each column by its positive numerator a. For each product v,
sum a times the cap over all contributing columns and inner steps r
with ur=v. Zero products outside this support need no scan. The longest
list at the endpoint bounds all shorter ones by monotonicity. The sum
of guaranteed scores is bounded by the sum of actual charges, which is
at most DH whenever every product load is ≤D. Competing plans are
alternatives, combined by maximum. No floating point solver enters.

* Old B uses 759 weights at scale D. A full window with c hits pays
  at least one since its hit denominators are ≤c by the complete list
  capped at 13. For each offset exactly one start is possible. Rebuilding
  all 345 prices gives 2,616 products and peak normalized load
  85799999999/85800000000. Summing windows gives DB(m)=Σ A(u)R_{46u}(m).
* For Z, generate every smooth u≤10^6 by prime powers. Before u, at
  product ur only j>r dividing ur can have contributed, with stride ur/j.
  Reconstruct those loads to obtain the minimum integer residual quotient,
  applying the prescribed floors at 1 and 2. A separate forward sum
  verifies 3,166 positive weights, 9,028 products, peak D. The width-47
  caps are (44,41,38,35,36,29,27,23,20,17,15,11,8,5,2). Checking every
  linear breakpoint and the last slope proves Z≥B.
* [All 350 rows](loads.tsv) contain 4,039 triples. Across the rows
  21,766 positive product constraints were checked, 1,809 tight and
  none exceeded. Rows 1–339 cover consecutive integer intervals from
  35 to 1600 including their right endpoints. Rows 340–350 each apply
  throughout 1601–6000 with full caps. Row 339 also competes there.
  Only its (25,47,36991) column needs the prefix of length min(m,1600).
  Its maximum list length is 64. The block at the same stride continues
  normally. At m=77 the best plan pays 130454146/D, forcing 14.

**Adversarial control.** Without that prefix restriction row 339 actually
overcharges a hit, even on a constant list of length 1750. Take y=775,
v=25. At u=5 its inner step is 5, with 32 ordinary starts and four
extra units. At u=25 the inner start is 31 and step is one on 70 points,
with 44 ordinary starts. A first block of length 50 attains F₁₆(70)=13
and contains the hit. Thus the invalid charge numerator is
36·83507+44·36991+5440057=10073913. The submitted cap uses 42 in place
of 44, giving 9999931. This counterexample concerns only the mutation.

## 3. Independent coefficient derivation

Let G(m) be the submitted final lower profile. For m≤6000 take the
ceiling **after** maximizing F, Z, the best applicable plan Y and the
old profile. A prefix is valid because extending preserves hits. Take
the running maximum. Joining two lists of lengths i,j≥35 on three
points gives an additive guarantee at i+j−3. Checking every ordered pair
with i+j−3≤6000 shows the running maximum already satisfies all joins.
By induction it equals the submitted closure. Only m=701,711,1051,1351,
1376,1377,1378,1576 improve after the ceiling. For m>6000 take Z alone,
allowing a drop across the boundary.

Here is an integration method independent of the submitted mass and
second-difference evaluations. For x=q/n in (0,1] put j=floor(1/x).
Of the q residues, n−jq have length j+1 and the rest length j. The
guarantee summed over them and divided by n is exactly

$$
g(x)=((j+1)x-1)G(j)+(1-jx)G(j+1).
$$

On [1/(j+1),1/j] this is affine with endpoint values G(j+1)/(j+1)
and G(j)/j. Integrate by exact trapezoids for j=1,…,6000, including
the piece joining the corrected last point to the uncorrected tail.
Below 1/6001 both lengths use Z. An integer-knot ramp R_h there
contributes (1−hx)₊, whose integral from zero to 1/6001 is
(2d−h)/(2d²) with d=max(h,6001). Apply this term by term to

$$
Z(m)=D^{-1}\sum_u a_u(13R_{34u}(m)-4R_{43u}(m)+4R_{46u}(m)).
$$

This extends g continuously to zero with finitely many linear pieces.
For each admissible class modulo P, a mesh P/n sum of g differs from
(n/P) times its integral by O(1), by bounded variation and the two
end fragments. There are exactly 5760 such classes. Multiplying back
by n gives the uniform coefficient (5760/P) times the integral, with
O(n) error independent of the colouring. The minimum and liminf
therefore preserve the lower bound. Equivalently a whole ramp contributes
ρ/(2h), and a unit change at length m≥2 contributes
ρ/[m(m²−1)] by the two adjacent trapezoids. This also verifies the
paper's formula. There is no density factor on v or on the start.
The total number of increasing APs is Σ_{d≥1}(n−3d)₊=n²/6+O(n),
so the fraction among APs has a factor six absent from δ₄.

The [replay](replay.txt) compares eight exact coefficients and both
overlap gains. The final fraction has 1726 numerator and 1729 denominator
digits. All comparisons use integers or fractions. Decimal output is
for display only.

## 4. Formal scope, limitations and handoff

[Boundaries.lean](Boundaries.lean) was checked with Lean 4.34.1
(5045d0056413266e57c625dcd7c365b10e377c52), using Std. Its seven
[axiom reports](axioms.txt) use only propext, Quot.sound and in some
lemmas Classical.choice. Inside specifies endpoint containment. The
disjointness proof assumes positive step. The clipping equivalence uses
integer half-open intervals. The cap inequality bounds the positive
part of the inclusive start count. The other checks cover a four-point
failure, hit starts, offset uniqueness and saturation of the base cap.
These are standalone kernel proofs. They do not check the enumeration,
packing data, integration, or numerical theorem. The older conditional
Lean project covers a different transfer. No inference of formal
verification for 1/434 is warranted.
