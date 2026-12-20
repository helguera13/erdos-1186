# Erdős 1186 in Lean 4

**Partial formalization, 2026-12-20.** The transfer is kernel-checked.
The proposed numerical lower bound still depends on three finite premises.
See [the mathematical statement](../submission/MATHEMATICAL_EXPLANATION.md). Human review and originality
assessment remain pending. This project makes no claim about growth in k.

## Build and inspect

Run from the repository root. Lean 4.34.1 and Lake 5.0.0 were tested on
macOS arm64 with the Lean release commit 5045d0056413266e57c625dcd7c365b10e377c52.
The manifest pins Mathlib v4.34.1 at d13f23b723b8a846827a245b89c10fc7d3f11612
and all transitive packages. No global installation is required.

```sh
cd problems/1186/lean
. ./local-env.sh
lean --version
lake --version
lake build
lake env lean Erdos1186.lean
```

The last command prints the axiom audit and the conditional signatures.
The expected axiom set is a subset of `propext`, `Classical.choice` and
`Quot.sound`. The top-level file imports all modules. Proof checking
uses ordinary Lean elaboration and kernel reduction. No search program
or JSON loader runs in the build.

For a fresh checkout use an existing matching toolchain (including elan
with the committed pin), or unpack the official release below. These
optional commands are for macOS arm64 with curl, zstd, tar and shasum.
Run them from the repository root in a fresh shell. The digest identifies
the archive used here.

```sh
set -eu
cd problems/1186/lean
mkdir -p .build/toolchain
curl -fLsS --retry 2 -o .build/lean.tar.zst \
  https://github.com/leanprover/lean4/releases/download/v4.34.1/lean-4.34.1-darwin_aarch64.tar.zst
echo '65f22a4f047738ec742667b3247e836a86ebf06eabc12655c3dee00637e37866  .build/lean.tar.zst' | shasum -a 256 -c -
zstd -dc .build/lean.tar.zst | tar -xf - -C .build/toolchain --strip-components=1
```

To fetch only the transitive Mathlib cache needed here, run in the Lake
project directory before the first build. Git and network access are
needed to obtain the pinned packages. The local environment directs the
archive cache to `.build/cache`. Lake uses `.lake/` for the dependencies.

```sh
. ./local-env.sh
lake exe cache get Mathlib.Analysis.SpecificLimits.Basic Mathlib.Topology.Order.LiminfLimsup \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.Ring Mathlib.Data.Nat.Totient Mathlib.Data.Nat.GCD.Basic \
  Mathlib.Data.Finset.Sigma Mathlib.Algebra.BigOperators.Group.Finset.Sigma
lake build
lake env lean Erdos1186.lean
```

## Target and compatibility

[Formal Conjectures 1186](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1186.lean)
was consulted on 2026-12-20 for its statement and toolchain only.
[Interface.lean](Erdos1186/Interface.lean) checks by reflexivity that
`monoCount`, `minimum` and `delta4` match the parametric formulas at k = 4.
This is a local definition-level comparison. No external conjecture library
is imported. The open question there concerns the order as k grows.
No proof from an earlier interval-bound project is assumed. The existing
[release references](../../../README.md#references) identify prior work.

The intended unconditional proposition in namespace `Rough1186` is

```lean
11434918717625005790575088299334707553 /
  6958087159889679035785683120000000000000 ≤ delta4 ∧ 1 / 609 < delta4
```

[Words.lean](Erdos1186/Words.lean) proves `finite_transfer` with that exact
conclusion given `IntegerChecks U A g`, `PrefixExclusions` and
`OffsetExclusions g` for the same price denominators g. The finite inputs
are parameters. No instance for the archived data is claimed.

## Dependency graph

All theorem names below refer to compiled declarations. The graph follows
[the candidate proof](../submission/MATHEMATICAL_EXPLANATION.md), using a periodic recurrence
for the asymptotic estimate.

| File | Inputs and proved output |
|---|---|
| [Basic](Erdos1186/Basic.lean) | Global pairs have one-based starts and positive steps. Local pairs have zero-based starts. `factor` and `rough_unique` split s = qv using coprimality with 30030 and divisibility by a power of 30030. `small_smooth` covers 1 through 16. `lt_size` handles even empty residues. |
| [Partition](Erdos1186/Partition.lean) | `lift_iff` and `coord_inj` give `partition`, an exact sum of smooth cell counts over q and b equal to the global count. `sum_tail` counts all remaining positions after deleting h from every chain, giving the natural subtraction n − hq. |
| [Score](Erdos1186/Score.lean) | `prefix_bound` uses one maximal threshold in J. `score_short` and `score_long` evaluate the linear functional on a chain below and at or above 94. `score_sum` and `sum_tail` imply `global_bound` given prefix and window bounds. |
| [Packing](Erdos1186/Packing.lean) | `lift_window` maps each hit to a smooth cell hit. `multiplicity` injects starts at a fixed offset into hits of the specified step. `window_bound` sums charges using nonnegativity, coverage and capacity. `price_from_cost` proves coverage for reciprocal prices. |
| [Density](Erdos1186/Density.lean) | `period_card` computes φ(30030) = 5760 by multiplicativity. `S_shift` gives S(n+30030h,h) = S(n,h) + S(30030h,h) + 5760n for h positive. The quadratic main term cancels the affine increment. Strong induction gives `linear_error`, then `triangle_limit` gives ρ/(2h). |
| [Limit](Erdos1186/Limit.lean) | `attained`, `minimum_le` and `transfer` carry a uniform minorant with convergent normalized value through the minimum and liminf. `linear_error_transfer` is a reusable variant. `margin` checks the strict rational comparison. |
| [Transfer](Erdos1186/Transfer.lean) | `score_limit` uses only finite sums. `chain_transfer` combines it with the global bound. `load_check` reduces all steps to the finite product set. `priced_of_tests` uses the 47 threshold for positivity and the cap above cost 12. `conditional_bound` requires a real-valued certificate and two word tests. |
| [Arithmetic](Erdos1186/Arithmetic.lean) | `evaluate` checks the rational correction from the unrestricted base and the two exceptional weights. `base_of_units` clears the base denominator, `load_of_nat` clears capacities and `IntegerChecks.certificate` suffices for the real certificate. |
| [Words](Erdos1186/Words.lean) | `restrict_hits` transfers from total colourings to decidable `wordHits` on `Fin m → Bool`. `finite_transfer` needs only the three finite premises below. |

Mathlib supplies natural coprimality, totients, finite sums and bijections
(`Finset.card_bij`, `Finset.card_sigma`, `Finset.sum_subset`), real limits
(`tendsto_finsetSum`, `squeeze_zero'`, `Filter.liminf_le_liminf`) and arithmetic
tactics. The interval partition, switch, charging argument and transfer
are implemented locally.

## Remaining finite proof work

1. **IntegerChecks U A g.** Encode the 759 entries from
   [k12.json](../results/k12.json) and the 345 offset denominators derived
   from the low-cost representatives in [cells12.txt](../results/cells12.txt).
   Use the weights field directly, scaled by 10⁷. The JSON denominator
   belongs to a different representation. Verify the support and total
   with D = 30030¹⁶, the first two weights, price ranges and divisibility,
   and the load bound 85,800,000,000. The expected product count is 2,616.
   Prove a grouping lemma for `loadNat` by step r and then by product ur.
   A sorted list of contributions with a checked partition into equal-product
   blocks avoids a full scan for each product. Prove equivalence to the
   finite sums before trusting a faster checker.
2. **PrefixExclusions.** Every word at lengths 35–43 and 47–50 has at
   least its rank in J hits. In particular only the lower bound 13 is
   needed at 50.
3. **OffsetExclusions g.** Every 47-word with at most 12 hits satisfies
   g(e) ≤ its hit count at each hit e. This suffices without requiring
   that each denominator be optimal.

The archived lists alone do not certify coverage. No exhaustive tree has been replayed in Lean.
