# Improved Lower Bounds for Monochromatic Four-Term Arithmetic Progressions via Residue Chains

**Erdős #1186 · Initial release · Computer-assisted proof proposal**

**Daniel Helguera**  
Independent Researcher, Spain  
AI-assisted research using OpenAI Codex  
December 2026

Let $f_4(n)$ be the minimum number of monochromatic four-term arithmetic progressions in a two-colouring of $n$ consecutive integers. Count each progression once, with positive common difference. The proposed bound is

$$
\delta_4 = \liminf_{n\to\infty} \frac{f_4(n)}{n^2}
\ge \frac{11434918717625005790575088299334707553}{6958087159889679035785683120000000000000}
> \frac{1}{609}.
$$

This concerns only the four-term case. The general problem remains open in the cited account. Human review and priority assessment are pending.

## Argument and evidence

The [mathematical proof and explanation](problems/1186/submission/MATHEMATICAL_EXPLANATION.md) groups progressions by the rough part of their common difference and by residue class. Short chains contribute through finite prefix bounds. On longer chains, position-dependent charges limit how often overlapping windows can count the same progression. Summing over chains gives a uniform lower bound with a linear error term.

The [evidence manifest](problems/1186/submission/PUBLICATION_MANIFEST.md) inventories the eleven original files and records seven SHA-256 digests. Its exclusions apply to that computational package. This release adds the [conditional Lean project](problems/1186/lean/README.md) as a separate supplement.

### What Lean checks

In [Words.lean](problems/1186/lean/Erdos1186/Words.lean), the kernel-checked theorem `Rough1186.finite_transfer` derives both inequalities above **assuming three finite premises**.

| Premise | Computational basis |
| --- | --- |
| `IntegerChecks U A g` | Exact arithmetic on the weight certificate, offset prices and product loads |
| `PrefixExclusions` | Exhaustive lower bounds for binary words of lengths 35–43 and 47–50 |
| `OffsetExclusions g` | Hit counts at each occupied offset in length-47 words with at most 12 hits |

The concrete inputs are supported by external computations. Lean does not prove these instances or certify the search outputs. The numerical bound therefore has no unconditional Lean proof in this release.

## Reproduction

From the repository root, check the saved arithmetic with Python 3.9 or later and its standard library.

```sh
(cd problems/1186 && python3 -B src/direct_bound.py)
```

Expect 2,616 products and a maximum load of 85,799,999,999 against a capacity of 85,800,000,000. This step alone cannot establish exhaustive coverage. Follow [reproduction steps 2 and 3](problems/1186/submission/REPRODUCIBILITY.md) to regenerate the words and compare the independent C++17 enumeration. The main calculation runs offline. The optional historical comparison requires a separate download.

For the conditional proof, use Git and elan with network access for the pinned Lean 4.34.1 toolchain and Lake dependencies. From the repository root run

```sh
cd problems/1186/lean
lake build
lake env lean Erdos1186.lean
```

The final command prints theorem signatures and axiom dependencies. See the [build guide](problems/1186/lean/README.md) for cache options and the expected audit.

## Attribution and AI disclosure

Sonny (GoCheckYourself.org) developed the underlying smooth packing framework, rough-part grouping and short table. OpenAI Codex assisted with mathematical development, implementation, computation, exposition and release preparation. A separate AI review used a second enumeration. The [contribution record](problems/1186/submission/AI_DISCLOSURE.md) details the scope and limitations of that work. No human endorsement or claim of established originality is implied.

## References

- [Erdős Problems, Problem #1186](https://www.erdosproblems.com/1186) gives the underlying question.
- Sonny (GoCheckYourself.org), [*Multiplicative B-Smooth Packing & Unconditional Lower Bounds for Erdős Problem #1186*, v1.0.1](https://zenodo.org/records/25430834), supplies the comparison framework.
- Google DeepMind, [Formal Conjectures, Erdős 1186](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1186.lean), provides the reference formulation for the Lean definitions.
