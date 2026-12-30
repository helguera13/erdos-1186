# Reproduction guide for 1.0.0

Only distribution integrity was checked for this edition. The mathematical commands below are optional instructions for readers. The Lean supplement retains its own internal package version.

Run from the root of the extracted distribution. Python 3.9+ standard library suffices for the stored-data path. No network, optimiser, external repository or Lean installation is needed. Use a normal interpreter without optimization. All checks use deterministic inputs and exact integers or fractions.

## Stored-data path

    shasum -a 256 -c SHA256SUMS
    python3 -I -B tests/regression.py
    python3 -I -B overlapping_blocks/verify.py
    python3 -I -B audit/audit.py

GNU sha256sum -c SHA256SUMS also works. Expect three passing tests, "Final OK" and "Independent audit passed" from the first checker, then "PASS" from the second. The latter uses a temporary directory for derived tables. Exact numerator and denominator are in audit/fraction.txt. A valid hash establishes integrity relative to this manifest, not search coverage.

| Paper | Evidence and checks |
|---|---|
| §§1–2 | audit.py ownership checks sample intervals. The general partition and ramp formula are proved in the paper. |
| §3 W1/W2 | peer_review/transitions50.txt and audit/tree.txt record searches with cutoff 12. tests/regression.py matches common histograms and every low-cost word at 47–50. audit.py checks tree accounting, costs, results/cells12.txt and witnesses for weakening each bonus. |
| §§3–4 | verify.py builds blocks by inverse target and computes clipped starts. audit.py uses a separate recurrence, direct receipts through length 101 and the eventual linear slope. |
| §§5–6 | overlapping_blocks/plans.jsonl contains 350 ordered plans. audit/loads.tsv records per-row peaks. The tail is regenerated from the deterministic rule. Row 339 freezes only the stride-25 width-47 column. The test removes the restriction on a constant 1750-word and verifies both loads. |
| §7 | results/k12.json supplies the earlier weights. Second differences and piecewise integration independently reproduce overlapping_blocks/results.json. The running maximum attains the historical join profile. |
| §§8–9 | audit/REPORT.md and replay.txt preserve the historical AI review and output. lean/README.md lists remaining premises. |

The six unchanged files from revision 596b43997f4ed4999430037315ea92c223c1b34b are the two peer_review files, results/k12.json and the three overlapping_blocks files. The portable adaptation of the d970e46 audit reads packaged inputs in place of git show, writes temporary diagnostics and compares the published loads and fraction. Its small brute force control ends at length 16. The original direct enumeration used Apple Clang 14.0.3 on arm64 Darwin 25.6.0. The historical log reports 22.06 seconds for the optimized binary and 33.38 seconds with undefined-behaviour checks. Timings are machine specific.

## Optional exhaustive reproduction

The following commands are deliberately separate. They may take minutes or longer and were not run for this edition. They require a POSIX shell and Clang or GCC with C++17. Use an empty working copy. No Lean process is involved.

    sh replay.sh

The adjacent-change traversal should end with "finished 2215032047". The wrapper compares the complete transcript before invoking the checker. For the independent direct-colour traversal run

    mkdir direct-run
    c++ -std=c++17 -O3 audit/enumerate.cpp -o direct-run/enumerate
    direct-run/enumerate > direct-run/tree.txt
    cmp direct-run/tree.txt audit/tree.txt
    python3 -I -B audit/audit.py direct-run/tree.txt

Stop on any nonzero exit. The two traversals have different internal node counts. The direct tree has 1,742,145,649 live nodes. Neither the stored tree nor a digest proves that a traversal actually visited every required assignment. See Section 8 for coverage arguments.

## Paper and archive

The PDF was built with TeX Live 2024. From paper/ run twice in a separate working copy

    SOURCE_DATE_EPOCH=1798588800 pdflatex -no-shell-escape -halt-on-error erdos1186.tex

Fonts and tool versions can affect PDF bytes. To reconstruct the distribution using the supplied PDF, run the following before creating any extra files in the tree. The packer only reads manifest entries and refuses extra files, links or changed inputs. Supply a new destination outside this directory.

    python3 -I -B pack.py ../rebuilt.zip

The ZIP uses sorted names, fixed UTC date fields, Unix mode 0644 and stored entries without compression. SHA256SUMS covers every payload file except itself. The external digest covers the entire archive including the manifest.
