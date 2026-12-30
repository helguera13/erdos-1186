# An Improved Lower Bound for Monochromatic Four-Term Arithmetic Progressions in Two-Coloured Intervals

**1.0.0 • Mathematical proposal awaiting review • 30 December 2026**

[Read the paper](paper/erdos1186.pdf) or inspect the [LaTeX source](paper/erdos1186.tex).
Daniel Helguera directed the project. See [AI contributions](AI_DISCLOSURE.md) before citing this work.

For two colours on n consecutive integers, count each monochromatic progression once with positive difference. The proposed estimate is
**f₄(n) ≥ C n² − O(n)** with C = 0.0023077386096098835… > 1/434.
The [exact rational](audit/fraction.txt) uses the n² convention. The result concerns k = 4 of [Erdős #1186](https://www.erdosproblems.com/1186). Optimality, human review and priority remain open.

## Package integrity

From the directory containing the ZIP, run `shasum -a 256 -c erdos-1186-1.0.0.zip.sha256`. Inside the extracted directory, run `shasum -a 256 -c SHA256SUMS`. These checks establish file integrity only.

## Check the evidence

Run from the extracted directory with Python 3.9 or later.

    python3 -I -B tests/regression.py
    python3 -I -B overlapping_blocks/verify.py
    python3 -I -B audit/audit.py

These commands check stored evidence. Coverage depends on the archived C++ searches. [Reproduction guide](REPRODUCIBILITY.md) explains how to distinguish these levels. The [second audit](audit/REPORT.md) derives the coefficient separately. The [Lean supplement](lean/README.md) establishes a conditional threshold via a smaller certificate.

## Review status

This is a computer-assisted candidate proof. See [changes](CHANGELOG.md), [licensing and exceptions](LICENSE.md) and [deposit notes](ZENODO.md). No DOI has been assigned by this package. The citation file identifies Daniel Helguera as Project Lead.
