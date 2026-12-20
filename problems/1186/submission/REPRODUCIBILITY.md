# Reproducing the proposed four-term lower bound

Start at the package root containing `problems/1186/`. Preserve LF line endings. Use a POSIX shell and Python 3.9+ with its standard library. Regeneration also needs C++17 and writable scratch space. Replace `clang++` with `g++` if needed. The parity program uses the Clang/GCC parity intrinsic. The recorded environment was Darwin arm64, Python 3.9.6 and Apple Clang 14.0.3. No solver, network, randomness, Git checkout or Lean installation is needed for the main claim.

## Minimum files by task

Paths below are relative to `problems/1186/`. The [manifest](PUBLICATION_MANIFEST.md) defines the distribution.

| Task | Files |
|---|---|
| Assess the argument and coverage | [submission/MATHEMATICAL_EXPLANATION.md](MATHEMATICAL_EXPLANATION.md), especially §§2, 4–7, gives the analytical proof and search invariants. |
| Regenerate exclusions and words | [src/cell_replay.cpp](../src/cell_replay.cpp) with the two calls below. No seed files required. |
| Supply the smooth weights | [results/k12.json](../results/k12.json), specifically its 759 `weights` entries divided by $10^7$. Its `lower_bound` is the earlier packing before the residue correction. |
| Check saved output or compare fresh output | [results/cells8.txt](../results/cells8.txt) and [results/cells12.txt](../results/cells12.txt). Both can instead be generated from source. |
| Reconstruct hits, prices, all loads and the exact coefficient | [src/direct_bound.py](../src/direct_bound.py) reads only the three files under `results/` listed above. |
| Optional second exhaustion | [peer_review/transitions.cpp](../peer_review/transitions.cpp) and [peer_review/transitions50.txt](../peer_review/transitions50.txt). The latter is a comparison target. |

A fresh derivation needs the argument, two source files and one weight certificate. The saved outputs permit byte comparisons. The historical arguments in `proofs/rough_chains.md` and `proofs/position_weights.md` are incorporated into the standalone explanation with the endpoint and public-base clarifications. The original optimizer, combined driver and historical proofs are unnecessary at runtime.

## 1. Check saved arithmetic

```sh
(
  set -eu
  cd problems/1186
  python3 -B src/direct_bound.py
)
```

Expected key lines follow. The step masses appear in §5 of the explanation.

```text
First costs [(10, 20), (11, 46), (12, 80), (13, 199)]
Products 2616 maximum 85799999999 capacity 85800000000
Direct coefficient 11434918717625005790575088299334707553/6958087159889679035785683120000000000000 > 1/609
```

For the final fraction $a/b$, $609a-b=5778339143949490674545654294836899777$. Use integers throughout. The original JSON scale $360360=42\cdot8580$ cancels against the same factor in its denominator. The largest load has only one unit of slack at scale $8580\cdot10^7$.

For a negative control after a successful run, increase the numerator at $u=1664$ by one **in memory**. The checker must reject this input.

```sh
(
  set -eu
  cd problems/1186
  python3 -B - <<'PY'
import json
from pathlib import Path
from unittest.mock import patch
from src.direct_bound import verify
data = json.loads(Path("results/k12.json").read_text())
data["weights"]["1664"] += 1
with patch("json.loads", return_value=data):
    try:
        verify()
    except ValueError:
        print("Rejected one-unit overweight")
    else:
        raise SystemExit("Unexpected acceptance")
PY
)
```

Stored arithmetic establishes consistency of the supplied records. Even the expected node counts cannot establish completeness on their own.

## 2. Regenerate the finite evidence

Build in a fresh directory, compare both full outputs and run the arithmetic on the regenerated files. Without the two saved outputs omit the two `cmp` lines. Retain the printed scratch path for diagnosis. Restart the block on failure. Never treat a partial output as an exclusion.

```sh
(
  set -eu
  cd problems/1186
  mkdir -p .build
  work=$(mktemp -d .build/cells.XXXXXX)
  echo "$work"
  mkdir "$work/results"
  cp results/k12.json "$work/results/"
  clang++ -std=c++17 -O3 src/cell_replay.cpp -o "$work/cells"
  "$work/cells" 43 8 0 32768 > "$work/results/cells8.txt"
  "$work/cells" 50 12 0 32768 > "$work/results/cells12.txt"
  cmp "$work/results/cells8.txt" results/cells8.txt
  cmp "$work/results/cells12.txt" results/cells12.txt
  checker="$PWD/src/direct_bound.py"
  cd "$work"
  python3 -B "$checker"
)
```

Both calls cover the full half-open seed range $[0,32768)$. The recorded single-thread times were 1.61 and 20.07 seconds, excluding compilation. Allow several minutes on other machines and a few MiB of scratch space plus compiler overhead.

| Target and cutoff | Expected output |
|---|---|
| 43, 8 | Nine `E` rows at lengths 35–43 with zero violations. Final `N 0 32768 97702281`. |
| 50, 12 | `P length cost word` rows. At 47 the counts for costs 10, 11, 12 are 4, 20, 162. At 48 the counts for 11, 12 are 4, 20. At 49 there are 4 at 12. None reach 50. Final `N 0 32768 1742113289`. |

Each word represents one complement class, with the leftmost assigned colour in the low bit. Use the **old** length in the endpoint test. Check both the algorithm and the recorded calls against [§7](MATHEMATICAL_EXPLANATION.md). A smaller target could leave zero counters for lengths never tested.

## 3. Optional independent enumeration

The second algorithm branches on adjacent changes $z_i=c(i)\oplus c(i+1)$. Fixing the first colour recovers a unique word up to complement. A hit requires even parity on each of the three intervening blocks of changes. Each progression is tested when its last variable is assigned. Both assignments are tried in a permuted order. Completed tests persist. The program checks that exactly the required prefix variables are present at every observation length. Thus pruning above 12 cannot lose a low-cost prefix. The recorded single-thread replay took 48.03 seconds.

```sh
(
  set -eu
  cd problems/1186
  mkdir -p .build
  work=$(mktemp -d .build/parity.XXXXXX)
  echo "$work"
  clang++ -O3 -std=c++17 peer_review/transitions.cpp -o "$work/parity"
  "$work/parity" 50 12 > "$work/changes.txt"
  cmp "$work/changes.txt" peer_review/transitions50.txt
  tail -n 1 "$work/changes.txt"
)
```

Expect `finished 2215032047`. To compare the byte-matched output with the middle-interval classes, use this reader. The change vector is invariant under complementation.

```sh
(
  set -eu
  cd problems/1186
  python3 -B - <<'PY'
from collections import Counter
from pathlib import Path
a, b, hist = Counter(), Counter(), {}
for line in Path("results/cells12.txt").read_text().splitlines():
    if line.startswith("P "):
        n, t, x = map(int, line.split()[1:])
        a[n, t, (x ^ (x >> 1)) & ((1 << (n-1))-1)] += 1
for line in Path("peer_review/transitions50.txt").read_text().splitlines():
    tag, *fields = line.split()
    if tag == "changes":
        b[tuple(map(int, fields))] += 1
    if tag == "histogram":
        hist[int(fields[0])] = list(map(int, fields[1:]))
for n in [*range(35,44), 47, 48, 49, 50]:
    minimum = n - (34 if n <= 43 else 37)
    if len(hist[n]) != 13 or any(hist[n][:minimum]):
        raise SystemExit(f"Unexpected histogram at {n}")
if a != b or len(a) != 214 or sum(a.values()) != 214:
    raise SystemExit("Class mismatch")
print("Short exclusions and 214 complement classes agree")
PY
)
```

The historical AI review also derived the transfer by counting lattice points and checked all $2^{17}$ binary words as a control. The commands here cover the finite inputs and main arithmetic without importing its wider audit. Shared hardware, compiler and definitions limit independence. Neither replay checks the mathematical transfer in a proof kernel.

## 4. Optional comparison with Sonny

This step has no bearing on the local coefficient. Obtain [Sonny's versioned ZIP](https://zenodo.org/records/25430834/files/gcy-p70-ext-erdos1186-bsmooth-v1.0.1.zip) from [Zenodo v1.0.1](https://zenodo.org/records/25430834) separately. Set `SONNY_ZIP` to its local path. Compare PAPER.md §§2–4 and the short table with the first search. The following reads only the length-43 JSON as data, checks the digest and all product capacities, then computes the base and the two alternative corrections.

```sh
python3 -B - "$SONNY_ZIP" <<'PY'
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import json, sys
path = Path(sys.argv[1])
if sha256(path.read_bytes()).hexdigest() != "82cf6db9f785960b33f703038ae3a56341ef1deef1db326ae93caeb694f69294":
    raise SystemExit("Unexpected archive")
with ZipFile(path) as archive:
    data = json.loads(archive.read("certs/w_cert_L43.json"))
D = data["D"]
p = {int(u): Q(a,D) for u,a in data["weights"].items()}
if len(p) != 901 or D != 10**7 or p[1] != Q(1,40):
    raise SystemExit("Unexpected certificate")
loads = {}
for u, w in p.items():
    if u <= 0 or 30030**u.bit_length() % u or w <= 0:
        raise SystemExit("Invalid support or weight")
    for r in range(1,15):
        loads[u*r] = loads.get(u*r,0) + (43-3*r)*w
if len(loads) != 2588 or max(loads.values()) > 1:
    raise SystemExit("Invalid packing")
rho = Q(5760,30030)
base = 9*rho/84 * sum(w/u for u,w in p.items())
def density(m):
    return rho / ((m-1)*m*(m+1))
first = base + sum(9*(82-m)*density(m)/40 for m in range(43,82))
second = first + sum((m-34)*density(m) for m in range(35,43))
print(base, first-base, second-base, sep="\n")
PY
```

Expect the §4 base $355335756637570207956354422051/331384269852818222040000000000000$ and increments $216/950257$ and $71352/210006797$, each relative to that base. No third-party code needs to run.
