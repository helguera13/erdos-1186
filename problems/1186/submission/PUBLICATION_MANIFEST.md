# Standalone evidence package for Erdős #1186

**Proposed contents only.** No release, licence grant or consent to share is implied. This package supports a proposed lower bound for $k=4$. It includes an AI-generated mathematical explanation for checking the argument. The contributor's own write-up belongs separately with the eventual submission.

## Exact inclusion list

Preserve these eleven regular files at the paths shown, relative to a clean package root. Copy only their contents, without symlinks, file ownership, extended attributes or directory metadata from the working tree. Start with [the explanation](MATHEMATICAL_EXPLANATION.md) and [the verification instructions](REPRODUCIBILITY.md).

```text
problems/1186/submission/MATHEMATICAL_EXPLANATION.md
problems/1186/submission/REPRODUCIBILITY.md
problems/1186/submission/AI_DISCLOSURE.md
problems/1186/submission/PUBLICATION_MANIFEST.md
problems/1186/src/cell_replay.cpp
problems/1186/src/direct_bound.py
problems/1186/results/k12.json
problems/1186/results/cells8.txt
problems/1186/results/cells12.txt
problems/1186/peer_review/transitions.cpp
problems/1186/peer_review/transitions50.txt
```

The first four files supply the argument, coverage reasoning, commands, attribution and inventory. The next five supply the local calculation and saved evidence. The final two retain an independent way to regenerate the exclusions and compare all 214 complement classes. The original filenames keep the code and relative links usable. [AI disclosure](AI_DISCLOSURE.md) distinguishes the two implementations from a human review.

## Research input identities

The following SHA-256 values identify the seven original source and data files at the consolidated research snapshot of 20 December 2026. Run `shasum -a 256` on each from `problems/1186/`, or pass this block to `shasum -a 256 -c -` there. These digests identify bytes. They do not prove coverage or authenticate a release.

```text
75cfe39851efd937c708045c26cf2ae17825be693cbde93c4e44b5d4d9235e22  src/cell_replay.cpp
12e4392fa936f5511287f0ee98195e6aca18c5828731946ed13a03f69947be64  src/direct_bound.py
96f33a18baa9c804afa010e0910bd579da6a61bfdca88aa3702fa0b8b1d623c0  results/k12.json
113e32f6e644ff732104e017a79368c9328e5ad9f3a9f57a9e4e6b9d5f2917f9  results/cells8.txt
23bac2cbe6c9037c516d3d16cdfd3f0d390bac869fe2a79477fc639edf825210  results/cells12.txt
8d72ddbb4ee9afc97bead8c82e0e06aa9660c018b6c6548864601c3143f4f8f2  peer_review/transitions.cpp
3edf3c23e717776b659db9109b7d5c0ff502e7549b3ea0db8439a592018cdd99  peer_review/transitions50.txt
```

## Third-party material

Exclude `references/gcy-p70-ext-erdos1186-bsmooth-v1.0.1.zip` and **all** its members, including PAPER.md, software, Lean source, manifests, certificates and `certs/w_cert_L43.json`. The laboratory found no licence statement inside the ZIP. Redistribution rights remain unconfirmed. Verify the terms and scope or obtain permission before any future inclusion.

Credit Sonny (GoCheckYourself.org), [*Multiplicative B-Smooth Packing & Unconditional Lower Bounds for Erdős Problem #1186*, Zenodo v1.0.1](https://zenodo.org/records/25430834). The primary calculation reconstructs the short inequalities and uses local weights. For the optional comparator, [the separate procedure](REPRODUCIBILITY.md) gives the public download, SHA-256, member name, capacity test and exact arithmetic. It executes no archive code. Cite [the problem](https://www.erdosproblems.com/1186), [guide](https://erdosproblemaday.com/guide) and other external works by link. Keep downloaded pages and source excerpts out.

## Exclusions and release checks

Everything outside the list is excluded by default. The following exclusions matter for privacy and reproducibility.

- Omit `SUBMISSION_NOTES.md`, drafts, private correspondence, personal contact and credit details, local paths, account data, transcripts, credentials, repository metadata, unrelated problems and system files.
- Omit all of `lean/`, `runs/`, `.build/`, `references/`, historic pilot and overnight artifacts, logs, checkpoints, caches, binaries and legacy experiments. No formal verification is represented.
- Omit the full-tree drivers `reproduce.py`, `src/chain_check.py` and `peer_review/verify.py`. They depend on additional historical or third-party inputs. The compact commands use `src/direct_bound.py` and the two bounded search programs.
- Omit the original internal handoffs, historical proofs, referee narrative, full audit transcripts and wider checksum lists. They refer to omitted material or earlier status labels. The standalone explanation supplies the proof with both clarifications. The disclosure records the limits of AI review.

Before any authorized release, confirm rights and attribution for the listed material, review the actual staged contents for personal data and check the eleven paths against this list. Verify the hashes, links and commands on a disposable extraction. Keep its new scratch files out of the release. Generate a digest for the final archive separately if desired. Distribution to a reviewer and public posting each require the contributor's decision.
