# Third-party material

The 229 Lean files under [vendor/complexitylib/](vendor/complexitylib) are unchanged sources of
complexitylib, which is under the same license as this repository. All Lean sources under
`SchubertSandwich/` are by the author of this repository and under its license.

## Vendored files

- Files: 229 Lean sources under `vendor/complexitylib/Complexitylib/`, the part of the library
  imported by this repository.
- Source: [SamuelSchlesinger/complexitylib](https://github.com/SamuelSchlesinger/complexitylib):
  142 files at commit `d29dc5d8d97de36b7425ded7fd046931a4b6d9fb`, and 87 files at commit
  `1d31cd7627ebca5290ae808c15ed74a49d227baa` of the branch `dev`, which contains the Cook–Levin
  theorem.
- License: Apache License 2.0, reproduced in
  [vendor/complexitylib/LICENSE](vendor/complexitylib/LICENSE) (the same file at both commits).
- Modifications: none.
- Record: [vendor/complexitylib/UPSTREAM_SOURCES.json](vendor/complexitylib/UPSTREAM_SOURCES.json)
  lists each file with its upstream commit and hash. `verify_bundle.py` checks them.

## Downloaded dependencies

These packages are downloaded by Lake at the revisions pinned in `lakefile.toml` and
`lake-manifest.json`. They are not included in this repository and keep their own
licenses.

- Tau Ceti: [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti), commit
  `48fe7a5f9ba49e3b1c11a72f54f665abc128b36a` (Apache License 2.0).
- Mathlib: [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4), commit
  `b2bf051988bf69448bce88722cc09a05fea31662` (Apache License 2.0).
- Their own dependencies, pinned in `lake-manifest.json`: plausible, LeanSearchClient,
  importGraph, proofwidgets, aesop, Qq, batteries (Apache License 2.0) and Cli (MIT License).

## Project license

This repository is licensed under the Apache License 2.0; see [LICENSE](LICENSE) and
[NOTICE](NOTICE).
