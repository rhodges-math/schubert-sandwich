# Vendored complexitylib sources

This directory holds 229 Lean source files of complexitylib
(`SamuelSchlesinger/complexitylib`), the part of the library imported by this repository:
polynomial-time functions and languages on deterministic multi-tape Turing machines
(`Complexity.FP`, `Complexity.P`), canonical encodings, the tools used to prove membership in
`Complexity.FP`, and the Cook–Levin theorem (`SAT.NPComplete_language`). They form the
`Complexitylib` library of this repository's Lake package (`srcDir = "vendor/complexitylib"` in
`lakefile.toml`); the module names are unchanged.

The files come from two upstream commits:

- 142 files from `d29dc5d8d97de36b7425ded7fd046931a4b6d9fb`;
- 87 files from `1d31cd7627ebca5290ae808c15ed74a49d227baa` (branch `dev`, 2026-10-21), which contains the Cook–Levin
  theorem.

All files are unchanged. `UPSTREAM_SOURCES.json` records every file with its upstream commit and
SHA-256 hash; `verify_bundle.py` checks them.

## License

The files are licensed under the Apache License 2.0; the upstream `LICENSE`, the same at both
commits, is reproduced unchanged in this directory, and the copyright notices are retained in the
files.
