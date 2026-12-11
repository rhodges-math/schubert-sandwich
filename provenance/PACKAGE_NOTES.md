# Source scope and verification

This repository contains the 4366-module Lean library `SchubertSandwich`, in twenty parts:

- 39 modules of `SchubertSandwich/LinearProgramming/` (exact rational linear algebra and linear
  programming);
- 42 of `SchubertSandwich/Encodings/` (binary encodings and their polynomial-time codecs);
- 10 of `SchubertSandwich/RationalRotations/` (rational rotations);
- 70 of `SchubertSandwich/DyadicEvaluation/` (dyadic evaluation of trigonometric and polynomial
  maps);
- 324 of `SchubertSandwich/FlagVarieties/` (flag varieties and Schubert cells);
- 66 of `SchubertSandwich/Permutations/` (finitary permutations, words and inversion length);
- 95 of `SchubertSandwich/SchubertPolynomials/` (Schubert polynomials and their structure
  constants);
- 20 of `SchubertSandwich/AnalyticNullSets/` (zero sets of real-analytic functions);
- 251 of `SchubertSandwich/PolynomialSystems/` (polynomial zero sets, sign conditions and
  polynomial arithmetic);
- 243 of `SchubertSandwich/RealAlgebraicSets/` (connected components and paths in real algebraic
  sets);
- 203 of `SchubertSandwich/SchubertIntersections/` (Schubert structure constants as generic
  intersection numbers, and Monk's rule);
- 117 of `SchubertSandwich/CompactIncidence/` (the compact incidence map);
- 23 of `SchubertSandwich/CubeCovers/` (cube covers and certified affine data);
- 8 of `SchubertSandwich/ConditionalCounting/` (local geometry of exact fiber counts);
- 258 of `SchubertSandwich/RelativizedClasses/` (relativized, randomized and space-bounded
  complexity classes);
- 1499 of `SchubertSandwich/AlgebraicAlgorithms/` (uniform parallel algorithms for real algebraic
  computation);
- 44 of `SchubertSandwich/RangeAvoidance/` (range avoidance);
- 301 of `SchubertSandwich/Permanents/` (the parsimonious Cook–Levin theorem, interval
  permanents and the completeness of the zero-one permanent);
- 20 of `SchubertSandwich/StrongHardness/` (Korten and Santhanam's strong hardness hypothesis,
  prime isolation and the isolating decoder);
- 733 of `SchubertSandwich/Paper/` (the paper).

The general libraries import only Mathlib, Tau Ceti, the vendored complexitylib and each other, as
recorded in `LIBRARY_MANIFEST.json`, and none imports `SchubertSandwich/Paper/`. All local imports
are included. Every module is in the import closure of the audit module
`SchubertSandwich.Paper.Audit`. The 229 vendored complexitylib modules under
`vendor/complexitylib/` are exactly those in that import closure. Mathlib (`b2bf051`) and Tau
Ceti (`48fe7a5`) are pinned public Lake dependencies and are not included.

## Source preparation

`LOCAL_MODULES.json` records, for every module, the path and hash in this release.
`LIBRARY_MANIFEST.json` (in the repository root) records the version, folder and file hashes of
each general library, and `vendor/complexitylib/UPSTREAM_SOURCES.json` the upstream commit and
hash of each vendored file.

## Verification records

- `BUILD_CHECK.json`: the full build of this snapshot with `build.py`, in which every local module
  was compiled; the whole-environment axiom audit (the axioms reachable from all declarations of the
  `SchubertSandwich` modules); and the Batteries linters over all of them.
- `ENDPOINT_AUDIT.txt`: the output of `SchubertSandwich/Paper/Audit.lean`: the axioms of every
  declaration of the statement index.
- `DEPENDENCIES.json`: the pinned Lake packages.
- `LOCAL_MODULES.json`: the module inventory.
- `SOURCE_COMMIT.json`: the commit of the development tree.
