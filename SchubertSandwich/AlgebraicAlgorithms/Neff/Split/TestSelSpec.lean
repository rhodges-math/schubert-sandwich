import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestInterface

/-! # Tests selection: contracts of the three gadget families

`neffSelectionTests_of_sturmCore` (in `TestSelMain.lean`) is assembled from three gadget families,
each stated here as a `Prop` structure over abstract schedules so that the families can be built
and checked independently:

* `LineGadgets avoid variation bits`: the segment test `rationalLineAvoidsRoots` and the two contour
  variation words (`t = 0, 1`) of a node record on a segment `[a, b]` (input `lineTestInputs p a
  b`).
* `CandGadget cand slots bits`: the candidate bank, a fixed slot layout of the centers of
  `rationalNeffSplittingCandidates` (all of them dyadic, `m / 2 ^ c`), with a valid bit per slot.
* `PassGadget pass bits`: for one option `(m / 2 ^ c, band)`, the pass bit of
`rationalNeffSplitPass`
  followed by the selection record bits (center record, band word, the two cone degree words).
-/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-! ## Line gadgets -/

/-- The segment test and the contour variation words of a node record on `[a, b]`. -/
structure LineGadgets (avoid variation : ℕ → ℕ → LayerSchedule) (bits : ℕ → ℕ → ℕ → ℕ) : Prop where
  avoid_literal : ∀ q degree,
    (avoid q degree).literalCount = scaledPolynomialRecordWidth q + 2 * (3 * 2 ^ q)
  variation_literal : ∀ q degree,
    (variation q degree).literalCount = scaledPolynomialRecordWidth q + 2 * (3 * 2 ^ q)
  avoid_result : ∀ q degree, 1 ≤ (avoid q degree).resultCount
  variation_result : ∀ q degree, 2 * 2 ^ q ≤ (variation q degree).resultCount
  avoid_directory : ∀ {q degree : List Bool → ℕ}, UnaryFn q → DirectoryNat degree →
    LayerDirectory (fun x => avoid (q x) (degree x))
  variation_directory : ∀ {q degree : List Bool → ℕ}, UnaryFn q → DirectoryNat degree →
    LayerDirectory (fun x => variation (q x) (degree x))
  avoid_depth : ∀ {q degree : List Bool → ℕ}, UnaryFn q → DirectoryNat degree →
    UnaryFn (fun x => (avoid (q x) (degree x)).depth)
  variation_depth : ∀ {q degree : List Bool → ℕ}, UnaryFn q → DirectoryNat degree →
    UnaryFn (fun x => (variation (q x) (degree x)).depth)
  bits_poly : ∃ C k : ℕ, ∀ degree pBits endBits,
    bits degree pBits endBits ≤ C * (degree + pBits + endBits + 2) ^ k
  avoid_eval : ∀ {q degree pBits endBits : ℕ}, bits degree pBits endBits < 2 ^ q →
    ∀ (p : GaussianScaledPolynomial) (a b : GaussianFraction), p.numerator.natDegree ≤ degree →
      p.FitsPrefix (degree + 1) pBits → a.Fits endBits → b.Fits endBits →
      (avoid q degree).contents (fun i => lineTestInputs p a b (Fin.cast (avoid_literal q
        degree) i))
        (avoid q degree).depth 0 = rationalLineAvoidsRoots p.value a.value b.value
  variation_eval : ∀ {q degree pBits endBits : ℕ}, bits degree pBits endBits < 2 ^ q →
    ∀ (p : GaussianScaledPolynomial) (a b : GaussianFraction), p.numerator.natDegree ≤ degree →
      p.FitsPrefix (degree + 1) pBits → a.Fits endBits → b.Fits endBits →
      ∀ (t : Fin 2) (bit : Fin (2 ^ q)),
        (variation q degree).contents
            (fun i => lineTestInputs p a b (Fin.cast (variation_literal q degree) i))
            (variation q degree).depth (t.val * 2 ^ q + bit.val) =
          modularBit ((rationalContourVariation p.value a.value b.value (t.val : ℚ) : ℕ)
            : Word q) bit

/-! ## Candidate bank -/

/-- Slots of the candidate bank: `2 ^ candSlotBits q`. -/
abbrev candSlotBits (q : ℕ) : ℕ := 2 * q + 5

/-- The candidate centers of `rationalNeffSplittingCandidates` at a node of degree `d` with
`radiusBits = r`, `clearanceBits = c`, as numerators over `2 ^ c`, one slot each (`none` = unused),
in list order; each slot of the schedule output is a valid bit followed by the numerator word. -/
structure CandGadget (cand : ℕ → ℕ → ℕ → ℕ → LayerSchedule)
    (slots : (q : ℕ) → ℚ[X] → ℕ → ℕ → Fin (2 ^ candSlotBits q) → Option ℤ)
    (bits : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  literal : ∀ q d r c, (cand q d r c).literalCount = scaledPolynomialRecordWidth q
  result : ∀ q d r c, 2 ^ candSlotBits q * (1 + 2 ^ q) ≤ (cand q d r c).resultCount
  directory : ∀ {q d r c : List Bool → ℕ}, UnaryFn q → DirectoryNat d → DirectoryNat r →
    DirectoryNat c → LayerDirectory (fun x => cand (q x) (d x) (r x) (c x))
  depth : ∀ {q d r c : List Bool → ℕ}, UnaryFn q → DirectoryNat d → DirectoryNat r →
    DirectoryNat c → UnaryFn (fun x => (cand (q x) (d x) (r x) (c x)).depth)
  bits_poly : ∃ C k : ℕ, ∀ d r c w, bits d r c w ≤ C * (d + r + c + w + 2) ^ k
  bits_ge : ∀ d r c w, d + r + c + 4 ≤ bits d r c w
  list : ∀ q (P : ℚ[X]) r c, 2 ≤ P.natDegree → P.natDegree + r + c + 4 ≤ 2 ^ q →
    (List.ofFn (slots q P r c)).filterMap (Option.map fun m : ℤ => (m : ℚ) / 2 ^ c) =
      rationalNeffSplittingCandidates P (-((c + P.natDegree : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ)
        ((2 : ℚ) ^ r) ((1 / 2 : ℚ) ^ c)
  bound : ∀ q (P : ℚ[X]) r c s m, slots q P r c s = some m → |m| ≤ 2 ^ (r + c + 4)
  eval : ∀ q d r c w (rec : GaussianScaledPolynomial) (P : ℚ[X]), 2 ≤ d → P.natDegree = d →
    rec.value = P.map (algebraMap ℚ GaussianRational) → rec.numerator.natDegree ≤ d →
    rec.FitsPrefix (d + 1) w → bits d r c w < 2 ^ q → ∀ s : Fin (2 ^ candSlotBits q),
      (cand q d r c).contents (fun i => scaledPolynomialRecordBits rec (Fin.cast (literal q
        d r c) i))
          (cand q d r c).depth (s.val * (1 + 2 ^ q)) = (slots q P r c s).isSome ∧
        ∀ bit : Fin (2 ^ q),
          (cand q d r c).contents
              (fun i => scaledPolynomialRecordBits rec (Fin.cast (literal q d r c) i))
              (cand q d r c).depth (s.val * (1 + 2 ^ q) + 1 + bit.val) =
            modularBit (((slots q P r c s).getD 0 : ℤ) : Word q) bit

/-! ## Pass block -/

/-- The center `m / 2 ^ c` as a real Gaussian fraction. -/
def centerFraction (c : ℕ) (m : ℤ) : GaussianFraction := ⟨m, 0, 2 ^ c, Nat.two_pow_pos c⟩

/-- Node record, then the center numerator word, then the band word. -/
noncomputable def passInputs {q : ℕ} (rec : GaussianScaledPolynomial) (m : ℤ) (band : ℕ) :
    Fin (scaledPolynomialRecordWidth q + 2 * 2 ^ q) → Bool :=
  (bitSource (scaledPolynomialRecordWidth q)).carryInputs (scaledPolynomialRecordBits rec)
    (carryInputs (modularBit (m : Word q)) (modularBit (band : Word q)))

/-- One option `(m / 2 ^ c, band)`: output bit `0` is the pass bit, bits `1 ..` are those of
`neffSelectionBit` for `some (centerFraction c m, ⟨m / 2 ^ c, band⟩)`. -/
structure PassGadget (pass : ℕ → ℕ → ℕ → ℕ → LayerSchedule) (bits : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  literal : ∀ q d r c, (pass q d r c).literalCount = scaledPolynomialRecordWidth q + 2 * 2 ^ q
  result : ∀ q d r c, neffSelectionWidth q ≤ (pass q d r c).resultCount
  directory : ∀ {q d r c : List Bool → ℕ}, UnaryFn q → DirectoryNat d → DirectoryNat r →
    DirectoryNat c → LayerDirectory (fun x => pass (q x) (d x) (r x) (c x))
  depth : ∀ {q d r c : List Bool → ℕ}, UnaryFn q → DirectoryNat d → DirectoryNat r →
    DirectoryNat c → UnaryFn (fun x => (pass (q x) (d x) (r x) (c x)).depth)
  bits_poly : ∃ C k : ℕ, ∀ d r c w, bits d r c w ≤ C * (d + r + c + w + 2) ^ k
  eval : ∀ q d r c w (b : NeffRecursionBudget) (rec : GaussianScaledPolynomial) (P : ℚ[X])
    (m : ℤ) (band : ℕ), b.radiusBits = r → b.clearanceBits = c → 2 ≤ d → P.natDegree = d →
    rec.value = P.map (algebraMap ℚ GaussianRational) → rec.numerator.natDegree ≤ d →
    rec.FitsPrefix (d + 1) w → bits d r c w < 2 ^ q → |m| ≤ 2 ^ (r + c + 4) → band < 2 * d + 1 →
    ∀ j : Fin (neffSelectionWidth q),
      (pass q d r c).contents (fun i => passInputs rec m band (Fin.cast (literal q d r c) i))
          (pass q d r c).depth j.val =
        if j.val = 0 then
          rationalNeffSplitPass P (b.atDegree d).cap (b.atDegree d).clearance
            (b.atDegree d).contourRadius ⟨(m : ℚ) / 2 ^ c, band⟩
        else neffSelectionBit (b.atDegree d) P
          (some (centerFraction c m, ⟨(m : ℚ) / 2 ^ c, band⟩)) j

end RelativizedClasses
