
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.TriangleCounts
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DeterminantGcdInitial

/-! # An exact rational boundary-root test -/

namespace PolynomialSystems

open Polynomial Finset Set
open scoped Polynomial

/-- The determinant common factor of the two rational line components. -/
noncomputable def rationalLineRootPolynomial (q : GaussianRational[X]) (a b : GaussianRational) :
    ℚ[X] :=
  let w := rationalLinePolynomial q a b
  determinantPolynomialGcdInitial (rationalComponentPolynomial w false) (rationalComponentPolynomial
    w true)

private theorem rationalLineRootPolynomial_map (q : GaussianRational[X]) (a b : GaussianRational) :
    (rationalLineRootPolynomial q a b).map (Rat.castHom ℝ) =
      normalize (lineRootPolynomial (q.map GaussianRational.toComplex)
        (GaussianRational.toComplex a) (GaussianRational.toComplex b)) := by
  simp only [rationalLineRootPolynomial, determinantPolynomialGcdInitial_eq,
    normalize_euclideanGcd_map,
    rationalComponentPolynomial_map, rationalLinePolynomial_map, lineRootPolynomial]

/-- Check both endpoints and count the remaining zeros of the common factor
inside the unit interval. -/
noncomputable def rationalLineAvoidsRoots (q : GaussianRational[X]) (a b : GaussianRational)
    : Bool :=
  let g := rationalLineRootPolynomial q a b
  let variation := fun t => signVariation (determinantSturmSignListInitial g g.derivative t)
  decide (g.eval 0 ≠ 0 ∧ g.eval 1 ≠ 0 ∧ variation 0 - variation 1 = 0)

/-- The rational test rejects a simple root anywhere on the closed segment. -/
theorem rationalLineAvoidsRoots_eq_true_iff (q : GaussianRational[X]) (a b : GaussianRational)
    (hq : (q.map GaussianRational.toComplex).Separable)
    (hab : GaussianRational.toComplex a ≠ GaussianRational.toComplex b) :
    rationalLineAvoidsRoots q a b = true ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (q.map GaussianRational.toComplex).eval
          (contourPoint (GaussianRational.toComplex a) (GaussianRational.toComplex b) t) ≠ 0 := by
  classical
  let g := rationalLineRootPolynomial q a b
  let gR := g.map (Rat.castHom ℝ)
  let P := q.map GaussianRational.toComplex
  let A := GaussianRational.toComplex a
  let B := GaussianRational.toComplex b
  let raw := lineRootPolynomial P A B
  have hgR : gR = normalize raw := rationalLineRootPolynomial_map q a b
  have hgSep : raw.Separable := lineRootPolynomial_separable hq hab
  have hsep : gR.Separable := hgR.symm ▸ hgSep.of_dvd (normalize_associated raw).dvd
  have heval (t : ℚ) : gR.eval (t : ℝ) = (↑(g.eval t) : ℝ) := eval_map_apply (Rat.castHom ℝ) t
  have hvar (t : ℚ) : signVariation (determinantSturmSignListInitial g g.derivative t) =
      sturmVariation gR gR.derivative t := by
    rw [determinantSturmSignListInitial_eq, orderedSturmSignList_ratCast, ← derivative_map]
    rfl
  have hzero (t : ℝ) : gR.eval t = 0 ↔ P.eval (contourPoint A B t) = 0 := by
    rw [← lineRootPolynomial_eval_eq_zero_iff]
    change gR.IsRoot t ↔ raw.IsRoot t
    rw [← mem_roots hsep.ne_zero, ← mem_roots hgSep.ne_zero, hgR, roots_normalize]
  have hleft : g.eval 0 ≠ 0 ↔ gR.eval 0 ≠ 0 := by
    have h := heval 0
    rw [Rat.cast_zero] at h
    simp [h]
  have hright : g.eval 1 ≠ 0 ↔ gR.eval 1 ≠ 0 := by
    have h := heval 1
    rw [Rat.cast_one] at h
    simp [h]
  dsimp only [rationalLineAvoidsRoots]
  change decide (g.eval 0 ≠ 0 ∧ g.eval 1 ≠ 0 ∧ _) = true ↔ _
  rw [decide_eq_true_eq, hleft, hright, hvar, hvar, Rat.cast_zero, Rat.cast_one]
  constructor
  · intro h t ht hz
    have hgt := (hzero t).mpr hz
    have ht₀ : 0 < t := ht.1.lt_of_ne (fun he => h.1 (he.symm ▸ hgt))
    have ht₁ : t < 1 := ht.2.lt_of_ne (fun he => h.2.1 (he ▸ hgt))
    have hcard := sturmVariation_sub_eq_card_roots hsep zero_le_one h.1 h.2.1
    rw [h.2.2, eq_comm, Finset.card_eq_zero] at hcard
    have htmem : t ∈ gR.roots.toFinset.filter (fun r => (0 : ℝ) < r ∧ r < 1) :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hsep.ne_zero).mpr hgt), ht₀, ht₁⟩
    simp [hcard] at htmem
  · intro h
    have h0 : gR.eval 0 ≠ 0 := fun hz => h 0 (by simp) ((hzero 0).mp hz)
    have h1 : gR.eval 1 ≠ 0 := fun hz => h 1 (by simp) ((hzero 1).mp hz)
    refine ⟨h0, h1, ?_⟩
    rw [sturmVariation_sub_eq_card_roots hsep zero_le_one h0 h1, Finset.card_eq_zero]
    apply Finset.filter_eq_empty_iff.mpr
    intro t ht hI
    exact h t ⟨hI.1.le, hI.2.le⟩
      ((hzero t).mp ((mem_roots hsep.ne_zero).mp (Multiset.mem_toFinset.mp ht)))

end PolynomialSystems
