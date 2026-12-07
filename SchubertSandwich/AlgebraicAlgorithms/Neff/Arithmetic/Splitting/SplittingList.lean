
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.DyadicSplit
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.MeanSplit
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.VacantSliver

/-! # The finite balanced splitting list -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators ComplexConjugate Classical

/-- Neff's mean and one list of translated quotient candidates for every dyadic height. -/
noncomputable def neffSplittingCandidates (p : ℝ[X]) (first last : ℤ) (cap clearance : ℝ)
    : List ℝ :=
  let q := p.map Complex.ofRealHom
  let mean := -q.nextCoeff.re / q.natDegree
  roundedSplittingCandidates p mean 0 cap clearance ++
    (List.range (last - first + 1).toNat).flatMap fun (j : ℕ) =>
      let exponent := first + Int.ofNat j
      (dyadicShiftQuotientCandidates q exponent).flatMap fun r =>
        roundedSplittingCandidates p r ((q.natDegree : ℝ) * (2 : ℝ) ^ exponent) cap clearance

private theorem neffSplittingCandidates_mem_shift {p : ℝ[X]} {first last j : ℤ} {cap clearance : ℝ}
    (hj : j ∈ Finset.Icc first last) {r : ℝ}
    (hr : r ∈ dyadicShiftQuotientCandidates (p.map Complex.ofRealHom) j) {x : ℝ}
    (hx : x ∈ roundedSplittingCandidates p r
      (((p.map Complex.ofRealHom).natDegree : ℝ) * (2 : ℝ) ^ j) cap clearance) :
    x ∈ neffSplittingCandidates p first last cap clearance := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
  let index := (j - first).toNat
  have hcast : (index : ℤ) = j - first := Int.toNat_of_nonneg (by omega)
  have hi : index < (last - first + 1).toNat := by omega
  have hexp : first + Int.ofNat index = j := by
    change first + (index : ℤ) = j
    rw [hcast]
    omega
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨index, List.mem_range.mpr hi, ?_⟩
  simp only [hexp]
  exact List.mem_flatMap.mpr ⟨r, hr, hx⟩

/-- The finite candidate list contains a grid point that balances both closed
cones, is in the radius cap, and is quantitatively separated from every root. -/
theorem exists_neffSplittingCandidate {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (hinj : Function.Injective roots) (reflect : ι ≃ ι)
    (hconj : ∀ i, roots (reflect i) = conj (roots i))
    (hn : 2 ≤ Fintype.card ι) {p : ℝ[X]} (hp : IsCoprime p p.derivative)
    (hfac : p.map Complex.ofRealHom = ∏ i, (X - C (roots i)))
    {radius cap clearance : ℝ} (hclearance : 0 < clearance) (hradius : 0 ≤ radius)
    (hbound : ∀ i, ‖roots i‖ ≤ radius) (hslack : 16 * clearance ≤ cap - radius)
    (hsep : ∀ z w : ℂ, (p.map Complex.ofRealHom).eval z = 0 →
      (p.map Complex.ofRealHom).eval w = 0 → z ≠ w → 160 * clearance < ‖z - w‖)
    {first last : ℤ} (hj : first ≤ last)
    (hfirst : (2 : ℝ) ^ first ≤ 8 * clearance * (Fintype.card ι : ℝ)⁻¹)
    (hlast : ((Fintype.card ι : ℝ)⁻¹ + 1) * radius ≤ (2 : ℝ) ^ last) :
    ∃ x ∈ neffSplittingCandidates p first last cap clearance,
      |x| < cap ∧ (∃ k : ℤ, x = (k : ℝ) * clearance) ∧
      (∀ side, 24 * (univ.filter fun i =>
        splittingCone side x ((Fintype.card ι : ℝ)⁻¹) (roots i)).card ≤ 23 * Fintype.card ι) ∧
      ∀ z, (p.map Complex.ofRealHom).eval z = 0 → clearance < ‖(x : ℂ) - z‖ := by
  let q := p.map Complex.ofRealHom
  let n := Fintype.card ι
  have hdeg : q.natDegree = n := by
    change (p.map Complex.ofRealHom).natDegree = n
    rw [hfac, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (roots i)]
    simp [n]
  have hsep' (c : ℝ) (h : c ≤ 160) (z w : ℂ) (hz : q.eval z = 0)
      (hw : q.eval w = 0) (hne : z ≠ w) : c * clearance < ‖z - w‖ :=
    (mul_le_mul_of_nonneg_right h hclearance.le).trans_lt (hsep z w hz hw hne)
  by_cases hmany : 21 ≤ n
  · obtain ⟨j, hjm, r, hr, x, hx, hcap, hlattice, hbalance, hclear⟩ :=
      exists_dyadicShiftSplittingCandidate roots hinj reflect hconj hmany hp hfac
        hclearance hradius hbound hslack (hsep' 32 (by norm_num)) hj hfirst hlast
    have hx' : x ∈ roundedSplittingCandidates p r
        ((q.natDegree : ℝ) * (2 : ℝ) ^ j) cap clearance := by rwa [hdeg]
    refine ⟨x, neffSplittingCandidates_mem_shift hjm hr hx', hcap, hlattice, ?_, hclear⟩
    intro side
    have h := hbalance side
    change _ ≤ n - (n / 24 + 1) at h
    have hq : n / 24 + 1 ≤ n := by omega
    change _ ≤ 23 * n
    omega
  · have hroot (i : ι) : q.eval (roots i) = 0 := by
      change (p.map Complex.ofRealHom).eval (roots i) = 0
      rw [hfac, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hsmallSep (i j : ι) (hij : i ≠ j) : 8 * (n : ℝ) * clearance < ‖roots i - roots j‖ := by
      apply hsep' _ _ _ _ (hroot i) (hroot j) (fun he => hij (hinj he))
      have hn : (n : ℝ) ≤ 20 := by exact_mod_cast (show n ≤ 20 by omega)
      linarith
    obtain ⟨x, hx, hcap, hbalance, hlattice, hclear⟩ :=
      exists_roundedMeanCandidate roots hn hp hclearance hbound hslack hsmallSep (hsep' 3
        (by norm_num))
    have hmean : meanRealRootCoordinate roots = -q.nextCoeff.re / q.natDegree := by
      rw [hdeg]
      change _ = -(p.map Complex.ofRealHom).nextCoeff.re / n
      rw [hfac]
      exact meanRealRootCoordinate_eq_penultimate roots
    have hx' : x ∈ neffSplittingCandidates p first last cap clearance := by
      rw [hmean] at hx
      exact List.mem_append.mpr (Or.inl hx)
    refine ⟨x, hx', hcap, hlattice, ?_, hclear⟩
    intro side
    have h := hbalance side
    change _ < n at h
    change _ ≤ 23 * n
    omega

/-- One band lies entirely away from the roots, and its midpoint slope is
positive and no greater than the balance-test slope. -/
theorem exists_neffSplittingBand {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (hn : 0 < Fintype.card ι) {x : ℝ} (hx : ∀ i, (x : ℂ) ≠ roots i) :
    let n := (Fintype.card ι : ℝ)
    let D := n * (2 * n + 1)
    ∃ j < 2 * Fintype.card ι + 1,
      0 < ((2 * (j : ℝ) + 1) / (2 * D)) ∧ (2 * (j : ℝ) + 1) / (2 * D) ≤ n⁻¹ ∧
      ∀ i, |(roots i).im| < (j : ℝ) / D * |(roots i).re - x| ∨
        ((j : ℝ) + 1) / D * |(roots i).re - x| < |(roots i).im| := by
  let n := (Fintype.card ι : ℝ)
  let D := n * (2 * n + 1)
  have hn' : 0 < n := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast hn
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨j, hj, hband⟩ := exists_vacantSlopeBand roots hD hx
  refine ⟨j, hj, by positivity, ?_, hband⟩
  have hj'' : (j : ℝ) ≤ 2 * n := by
    change (j : ℝ) ≤ 2 * (Fintype.card ι : ℝ)
    exact_mod_cast (show j ≤ 2 * Fintype.card ι by omega)
  apply (div_le_iff₀ (by positivity : 0 < 2 * D)).mpr
  have he : n⁻¹ * (2 * D) = 2 * (2 * n + 1) := by
    dsimp [D]
    field_simp
  rw [he]
  linarith

end PolynomialSystems
