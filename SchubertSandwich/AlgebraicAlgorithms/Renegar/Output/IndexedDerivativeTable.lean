import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.IndexedSignVectorDNF
import SchubertSandwich.PolynomialSystems.Elimination.UnivariateSignCells
import SchubertSandwich.RealAlgebraicSets.Elimination.BlockSignInvariant

/-! # Ordered derivative tests and accepted points of the free-variable cells -/

namespace PolynomialSystems

open Polynomial

variable {m : ℕ}

/-- Test addresses place the derivative order in the low radix. -/
noncomputable def indexedDerivativeTest (p : Fin m → Polynomial ℤ) (D : ℕ)
    (i : Fin (m * (D + 1))) : Polynomial ℤ :=
  (derivative^[i.val % (D + 1)])
    (p ⟨i.val / (D + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr i.isLt⟩)

/-- A sample records the signs in the same order as the derivative test bank. -/
noncomputable def indexedSignProfile (p : Fin m → Polynomial ℤ) (x : ℝ) :
    Fin m → SignType := fun i => SignType.sign ((p i).eval₂ (Int.castRingHom ℝ) x)

private theorem map_iter_derivative {R : Type*} [CommRing R] (f : ℤ →+* R)
    (p : Polynomial ℤ) (j : ℕ) :
    ((derivative^[j]) p).map f = (derivative^[j]) (p.map f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← derivative_map, ih]

/-- The modular derivative schedule computes casts of the same integer coefficient words. -/
theorem indexedDerivativeTest_map_coeff {R : Type*} [CommRing R] (f : ℤ →+* R)
    (p : Fin m → Polynomial ℤ) (D : ℕ) (i : Fin (m * (D + 1))) (d : ℕ) :
    f ((indexedDerivativeTest p D i).coeff d) =
      ((derivative^[i.val % (D + 1)]) ((p ⟨i.val / (D + 1),
        (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr i.isLt⟩).map f)).coeff d := by
  rw [← coeff_map, indexedDerivativeTest, map_iter_derivative]

/-- Differentiation preserves the degree bound of the projected family. -/
theorem indexedDerivativeTest_degree (p : Fin m → Polynomial ℤ) (D : ℕ)
    (hp : ∀ i, (p i).natDegree ≤ D) (i : Fin (m * (D + 1))) :
    (indexedDerivativeTest p D i).natDegree ≤ D := by
  unfold indexedDerivativeTest
  exact (natDegree_iterate_derivative _ _).trans ((Nat.sub_le _ _).trans (hp _))

private theorem indexedDerivativeTest_at (p : Fin m → Polynomial ℤ) (D : ℕ)
    (i : Fin m) (j : Fin (D + 1)) :
    indexedDerivativeTest p D
      ⟨i.val * (D + 1) + j.val, by
        have h := Nat.mul_le_mul_right (D + 1) (Nat.succ_le_of_lt i.isLt)
        rw [Nat.succ_mul] at h
        exact (Nat.add_lt_add_left j.isLt _).trans_le h⟩ =
      (derivative^[j.val]) (p i) := by
  unfold indexedDerivativeTest
  have hm : (i.val * (D + 1) + j.val) % (D + 1) = j.val := by
    rw [Nat.mul_comm i.val (D + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have hd : (i.val * (D + 1) + j.val) / (D + 1) = i.val := by
    rw [Nat.mul_comm i.val (D + 1), Nat.mul_add_div (Nat.succ_pos D),
      Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  simp only [hm]
  congr 2
  exact Fin.ext hd

/-- Two points with the same ordered derivative signs lie in the same original sign component. -/
theorem indexedDerivativeProfile_const (p : Fin m → Polynomial ℤ) {D : ℕ}
    (hp : ∀ i, (p i).natDegree ≤ D) (truth : ℝ → Prop)
    (hTruth : ConstantOnSignComponents (fun i x => (p i).eval₂ (Int.castRingHom ℝ) x) truth)
    {x y : ℝ}
    (heq : indexedSignProfile (indexedDerivativeTest p D) y =
      indexedSignProfile (indexedDerivativeTest p D) x) :
    truth x ↔ truth y := by
  let q := fun i => (p i).map (Int.castRingHom ℝ)
  have hq : ∀ i, (q i).natDegree ≤ D := fun i => natDegree_map_le.trans (hp i)
  have hv : derivativeSignVector q D y = derivativeSignVector q D x := by
    funext ij
    obtain ⟨i, j⟩ := ij
    let a : Fin (m * (D + 1)) := ⟨i.val * (D + 1) + j.val, by
      have h := Nat.mul_le_mul_right (D + 1) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at h
      exact (Nat.add_lt_add_left j.isLt _).trans_le h⟩
    have h := congrFun heq a
    change SignType.sign ((indexedDerivativeTest p D a).eval₂ (Int.castRingHom ℝ) y) =
      SignType.sign ((indexedDerivativeTest p D a).eval₂ (Int.castRingHom ℝ) x) at h
    rw [indexedDerivativeTest_at p D i j, ← eval_map, ← eval_map, map_iter_derivative] at h
    exact h
  exact hTruth x y (by
    simpa only [q, eval_map] using derivativeSignRegion_subset_component q hq x hv)

/-- Stable ordering of accepted profiles does not affect the represented real set.
It is enough that the source points cover all derivative sign cells. -/
theorem indexedDerivativeOutput_holds (p : Fin m → Polynomial ℤ) {D : ℕ}
    (hp : ∀ i, (p i).natDegree ≤ D) (truth : ℝ → Prop)
    (hTruth : ConstantOnSignComponents (fun i x => (p i).eval₂ (Int.castRingHom ℝ) x) truth)
    (points : List ℝ)
    (hCover : ∀ x, ∃ y ∈ points,
      indexedSignProfile (indexedDerivativeTest p D) y =
        indexedSignProfile (indexedDerivativeTest p D) x)
    (rows : List (Fin (m * (D + 1)) → SignType))
    (hRows : ∀ r, r ∈ rows ↔
      ∃ y ∈ points, truth y ∧ indexedSignProfile (indexedDerivativeTest p D) y = r) :
    ∀ x, (indexedSignDNF (indexedDerivativeTest p D) rows).holds x ↔ truth x := by
  intro x
  rw [indexedSignDNF_holds_iff]
  change indexedSignProfile (indexedDerivativeTest p D) x ∈ rows ↔ _
  constructor
  · intro h
    obtain ⟨y, _, hy, he⟩ := (hRows _).mp h
    exact (indexedDerivativeProfile_const p hp truth hTruth he).mpr hy
  · intro hx
    obtain ⟨y, hy, he⟩ := hCover x
    exact (hRows _).mpr ⟨y, hy, (indexedDerivativeProfile_const p hp truth hTruth he).mp hx, he⟩

end PolynomialSystems
