import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentProjectionCoefficients
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.DenseExponentFrame
import SchubertSandwich.PolynomialSystems.Elimination.FiniteLiftedSigns

/-! # Dense enumeration of the monomials in a projected resultant -/

namespace PolynomialSystems

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- Radix addresses enumerate the full bounded exponent box. -/
noncomputable def denseExponentAddresses {n base : ℕ} (hb : 1 < base) :
    BoundedExponent (fun _ : Fin n => base) ≃ Fin (base ^ n) where
  toFun e := ⟨radixExponent base e.val, radixExponent_lt hb e.val e.property⟩
  invFun i := ⟨exponentAtAddress base i.val, exponentAtAddress_lt (by omega) i.val⟩
  left_inv e := Subtype.ext (exponentAtAddress_radixExponent (by omega) e.val e.property)
  right_inv j := Fin.ext (radixExponent_exponentAtAddress hb j)

private noncomputable def boundedExponentRename {α β : Type*} (f : α ≃ β) (d : ℕ) :
    BoundedExponent (fun _ : α => d) ≃ BoundedExponent (fun _ : β => d) where
  toFun x := ⟨Finsupp.equivMapDomain f x.val, fun j => x.property (f.symm j)⟩
  invFun x := ⟨Finsupp.equivMapDomain f.symm x.val, fun j => x.property (f j)⟩
  left_inv x := Subtype.ext (Finsupp.ext fun j => by
    simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.symm_apply_apply])
  right_inv x := Subtype.ext (Finsupp.ext fun j => by
    simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply])

/-- The distinguished coordinate precedes the other linear-form exponents. -/
noncomputable def linearExponentAddresses {n base : ℕ} (hb : 1 < base) :
    BoundedExponent (fun _ : Option (Fin n) => base) ≃ Fin (base ^ (n + 1)) :=
  (boundedExponentRename (liftCoordinateEquiv n) base).trans (denseExponentAddresses hb)

private theorem monomial_coordinate_lt {n base : ℕ} (p : MvPolynomial (Option (Fin n)) R)
    (hp : p.totalDegree < base) {e : Option (Fin n) →₀ ℕ} (he : e ∈ p.support) :
    ∀ j, e j < base := by
  intro j
  have hd := le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_lt
    (hd.trans_lt hp)

private theorem coeff_projection_dense_sum {n base : ℕ}
    (u : Fin n → R) (p : MvPolynomial (Option (Fin n)) R) (hp : p.totalDegree < base) (j : ℕ) :
    (projectToUnivariate u p).coeff j =
      ∑ e : BoundedExponent (fun _ : Option (Fin n) => base),
        if e.val none = j then p.coeff e.val * ∏ i, (u i) ^ e.val (some i) else 0 := by
  classical
  rw [coeff_projectToUnivariate]
  let T := BoundedExponent (fun _ : Option (Fin n) => base)
  let S := Finset.univ.image (Subtype.val : T → Option (Fin n) →₀ ℕ)
  let v (e : Option (Fin n) →₀ ℕ) :=
    if e none = j then p.coeff e * ∏ i, (u i) ^ e (some i) else 0
  have hsub : p.support ⊆ S := fun e he =>
    Finset.mem_image.mpr ⟨⟨e, monomial_coordinate_lt p hp he⟩, Finset.mem_univ _, rfl⟩
  change ∑ e ∈ p.support, v e = ∑ e : T, v e.val
  rw [Finset.sum_subset hsub (fun e _ he => by
    have h : p.coeff e = 0 := notMem_support_iff.mp he
    simp only [v, h, zero_mul, ite_self])]
  exact Finset.sum_image (fun _ _ _ _ he => Subtype.ext he)

/-- A fixed radix bank computes every projected coefficient by one parallel sum. -/
theorem coeff_projection_address_sum {n base : ℕ} (hb : 1 < base) (u : Fin n → R)
    (p : MvPolynomial (Option (Fin n)) R) (hp : p.totalDegree < base) (j : ℕ) :
    (projectToUnivariate u p).coeff j =
      ∑ i : Fin (base ^ (n + 1)),
        let e := ((linearExponentAddresses hb).symm i).val
        if e none = j then p.coeff e * ∏ k, u k ^ e (some k) else 0 := by
  rw [coeff_projection_dense_sum u p hp]
  exact Fintype.sum_equiv (linearExponentAddresses hb) _ _
    (fun i => by rw [Equiv.symm_apply_apply])

end PolynomialSystems
