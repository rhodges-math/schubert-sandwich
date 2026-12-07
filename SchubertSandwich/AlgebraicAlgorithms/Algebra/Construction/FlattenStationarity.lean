import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.FlattenResultant
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # The inner deformation and spatial variables in one polynomial -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [CommRing K] {n b : ℕ}

/-- Put the inner deformation first, the spatial variables next, and the base variables last. -/
def stationarityVariableOrder (n b : ℕ) : Fin n ⊕ Fin (b + 1) ≃ Fin (n + b + 1) where
  toFun := Sum.elim (fun i => (i.castAdd b).succ) (Fin.cases 0 (fun j => (j.natAdd n).succ))
  invFun := Fin.cases (.inr 0) (fun k => Sum.map id Fin.succ (finSumFinEquiv.symm k))
  left_inv := by
    rintro (i | i)
    · change Sum.map id Fin.succ (finSumFinEquiv.symm (finSumFinEquiv (.inl i))) = .inl i
      rw [Equiv.symm_apply_apply]
      rfl
    · refine Fin.cases rfl (fun j => ?_) i
      change Sum.map id Fin.succ (finSumFinEquiv.symm (finSumFinEquiv (.inr j))) = .inr j.succ
      rw [Equiv.symm_apply_apply]
      rfl
  right_inv := by
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    have he := finSumFinEquiv.apply_symm_apply j
    rcases hj : (finSumFinEquiv (m := n) (n := b)).symm j with a | c
    · simp only [hj, finSumFinEquiv_apply_left] at he
      change Sum.elim (fun i => (i.castAdd b).succ) (Fin.cases 0 (fun j => (j.natAdd n).succ))
        (Sum.map id Fin.succ (finSumFinEquiv.symm j)) = j.succ
      rw [hj]
      exact congrArg Fin.succ he
    · simp only [hj, finSumFinEquiv_apply_right] at he
      change Sum.elim (fun i => (i.castAdd b).succ) (Fin.cases 0 (fun j => (j.natAdd n).succ))
        (Sum.map id Fin.succ (finSumFinEquiv.symm j)) = j.succ
      rw [hj]
      exact congrArg Fin.succ he

/-- The stationary spatial coordinates follow the deformation coordinate in the flat variable
order. -/
theorem stationarityVariableOrder_inl (b : ℕ) (i : Fin n) :
    (stationarityVariableOrder n b (.inl i)).val = i.val + 1 := rfl

/-- The inner deformation variable occupies the first flat coordinate. -/
theorem stationarityVariableOrder_zero (n b : ℕ) :
    (stationarityVariableOrder n b (.inr 0)).val = 0 := rfl

/-- The retained base coordinates follow the deformation and all spatial coordinates. -/
theorem stationarityVariableOrder_succ (n : ℕ) (i : Fin b) :
    (stationarityVariableOrder n b (.inr i.succ)).val = n + i.val + 1 := rfl

/-- Flatten the stationarity polynomial into one coefficient ring, with deformation first, spatial
variables next and retained base variables last. -/
noncomputable def flattenStationarity (n b : ℕ) :
    MvPolynomial (Fin n) (Polynomial (MvPolynomial (Fin b) K)) →+*
      MvPolynomial (Fin (n + b + 1)) K :=
  (rename (stationarityVariableOrder n b)).toRingHom.comp
    ((sumRingEquiv K (Fin n) (Fin (b + 1))).symm.toRingHom.comp
      (map (finSuccEquiv K b).symm.toRingHom))

/-- The flattened exponent for a spatial monomial and its coefficient at the inner order. -/
noncomputable def stationarityFlatExponent (spatial : Fin n →₀ ℕ) (inner : ℕ) (base : Fin b →₀ ℕ) :
    Fin (n + b + 1) →₀ ℕ :=
  (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (spatial, base.cons inner)).mapDomain
    (stationarityVariableOrder n b)

/-- Read a nested stationarity coefficient at the address combining its spatial, deformation and
base exponents. -/
theorem flattenStationarity_coeff
    (p : MvPolynomial (Fin n) (Polynomial (MvPolynomial (Fin b) K)))
    (spatial : Fin n →₀ ℕ) (inner : ℕ) (base : Fin b →₀ ℕ) :
    (flattenStationarity n b p).coeff (stationarityFlatExponent spatial inner base) =
      ((p.coeff spatial).coeff inner).coeff base := by
  let E := sumRingEquiv K (Fin n) (Fin (b + 1))
  let f := (finSuccEquiv K b).symm
  let order := stationarityVariableOrder n b
  let e := Finsupp.sumFinsuppAddEquivProdFinsupp.symm (spatial, base.cons inner)
  change (rename order (E.symm (map f.toRingHom p))).coeff (e.mapDomain order) = _
  rw [coeff_rename_mapDomain order order.injective, ← coeff_sumRingEquiv,
    RingEquiv.apply_symm_apply,
    coeff_map, ← finSuccEquiv_coeff_coeff]
  change (((finSuccEquiv K b) ((finSuccEquiv K b).symm (p.coeff spatial))).coeff inner).coeff
    base = _
  rw [AlgEquiv.apply_symm_apply]

/-- Spatial differentiation is preserved by flattening the inner deformation. -/
theorem flattenStationarity_pderiv
    (p : MvPolynomial (Fin n) (Polynomial (MvPolynomial (Fin b) K))) (i : Fin n) :
    flattenStationarity n b (pderiv i p) =
      pderiv (stationarityVariableOrder n b (.inl i)) (flattenStationarity n b p) := by
  let E := sumRingEquiv K (Fin n) (Fin (b + 1))
  let D := stationarityVariableOrder n b
  let f := (finSuccEquiv K b).symm.toRingHom
  change rename D (E.symm (map f (pderiv i p))) =
    pderiv (D (.inl i)) (rename D (E.symm (map f p)))
  rw [pderiv_rename D.injective, ← pderiv_map]
  congr 1
  apply E.injective
  rw [RingEquiv.apply_symm_apply, ← pderiv_sumRingEquiv, RingEquiv.apply_symm_apply]

end PolynomialSystems
