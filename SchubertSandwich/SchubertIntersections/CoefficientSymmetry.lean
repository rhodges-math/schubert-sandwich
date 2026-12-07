import Mathlib.Topology.Algebra.MvPolynomial
import SchubertSandwich.SchubertIntersections.Coefficient
import SchubertSandwich.SchubertIntersections.GoodParameterDensity

/-! # Symmetry of the first two factors of the generic intersection coefficient -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation

private theorem isOpen_parameterOpen {n : ℕ} (p : MvPolynomial (MatrixPairIndex n) ℂ) :
    IsOpen (polynomialParameterOpen p) := by
  have h : Continuous (fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
      Matrix.GeneralLinearGroup (Fin n) ℂ =>
    MvPolynomial.eval (matrixPairEntries (gh.1.val, gh.2.val)) p) :=
    (MvPolynomial.continuous_eval p).comp
    (continuous_subtype_val.comp (generalLinearPairCoordinatesHomeomorph n).continuous)
  simp only [polynomialParameterOpen, MvPolynomial.aeval_eq_eval]
  exact isOpen_ne_fun h continuous_const

private def swapParameterFrames (n : ℕ) :
    (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) ≃ₜ
      (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) where
  toFun gh := (gh.1⁻¹, gh.1⁻¹ * gh.2)
  invFun gh := (gh.1⁻¹, gh.1⁻¹ * gh.2)
  left_inv gh := by simp
  right_inv gh := by simp
  continuous_toFun := continuous_fst.inv.prodMk (continuous_fst.inv.mul continuous_snd)
  continuous_invFun := continuous_fst.inv.prodMk (continuous_fst.inv.mul continuous_snd)

private theorem transport_mem_swapped {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (P : CoordinateFlag ℂ n) :
    flagTransport n (gh.1⁻¹, P) ∈ schubertIntersectionSet v u w (swapParameterFrames n gh) ↔
      P ∈ schubertIntersectionSet u v w gh := by
  change flagTransport n (gh.1⁻¹, P) ∈ schubertSet v ∧
      flagTransport n ((gh.1⁻¹)⁻¹, flagTransport n (gh.1⁻¹, P)) ∈ schubertSet u ∧
      flagTransport n ((gh.1⁻¹ * gh.2)⁻¹, flagTransport n (gh.1⁻¹, P)) ∈ schubertSet w ↔
    P ∈ schubertSet u ∧ flagTransport n (gh.1⁻¹, P) ∈ schubertSet v ∧
      flagTransport n (gh.2⁻¹, P) ∈ schubertSet w
  have hab : (gh.1⁻¹ * gh.2)⁻¹ * gh.1⁻¹ = gh.2⁻¹ := by simp
  rw [inv_inv, flagTransport_mul_inv, ← flagTransport_mul, hab]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

private def swappedIntersectionEquiv {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    schubertIntersectionSet u v w gh ≃
      schubertIntersectionSet v u w (swapParameterFrames n gh) where
  toFun P := ⟨flagTransport n (gh.1⁻¹, P.val),
    (transport_mem_swapped u v w gh P.val).mpr P.prop⟩
  invFun P := ⟨flagTransport n (gh.1, P.val), by
    apply (transport_mem_swapped u v w gh _).mp
    rw [flagTransport_inv_mul]
    exact P.prop⟩
  left_inv P := Subtype.ext (flagTransport_mul_inv gh.1 P.val)
  right_inv P := Subtype.ext (flagTransport_inv_mul gh.1 P.val)

/-- Swapping the first two factors preserves the generic intersection coefficient. -/
theorem schubertCoefficient_comm {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    schubertCoefficient u v w = schubertCoefficient v u w := by
  by_cases h : length w = length u + length v
  · have h' : length w = length v + length u := by rwa [Nat.add_comm]
    obtain ⟨p, hp, hcount⟩ := schubertCoefficient_genericIntersection u v w h
    obtain ⟨q, hq, hcount'⟩ := schubertCoefficient_genericIntersection v u w h'
    have hdense := (dense_polynomialParameterOpen hq).preimage
      (swapParameterFrames n).isOpenMap
    obtain ⟨gh, hq', hp'⟩ := hdense.exists_mem_open (isOpen_parameterOpen p)
      (dense_polynomialParameterOpen hp).nonempty
    rw [← (hcount gh hp').2, ← (hcount' (swapParameterFrames n gh) hq').2]
    exact Nat.card_congr (swappedIntersectionEquiv _ _ _ gh)
  · have h' : length w ≠ length v + length u := by rwa [Nat.add_comm]
    rw [schubertCoefficient_of_not_balanced u v w h,
      schubertCoefficient_of_not_balanced v u w h']

end SchubertIntersections
