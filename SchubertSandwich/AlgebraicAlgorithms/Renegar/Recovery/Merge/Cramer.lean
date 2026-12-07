import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Query
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Extend

/-! # Physically selected Cramer words for each prepared tensor row -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- The tensor Cramer prefix reads the integer tensor matrix and the exact moments chosen by its
active query rows. -/
theorem recoveryTensorCramer_prefix {R : Type*} [CommRing R] {l r k t c m D : ℕ}
    (L : SignMergePairLayout) (hp : L.patternBits = 2 ^ k * 2) (he : L.queryBits = 2 ^ k * 2)
    (hl : l ≤ L.slots) (hr : r ≤ L.slots) (hPos : 0 < L.slots)
    (hFit : L.slots * L.slots ≤ 2 ^ L.q)
    (input : Fin L.seed.literalCount → Bool) (first wordStart : ℕ)
    (hWordWidth : wordStart + 2 ^ t * 2 ^ L.q ≤ L.auxBits)
    (pL : Fin l → Fin (2 ^ k) → SignType) (eL : Fin l → Fin (2 ^ k) → Fin 3)
    (pR : Fin r → Fin (2 ^ k) → SignType) (eR : Fin r → Fin (2 ^ k) → Fin 3)
    (hLeft : RecoveryChildPacked (L.seed.contents input 0) 0 L.slots pL eL)
    (hRight : RecoveryChildPacked (L.seed.contents input 0) L.childWidth L.slots pR eR)
    (hCapacity : 2 * m ≤ 2 ^ c)
    (f : R →+* ℝ) (p : Polynomial R) (tests : Fin m → Polynomial R)
    (hSize : sparseSturmQueryCount m D ≤ 2 ^ t)
    (hWords : ∀ (j : Fin (2 ^ t)) (b : Fin (2 ^ L.q)),
      L.seed.contents input 0 (2 * L.childWidth + wordStart + (j.val * 2 ^ L.q + b.val)) =
        modularBit (sturmSparseMomentWords (D := D) f p tests L.q t j) b)
    (active : Fin (2 ^ L.q) → Bool) (exp : Fin (2 ^ L.q) → Fin m → Fin 3)
    (hSupport : ∀ row, (ternaryQuerySupport (exp row)).card ≤ sparseSturmSupport D)
    (hActive : ∀ row, (recoveryTensorQueryFrame L k).contents input (recoveryTensorQueryFrame
      L k).depth
      (recoveryTensorActive L row.val) = active row)
    (hExponent : ∀ row, active row = true →
      SturmExponentRowReads (fun b => (recoveryTensorQueryFrame L k).contents input
        (recoveryTensorQueryFrame L k).depth (recoveryTensorExponent L first row.val b)) (exp row))
    (i : Fin L.momentWidth) :
    let T := recoveryTensorCramer L k t c m D first wordStart
    let A := signTensorQueryMatrix hl hr (integerTernaryQueryMatrix eL pL)
      (integerTernaryQueryMatrix eR pR)
    let b : Fin (2 ^ L.q) → ZMod (2 ^ (2 ^ L.q)) := fun row => if active row then
      (signMoment (p.map f).roots.toFinset (fun x j => SignType.sign (((tests j).map f).eval x))
        (exp row) : ℤ)
      else 0
    T.contents input T.depth i.val = signCramerInputs (integerMatrixWord hFit A) b i := by
  intro T A b
  let F := recoveryTensorQueryFrame L k
  let W := L.queryTensor.width
  let M := matrixBitWidth L.q
  have hMatrix (j : Fin M) : F.contents input F.depth (W + j.val) = matrixWordBits
    (integerMatrixWord hFit A) j :=
    (recoveryTensorQueryFrame_matrix L k input j).trans
      (recoveryTensorMatrixFrame_exact L hp he hl hr hPos hFit input pL eL pR eR hLeft hRight j)
  have hWords' (j : Fin (2 ^ t)) (bit : Fin (2 ^ L.q)) :
      F.contents input F.depth (W + (M + (2 * L.childWidth + wordStart)) + (j.val * 2 ^ L.q
        + bit.val)) =
        modularBit (sturmSparseMomentWords (D := D) f p tests L.q t j) bit := by
    have hAddr := block_address_lt j bit
    let read : Fin L.seed.width := ⟨2 * L.childWidth + wordStart + (j.val * 2 ^ L.q + bit.val), by
      change _ < 2 * L.childWidth + L.auxBits
      omega⟩
    have hIndex :
        W + (M + (2 * L.childWidth + wordStart)) + (j.val * 2 ^ L.q + bit.val) = W +
          (M + read.val) := by
      change W + (M + (2 * L.childWidth + wordStart)) + (j.val * 2 ^ L.q + bit.val) =
        W + (M + (2 * L.childWidth + wordStart + (j.val * 2 ^ L.q + bit.val)))
      omega
    rw [hIndex]
    exact (recoveryTensorQueryFrame_retained L k input read).trans (hWords j bit)
  exact recoveryPreparedCramer_prefix F input hCapacity f p tests hSize W
    (W + (M + (2 * L.childWidth + wordStart))) (recoveryTensorActive L) (recoveryTensorExponent
      L first)
    (integerMatrixWord hFit A) active exp hSupport hActive hExponent hWords' hMatrix i

end RelativizedClasses
