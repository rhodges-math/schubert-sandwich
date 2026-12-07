import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Fields
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.PackedAppend

/-! # At active tensor rows the sparse key reads exactly the embedded exponent -/

namespace RelativizedClasses

open PolynomialSystems

/-- An active tensor query row supplies the full exponent obtained by concatenating the two child
queries and padding outside their interval. -/
theorem recoveryTensorQueryFrame_exponent {l r m : ℕ} (q k slots aux first : ℕ)
    (input : Fin (recoveryPairLayout q k slots aux).seed.literalCount → Bool)
    (pL : Fin l → Fin (2 ^ k) → SignType) (eL : Fin l → Fin (2 ^ k) → Fin 3)
    (pR : Fin r → Fin (2 ^ k) → SignType) (eR : Fin r → Fin (2 ^ k) → Fin 3)
    (hL : RecoveryChildPacked ((recoveryPairLayout q k slots aux).seed.contents input 0) 0
      slots pL eL)
    (hR : RecoveryChildPacked ((recoveryPairLayout q k slots aux).seed.contents input 0)
      (recoveryPairLayout q k slots aux).childWidth slots pR eR) (row : Fin (2 ^ q)) :
    let L := recoveryPairLayout q k slots aux
    let F := recoveryTensorQueryFrame L k
    recoveryTensorPresent L l r row.val = true →
    SturmExponentRowReads (fun bit => F.contents input F.depth (recoveryTensorExponent L first
      row.val bit))
      (recoveryExtendPower (m := m) first (recoveryTensorPowers L eL eR row.val)) := by
  intro L F hActive x flag
  have hRow : row.val < L.slots * L.slots := by
    by_contra h
    simp only [recoveryTensorPresent, dite_eq_right h, Bool.false_eq_true] at hActive
  let i : Fin (L.slots * L.slots) := ⟨row.val, hRow⟩
  let pair := signTensorPair i
  have hChildren : pair.1.val < l ∧ pair.2.val < r := by
    unfold recoveryTensorPresent at hActive
    rw [dite_eq_left hRow, decide_eq_true_eq] at hActive
    exact hActive
  let aL := eL ⟨pair.1.val, hChildren.1⟩
  let aR := eR ⟨pair.2.val, hChildren.2⟩
  let code := recoveryVectorCode (k := 2 ^ k) recoveryExponentCode
  have hPower : recoveryTensorPowers L eL eR row.val = ternaryQueryAppend aL aR := by
    unfold recoveryTensorPowers
    rw [dite_eq_left hRow]
    exact dite_eq_left hChildren
  have hFlag : flag.toNat < 2 := by cases flag <;> decide
  let tag : Fin 2 := ⟨flag.toNat, hFlag⟩
  let b := 2 * x.val + flag.toNat
  by_cases hTest : first ≤ x.val ∧ x.val - first < 2 ^ k + 2 ^ k
  · let localTest : Fin (2 ^ k + 2 ^ k) := ⟨x.val - first, hTest.2⟩
    let β : Fin L.parentQueryBits := ⟨1 + 2 * localTest.val + flag.toNat, by
      change _ < (2 ^ k * 2) + (2 ^ k * 2) + 1
      have := localTest.isLt
      omega⟩
    have hInside : 2 * first ≤ b ∧ b - 2 * first < L.queryBits + L.queryBits := by
      change 2 * first ≤ 2 * x.val + flag.toNat ∧
        2 * x.val + flag.toNat - 2 * first < (2 ^ k * 2) + (2 ^ k * 2)
      obtain ⟨_, _⟩ := hTest
      omega
    let wire : Fin L.queryTensor.resultCount := ⟨row.val * L.parentQueryBits + β.val,
      block_address_lt i β⟩
    have hAddress : row.val * L.parentQueryBits + 1 + (b - 2 * first) = wire.val := by
      dsimp only [wire, β, b, localTest]
      have := hTest.1
      omega
    change F.contents input F.depth (recoveryTensorExponent L first row.val b) = _
    rw [recoveryTensorExponent, ite_eq_left ⟨hRow, hInside⟩, hAddress,
      recoveryTensorQueryFrame_query L k input wire, recoveryExtendPower, dite_eq_left hTest,
        hPower]
    have hLeft (j : Fin (L.queryBits + 1)) :
        L.seed.contents input 0 (L.patternWidth + (pair.1.val * (L.queryBits + 1) + j.val)) =
          signMergeActivePayload code aL j := by
      have h := hL.query pair.1 j
      rw [dite_eq_left hChildren.1] at h
      change L.seed.contents input 0 (0 + L.patternWidth + pair.1.val * (L.queryBits + 1) + j.val) =
        signMergeActivePayload code aL j at h
      simpa only [Nat.zero_add, Nat.add_assoc] using h
    have hRight (j : Fin (L.queryBits + 1)) :
        L.seed.contents input 0 (L.patternWidth + L.childWidth + (pair.2.val * (L.queryBits
          + 1) + j.val)) =
          signMergeActivePayload code aR j := by
      have h := hR.query pair.2 j
      rw [dite_eq_left hChildren.2] at h
      change L.seed.contents input 0 (L.childWidth + L.patternWidth + pair.2.val * (L.queryBits
        + 1) + j.val) =
        signMergeActivePayload code aR j at h
      simpa only [Nat.add_comm L.childWidth L.patternWidth, Nat.add_assoc] using h
    have hCode := signMergePairQueryRows_active L input code code aL aR row hRow β hLeft hRight
    change signMergePairQueryRead L input wire.val = _
    rw [← show signMergePairQueryRows L input row β = signMergePairQueryRead L input wire.val from
      ite_eq_left wire.isLt, hCode]
    let total := (show Fin (2 ^ k * 2 + 2 ^ k * 2 + 1) from β).cast
      (congrArg (· + 1) (Nat.add_mul (2 ^ k) (2 ^ k) 2).symm)
    have hTensor : signMergeTensorEncoding code code (Sum.elim aL aR) β =
        signMergeActivePayload (recoveryVectorCode recoveryExponentCode) (ternaryQueryAppend
          aL aR) total :=
      recoveryTensorEncoding_vector recoveryExponentCode aL aR β
    refine hTensor.trans ?_
    have hb : total.val ≠ 0 := by change β.val ≠ 0; dsimp only [β]; omega
    rw [signMergeActivePayload, dite_eq_right hb]
    have hByte : total.val - 1 = localTest.val * 2 + tag.val := by
      change β.val - 1 = _
      dsimp only [β, tag]
      omega
    have hFin : (⟨total.val - 1, by have := total.isLt; omega⟩ : Fin ((2 ^ k + 2 ^ k) * 2)) =
        ⟨localTest.val * 2 + tag.val, block_address_lt localTest tag⟩ := Fin.ext hByte
    rw [hFin, recoveryVectorCode_at]
    cases flag <;> rfl
  · have hOutside : ¬ (row.val < L.slots * L.slots ∧
        2 * first ≤ b ∧ b - 2 * first < L.queryBits + L.queryBits) := by
      intro h
      apply hTest
      have hLeft := h.2.1
      have hRight := h.2.2
      change b - 2 * first < (2 ^ k * 2) + (2 ^ k * 2) at hRight
      dsimp only [b] at hLeft hRight
      omega
    change F.contents input F.depth (recoveryTensorExponent L first row.val b) = _
    rw [recoveryTensorExponent, ite_eq_right hOutside, recoveryTensorQueryFrame_sentinel L k input,
      recoveryExtendPower, dite_eq_right hTest]
    cases flag <;> decide

end RelativizedClasses
