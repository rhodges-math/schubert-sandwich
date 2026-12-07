import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Exponent
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Moments
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.PackedRead

/-! # One balanced merge derives its complete next table from the carried chart words -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- At fitted capacities, the physical merge of two exact packed lexicographic children returns the
packed mathematical merge. -/
theorem recoveryTensorPair_exact {R : Type*} [CommRing R] {m D q t c k slots aux bound : ℕ}
    (f : R →+* ℝ) (p : Polynomial R) (tests : Fin m → Polynomial R)
    (first wordStart : ℕ) (hWordWidth : wordStart + 2 ^ t * 2 ^ q ≤ aux)
    (hN : sparseSturmQueryCount m D ≤ 2 ^ t) (hC : 2 * m ≤ 2 ^ c) (hSlots : D ≤ slots)
    (hPos : 0 < slots) (hSquare : slots * slots + 1 ≤ 2 ^ q)
    (hBits : (slots * slots + bound) * (slots * slots) + 1 < 2 ^ q)
    (hGram : (slots * slots + (slots * slots + 2 * 0) + 1) * (slots * slots) + 1 < 2 ^ q)
    (hBound : D ≤ 2 ^ bound) :
    let L := recoveryPairLayout q k slots aux
    let sample := (p.map f).roots.toFinset
    let signs := fun x j => SignType.sign (((tests j).map f).eval x)
    ∀ (hSample : sample.card ≤ D)
      (left : CompressedSignTable (fun x : sample => recoveryLocalSign (k := 2 ^ k) first
        (signs x)))
      (right : CompressedSignTable (fun x : sample => recoveryLocalSign (k := 2 ^ k) (first + 2 ^ k)
        (signs x))),
    RecoveryLexTable left → RecoveryLexTable right →
    ∀ (input : Fin L.seed.literalCount → Bool),
    RecoveryChildPacked (L.seed.contents input 0) 0 slots left.pattern left.query →
    RecoveryChildPacked (L.seed.contents input 0) L.childWidth slots right.pattern right.query →
    (∀ (j : Fin (2 ^ t)) (b : Fin (2 ^ q)),
      L.seed.contents input 0 (2 * L.childWidth + wordStart + (j.val * 2 ^ q + b.val)) =
        modularBit (sturmSparseMomentWords (D := D) f p tests q t j) b) →
    let hl := left.size_le.trans ((Fintype.card_coe sample).le.trans (hSample.trans hSlots))
    let hr := right.size_le.trans ((Fintype.card_coe sample).le.trans (hSample.trans hSlots))
    let T := recoveryMergedTable left right hl hr
    let worker := recoveryTensorPair L k t c m D first wordStart
    RecoveryChildPacked (worker.contents input worker.depth) 0 slots T.pattern T.query ∧
      RecoveryLexTable T := by
  intro L sample signs hSample left right hLexL hLexR input hLeft hRight hWords hl hr T worker
  let M := recoveryTensorCramer L k t c m D first wordStart
  let A := signTensorQueryMatrix hl hr (integerTernaryQueryMatrix left.query left.pattern)
    (integerTernaryQueryMatrix right.query right.pattern)
  let label := fun x : sample => signTensorLabel hl hr (left.label x) (right.label x)
  let b : Fin (slots * slots) → ℤ := fun row => ∑ x, A row (label x)
  let active := fun row : Fin (2 ^ q) => recoveryTensorPresent L left.size right.size row.val
  let query := fun row : Fin (2 ^ q) =>
    recoveryExtendPower (m := m) first (recoveryTensorPowers L left.query right.query row.val)
  have hSupport (row : Fin (2 ^ q)) : (ternaryQuerySupport (query row)).card ≤ sparseSturmSupport
    D := by
    change (ternaryQuerySupport (recoveryExtendPower first
      (recoveryTensorPowers L left.query right.query row.val))).card ≤ _
    unfold recoveryTensorPowers
    by_cases hs : row.val < L.slots * L.slots
    · rw [dite_eq_left hs]
      let pair := signTensorPair (⟨row.val, hs⟩ : Fin (L.slots * L.slots))
      by_cases hr' : pair.1.val < left.size ∧ pair.2.val < right.size
      · rw [dite_eq_left hr']
        exact recoveryLexTensor_supported left right hLexL hLexR
          (left.size_le.trans ((Fintype.card_coe sample).le.trans hSample))
          (right.size_le.trans ((Fintype.card_coe sample).le.trans hSample)) first
          ⟨pair.1.val, hr'.1⟩ ⟨pair.2.val, hr'.2⟩
      · rw [dite_eq_right hr']
        have hz : (ternaryQuerySupport (fun _ : Fin (2 ^ k + 2 ^ k) => (0 : Fin 3))).card = 0 := by
          simp [ternaryQuerySupport]
        exact (recoveryExtendPower_support_le first _).trans (hz ▸ Nat.zero_le _)
    · rw [dite_eq_right hs]
      have hz : (ternaryQuerySupport (fun _ : Fin (2 ^ k + 2 ^ k) => (0 : Fin 3))).card = 0 := by
        simp [ternaryQuerySupport]
      exact (recoveryExtendPower_support_le first _).trans (hz ▸ Nat.zero_le _)
  let v : Fin (2 ^ q) → ZMod (2 ^ (2 ^ q)) := fun row =>
    if active row then (signMoment sample signs (query row) : ℤ) else 0
  let hfit := (Nat.le_succ (slots * slots)).trans hSquare
  have hV : v = paddedSignMoments b := by
    funext row
    unfold paddedSignMoments
    by_cases hrow : row.val < slots * slots
    · let i : Fin (slots * slots) := ⟨row.val, hrow⟩
      rw [dite_eq_left hrow]
      have he := recoveryTensor_matrix_sum sample signs L k first left right hl hr i
      change b i = if active row then signMoment sample signs (query row) else 0 at he
      change (if active row then ((signMoment sample signs (query row) : ℤ) : ZMod (2 ^
        (2 ^ q))) else 0) =
        (b i : ZMod (2 ^ (2 ^ q)))
      rw [he]
      by_cases ha : active row = true <;> simp [ha]
    · rw [dite_eq_right hrow]
      change (if active row then _ else 0) = _
      simp [active, recoveryTensorPresent, hrow, L, recoveryPairLayout]
  have hM : L.momentWidth ≤ M.width := M.resultCount_le
  have hRead (i : Fin L.momentWidth) :
      signMergePairMomentRead L M AddressedGate.copy input i.val =
        signCramerInputs (integerMatrixWord hfit A) (paddedSignMoments b) i := by
    have hArgs : signMergePairMomentBits L M AddressedGate.copy input = input := by
      funext j
      change L.seed.contents input 0 j.val = input j
      exact bitSource_contents input j
    rw [signMergePairMomentRead, hArgs, ← hV]
    apply recoveryTensorCramer_prefix L rfl rfl hl hr hPos hfit input first wordStart hWordWidth
      left.pattern left.query right.pattern right.query hLeft hRight hC f p tests hN hWords
        active query hSupport
    · intro row
      exact recoveryTensorQueryFrame_active q k slots aux input left.pattern left.query
        right.pattern right.query hLeft hRight row.val
    · intro row
      exact recoveryTensorQueryFrame_exponent (m := m) q k slots aux first input
        left.pattern left.query right.pattern right.query hLeft hRight row
  refine ⟨?_, recoveryMergedTable_lex left right hLexL hLexR hl hr⟩
  exact recoveryTensorPairPacked_read left right hl hr M AddressedGate.copy input hLeft hRight hM
    ((Nat.le_mul_of_pos_right slots hPos).trans hfit)
    ((Fintype.card_coe sample).le.trans (hSample.trans hBound)) hSquare hBits hGram b (fun _ =>
      rfl) hRead

end RelativizedClasses
