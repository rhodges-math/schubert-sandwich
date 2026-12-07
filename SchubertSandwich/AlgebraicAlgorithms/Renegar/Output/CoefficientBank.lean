import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.QEDNFBanks
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.MagnitudeDirectory

/-! # Load the derivative coefficients in the output bank's signed magnitude format -/

namespace RelativizedClasses

open PolynomialSystems Complexity

/-- The parallel sign conversion has one block per polynomial and degree. -/
abbrev qeCoefficientCore (q : ℕ) (s : QEDNFShape) : LayerSchedule :=
  (signedMagnitudeSchedule q).replicate (s.atomCount * s.coefficientCount)

/-- Gather the retained rows and the converted coefficient prefixes in their final order. -/
def qeCoefficientPackGate (q : ℕ) (s : QEDNFShape) (wire : ℕ) : AddressedGate :=
  if wire < s.rowLength then .copy ((qeCoefficientCore q s).width + wire)
  else
    let localWire := wire - s.rowLength
    .copy (localWire / s.coefficientStride * (signedMagnitudeSchedule q).width +
      localWire % s.coefficientStride)

/-- Convert the shared coefficient words while preserving the accepted rows. -/
abbrev qeCoefficientBankSchedule (source : LayerSchedule) (q : ℕ) (s : QEDNFShape)
    (coefficients rows : ℕ → AddressedGate) : LayerSchedule :=
  ((source.routeInto ((qeCoefficientCore q s).carryAlong s.rowLength)
    ((qeCoefficientCore q s).carryRoute coefficients rows)).routeInto (bitSource s.bankLength)
      (qeCoefficientPackGate q s))

/-- The conversion adds one scalar computation and two routing layers,
regardless of the number of coefficients. -/
theorem qeCoefficientBankSchedule_size (source : LayerSchedule) (q : ℕ) (s : QEDNFShape)
    (coefficients rows : ℕ → AddressedGate) :
    let schedule := qeCoefficientBankSchedule source q s coefficients rows
    schedule.literalCount = source.literalCount ∧ schedule.resultCount = s.bankLength ∧
    schedule.depth = (source.depth + (1 + (signedMagnitudeSchedule q).depth)) + 1 ∧
    schedule.width = max (max source.width ((qeCoefficientCore q s).width + s.rowLength))
      s.bankLength := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Scalar inputs given to the sign conversion by polynomial and degree. -/
def qeCoefficientWordBits (q : ℕ) (s : QEDNFShape) (p : Fin s.atomCount → Polynomial ℤ)
    (block : Fin (s.atomCount * s.coefficientCount)) :
    Fin (signedMagnitudeSchedule q).literalCount → Bool :=
  let atom : Fin s.atomCount :=
    ⟨block.val / s.coefficientCount, (Nat.div_lt_iff_lt_mul
      (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt block.isLt))).mpr block.isLt⟩
  modularBit (((p atom).coeff (block.val % s.coefficientCount) : ℤ) : ZMod (2 ^ (2 ^ q)))

private theorem outputSignBit {q : ℕ} (z : ℤ) (hz : signedWordFits (2 ^ q) z)
    (i : Fin (2 ^ q + 1)) :
    (signedMagnitudeSchedule q).circuit.eval (modularBit (z : ZMod (2 ^ (2 ^ q)))) i =
      signedCoefficientBit z i.val := by
  rw [signedMagnitudeSchedule_eval z hz i]
  rcases i with ⟨(_ | j), hj⟩ <;> rfl

/-- The bank has exact row and coefficient contents at the original addresses. -/
theorem qeCoefficientBankSchedule_reads {source : LayerSchedule} {q : ℕ} {s : QEDNFShape}
    {coefficients rows : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (p : Fin s.atomCount → Polynomial ℤ) (rowBits : Fin s.rowLength → Bool)
    (hc : ∀ i : Fin (qeCoefficientCore q s).literalCount,
      (coefficients i.val).eval (source.contents input source.depth) =
        (signedMagnitudeSchedule q).packBlocks (qeCoefficientWordBits q s p) i)
    (hr : ∀ i : Fin s.rowLength, (rows i.val).eval (source.contents input source.depth) = rowBits i)
    (hfit : ∀ (a : Fin s.atomCount) (d : Fin s.coefficientCount),
      signedWordFits (2 ^ q) ((p a).coeff d.val))
    (hwidth : s.coefficientWidth ≤ 2 ^ q) :
    let bank := qeCoefficientBankSchedule source q s coefficients rows
    let read := bank.contents input bank.depth
    (∀ i : Fin s.rowLength, read i.val = rowBits i) ∧
    ∀ (a : Fin s.atomCount) (d : Fin s.coefficientCount) (i : Fin s.coefficientStride),
      read (s.coefficientWire a.val d.val i.val) = signedCoefficientBit ((p a).coeff d.val)
        i.val := by
  let S := signedMagnitudeSchedule q
  let T := qeCoefficientCore q s
  let F := source.routeInto (T.carryAlong s.rowLength) (T.carryRoute coefficients rows)
  let bank := F.routeInto (bitSource s.bankLength) (qeCoefficientPackGate q s)
  let bits := S.packBlocks (qeCoefficientWordBits q s p)
  have hframe : F.contents input F.depth =
      (T.carryAlong s.rowLength).contents (T.carryInputs bits rowBits) T.depth := by
    rw [LayerSchedule.routeCarryAlong_contents, funext hc, funext hr]
  dsimp only
  change (∀ i : Fin s.rowLength, bank.contents input bank.depth i.val = rowBits i) ∧ _
  constructor
  · intro i
    have hi : i.val < s.bankLength := i.isLt.trans_le (Nat.le_add_right _ _)
    have h := congrFun (F.routeInto_contents (bitSource s.bankLength) (qeCoefficientPackGate q s)
      input) i.val
    rw [h, bitSource_contents _ (⟨i.val, hi⟩ : Fin s.bankLength)]
    rw [qeCoefficientPackGate, ite_eq_left i.isLt, AddressedGate.eval, hframe]
    exact T.carryAlong_retained bits rowBits le_rfl i
  · intro a d i
    let block : Fin (s.atomCount * s.coefficientCount) :=
      ⟨a.val * s.coefficientCount + d.val, block_address_lt a d⟩
    let j : Fin S.resultCount := i.castLE (Nat.succ_le_succ hwidth)
    let k := j.castLE S.resultCount_le
    let wire := s.coefficientWire a.val d.val i.val
    have hi : wire < s.bankLength :=
      Nat.add_lt_add_left (block_address_lt block i) _
    have hw : ¬ wire < s.rowLength := by
      change ¬ s.rowLength + _ < s.rowLength
      omega
    change bank.contents input bank.depth wire = _
    have h := congrFun (F.routeInto_contents (bitSource s.bankLength) (qeCoefficientPackGate q s)
      input) wire
    rw [h, bitSource_contents _ (⟨wire, hi⟩ : Fin s.bankLength)]
    rw [qeCoefficientPackGate, ite_eq_right hw, AddressedGate.eval, hframe]
    have hWire : wire - s.rowLength = block.val * s.coefficientStride + i.val := by
      simp only [wire, QEDNFShape.coefficientWire, block, Nat.add_sub_cancel_left]
    change (T.carryAlong s.rowLength).contents (T.carryInputs bits rowBits) T.depth
      ((wire - s.rowLength) / s.coefficientStride * S.width +
        (wire - s.rowLength) % s.coefficientStride) = _
    rw [hWire, block_address_div block i, block_address_mod block i]
    change (T.carryAlong s.rowLength).contents (T.carryInputs bits rowBits) T.depth
      (block.val * S.width + k.val) = _
    rw [T.carryAlong_core bits rowBits (block_address_lt block k), S.replicate_contents]
    refine (S.eval_eq_contents (qeCoefficientWordBits q s p block) j).symm.trans ?_
    rw [qeCoefficientWordBits]
    have hd := block_address_div a d
    have hm := block_address_mod a d
    change block.val / s.coefficientCount = a.val at hd
    change block.val % s.coefficientCount = d.val at hm
    have he : (⟨block.val / s.coefficientCount, by rw [hd]; exact a.isLt⟩ : Fin s.atomCount) = a :=
      Fin.ext hd
    rw [he, hm]
    exact outputSignBit _ (hfit a d) j

end RelativizedClasses
