import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedArithmetic

/-! # Place a clearing divisor in the constant coefficient and denominator -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev Prefix (q : ℕ) := 2 ^ q * 2 ^ q

/-- Reuse one prefix twice, filling the other coefficient slots with zero. -/
def sturmConstantRowGate (q count offset wire : ℕ) : AddressedGate :=
  let k := wire / Prefix q
  if k = 0 ∨ k = count then .copy (offset + wire % Prefix q) else .constant false

/-- Pack a selected source polynomial value as a constant symbolic row and retain the source
registers. -/
def sturmConstantRowStage (S : LayerSchedule) (q count offset : ℕ) : LayerSchedule :=
  let T := bitSource (sturmPackedRowWidth q count)
  S.routeInto (T.carryAlong S.width) (T.carryRoute (sturmConstantRowGate q count offset) .copy)

/-- The constant-row construction has a polynomial-time directory from its coefficient count and
source offset. -/
theorem sturmConstantRowStage_directory {source : List Bool → LayerSchedule} (hS : LayerDirectory
    source)
    {q count offset : List Bool → ℕ} (hq : UnaryFn q) (hc : DirectoryNat count) (ho : DirectoryNat
      offset) :
    LayerDirectory (fun x => sturmConstantRowStage (source x) (q x) (count x) (offset x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  apply hS.routeCarryAlong (LayerDirectory.source ((hc.add (.constant 1)).mul W)) hS.width
  · intro shape layer wire hp _ hi
    let w := W.comp hp
    let k := hi.div w
    exact .branch ((k.eq (.constant 0)).or (k.eq (hc.comp hp)))
      (.copy ((ho.comp hp).add (hi.mod w))) (.constant false)
  · intro shape layer wire _ _ hi
    exact .copy hi

/-- The original source registers appear unchanged after the constant output row. -/
theorem sturmConstantRowStage_retained {S : LayerSchedule} {q count offset : ℕ}
    (input : Fin S.literalCount → Bool) (i : ℕ) :
    let T := sturmConstantRowStage S q count offset
    T.contents input T.depth (sturmPackedRowWidth q count + i) = S.contents input S.depth i :=
  sturmCarryAll_retained S (bitSource _) (sturmConstantRowGate q count offset) input i

/-- A packed value at the source offset is returned as the numerator of the constant row, with unit
denominator. -/
theorem sturmConstantRowStage_reads {S : LayerSchedule} {q base count vars offset : ℕ}
    (input : Fin S.literalCount → Bool) (value : MvPolynomial (Fin vars) ℤ)
    (hRead : ∀ b : Fin (Prefix q), S.contents input S.depth (offset + b.val) =
      polynomialPrefixBits (radixWordPolynomial base value) b) :
    let T := sturmConstantRowStage S q count offset
    (SturmRowPrefixLayout.packed q count 0).Reads q base count (T.contents input T.depth)
      ⟨C value, value⟩ := by
  intro T
  let W := Prefix q
  let U := bitSource (sturmPackedRowWidth q count)
  let route := sturmConstantRowGate q count offset
  have hCore (i : Fin U.literalCount) :
      T.contents input T.depth i.val = (route i.val).eval (S.contents input S.depth) := by
    have h := congrFun (LayerSchedule.routeCarryAlong_contents S U S.width route .copy input) i.val
    change T.contents input T.depth i.val = _ at h
    rw [h, LayerSchedule.carryAlong_core _ _ _ i.isLt, bitSource_contents _ i]
  constructor
  · intro k b
    simp only [SturmRowPrefixLayout.packed, Nat.zero_add]
    let i : Fin U.literalCount := ⟨k.val * W + b.val, block_address_lt k.castSucc b⟩
    change T.contents input T.depth i.val = polynomialPrefixBits
      (radixWordPolynomial base ((C value).coeff k.val)) b
    rw [hCore i]
    change (if i.val / W = 0 ∨ i.val / W = count then AddressedGate.copy (offset + i.val % W)
      else .constant false).eval (S.contents input S.depth) = _
    rw [show i.val / W = k.val from block_address_div k.castSucc b,
      show i.val % W = b.val from block_address_mod k.castSucc b]
    by_cases hk : k.val = 0
    · rw [ite_eq_left (Or.inl hk), AddressedGate.eval, hk, coeff_C_zero]
      exact hRead b
    · rw [ite_eq_right (show ¬ (k.val = 0 ∨ k.val = count) from
        fun h => h.elim hk (ne_of_lt k.isLt)), AddressedGate.eval, coeff_C_of_ne_zero hk,
          radixWordPolynomial,
        map_zero, Polynomial.map_zero, polynomialPrefixBits_zero]
  · intro b
    simp only [SturmRowPrefixLayout.packed, Nat.zero_add]
    let k : Fin (count + 1) := Fin.last count
    let i : Fin U.literalCount := ⟨count * W + b.val, block_address_lt k b⟩
    change T.contents input T.depth i.val = _
    rw [hCore i]
    change (if i.val / W = 0 ∨ i.val / W = count then AddressedGate.copy (offset + i.val % W)
      else .constant false).eval (S.contents input S.depth) = _
    rw [show i.val / W = count from block_address_div k b, show i.val % W = b.val from
      block_address_mod k b,
      ite_eq_left (Or.inr rfl), AddressedGate.eval]
    exact hRead b

end RelativizedClasses
