import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignCramerWords
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordZero
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Directory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Flags for the nonzero Cramer numerators -/

namespace RelativizedClasses

open Matrix

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Gather one padded numerator word per disjunction. -/
def signCramerFlagRoute (q m wire : ℕ) : AddressedGate :=
  .copy (wire / 2 ^ q * (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q m).width
    + wire % 2 ^ q)

/-- Store one flag for each active column and zero for every padding column. -/
def signCramerFlagCollect (q m wire : ℕ) : AddressedGate :=
  if wire < m then .copy (wire * 2 ^ q) else .constant false

/-- Test every numerator in parallel and return the flags in contiguous slots. -/
abbrev signCramerFlags (q m : ℕ) : LayerSchedule :=
  ((signCramerWords q m).routeInto ((balancedDisjunction q).replicate (2 ^ q))
    (signCramerFlagRoute q m)).routeInto (bitSource (2 ^ q)) (signCramerFlagCollect q m)

/-- Flag a candidate when its Cramer numerator is nonzero in the active matrix dimension. Padded
candidates return false. -/
theorem signCramerFlags_eval {q m : ℕ} (h : m + 1 ≤ 2 ^ q)
    (A : MatrixWord q) (b : Fin (2 ^ q) → Word q) (slot : Fin (2 ^ q)) :
    let hm := (Nat.le_succ m).trans h
    (signCramerFlags q m).circuit.eval (signCramerInputs A b) slot =
    if hs : slot.val < m then
      decide ((PolynomialSystems.Berkowitz.restrictMatrixWord A hm).cramer (fun i =>
        b (i.castLE hm))
        ⟨slot.val, hs⟩ ≠ 0)
    else false := by
  intro hm
  let S := signCramerWords q m
  let B := balancedDisjunction q
  let bits := fun i : Fin (B.replicate (2 ^ q)).literalCount =>
    (signCramerFlagRoute q m i.val).eval (S.contents (signCramerInputs A b) S.depth)
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (signCramerFlagCollect q m slot.val).eval _ = _
  by_cases hs : slot.val < m
  · rw [signCramerFlagCollect, ite_eq_left hs, dite_eq_left hs, AddressedGate.eval,
      LayerSchedule.routeInto_contents]
    let V := PolynomialSystems.Berkowitz.restrictMatrixWord A hm
    let y := fun i : Fin m => b (i.castLE hm)
    let args (j : Fin (2 ^ q)) (k : Fin B.literalCount) :=
      bits ⟨j.val * 2 ^ q + k.val, block_address_lt j k⟩
    have hpack : bits = B.packBlocks args := by
      funext i
      obtain ⟨j, k, hi⟩ := exists_block_address i
      simp only [LayerSchedule.packBlocks, hi, block_address_div j k, block_address_mod j k,
        show k.val < B.literalCount from k.isLt, dite_true, args]
      exact congrArg bits (Fin.ext hi)
    let zero : Fin B.width := ⟨0, Nat.two_pow_pos q⟩
    change (B.replicate (2 ^ q)).contents bits B.depth (slot.val * B.width + zero.val) = _
    rw [hpack, B.replicate_contents args B.depth slot zero]
    have he : args slot = modularBit (V.cramer y ⟨slot.val, hs⟩) := by
      funext bit
      have hd : (slot.val * 2 ^ q + bit.val) / 2 ^ q = slot.val :=
        block_address_div slot (show Fin (2 ^ q) from bit)
      have hm : (slot.val * 2 ^ q + bit.val) % 2 ^ q = bit.val :=
        block_address_mod slot (show Fin (2 ^ q) from bit)
      simp only [args, bits, signCramerFlagRoute, hd, hm, AddressedGate.eval]
      exact signCramerWords_bit h A b ⟨slot.val, hs⟩ bit
    rw [he]
    change B.contents _ B.depth ((0 : Fin B.resultCount).val) = _
    rw [← B.eval_eq_contents _ (0 : Fin B.resultCount), balancedDisjunction_eval]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact exists_modularBit_iff _)
  · rw [signCramerFlagCollect, ite_eq_right hs, dite_eq_right hs, AddressedGate.eval]

open Complexity

/-- The routing uses bounded matrix and word offsets in a short directory. -/
theorem signCramerWordsDirectory {q m : List Bool → ℕ} (hq : UnaryFn q) (hm : DirectoryNat m) :
    LayerDirectory (fun x => signCramerWords (q x) (m x)) := by
  let n := DirectoryNat.twoPow hq
  let n₂ := n.mul n
  let n₃ := n₂.mul n
  let D := PolynomialSystems.Berkowitz.berkowitzDeterminantDirectory hq hm
  apply (LayerDirectory.source (n₃.add n₂)).routeInto (D.replicate n)
  intro shape layer wire hs _ hw
  let N := n.comp hs
  let M := m ∘ shape
  let width := D.width.comp hs
  let localBit := hw.mod width
  let cell := localBit.div N
  let slot := hw.div width
  have hM : DirectoryNat M := hm.comp hs
  let base := n₃.comp hs
  exact .branch (localBit.lt base)
    (.branch ((slot.lt hM).and ((cell.mod N).eq slot))
      (.copy (base.add (((cell.div N).mul N).add (localBit.mod N)))) (.copy localBit))
    (DirectoryGate.constant false)

/-- Compute the determinant-bank addresses, nonzero tests and flag collection in polynomial time. -/
theorem signCramerFlagsDirectory {q m : List Bool → ℕ} (hq : UnaryFn q) (hm : DirectoryNat m) :
    LayerDirectory (fun x => signCramerFlags (q x) (m x)) := by
  let n := DirectoryNat.twoPow hq
  let D := PolynomialSystems.Berkowitz.berkowitzDeterminantDirectory hq hm
  have stage : LayerDirectory (fun x => (signCramerWords (q x) (m x)).routeInto
      ((balancedDisjunction (q x)).replicate (2 ^ q x)) (signCramerFlagRoute (q x) (m x))) := by
    apply (signCramerWordsDirectory hq hm).routeInto ((balancedDisjunctionDirectory hq).replicate n)
    intro shape layer wire hs _ hw
    let N := n.comp hs
    exact .copy (((hw.div N).mul (D.width.comp hs)).add (hw.mod N))
  apply stage.routeInto (LayerDirectory.source n)
  intro shape layer wire hs _ hw
  exact .branch (hw.lt (hm.comp hs)) (.copy (hw.mul (n.comp hs))) (DirectoryGate.constant false)

/-- After the determinant computation, reading its nonzero flags takes `q + 3` further layers. -/
theorem signCramerFlags_depth (q m : ℕ) :
    (signCramerFlags q m).depth = (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q
      m).depth + q + 3 := by
  change 0 + (1 + (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q m).depth) +
    (1 + q) + (1 + 0) = _
  omega

end RelativizedClasses
