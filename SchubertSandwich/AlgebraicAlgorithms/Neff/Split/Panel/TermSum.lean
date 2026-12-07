import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.TermInputs
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.SumFromRecords
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.SumPadding
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.BroadcastRecordReadout

/-! # The finite Taylor integral as parallel fraction terms and a sum -/

namespace PolynomialSystems.GaussianFraction

/-- The primitive of the jet uses this degree-indexed fraction coefficient. -/
noncomputable def panelIntegralTerm (jet : GaussianScaledPolynomial) (step : GaussianFraction)
    (index : ℕ) :
    GaussianFraction :=
  (jet.readCoeff index).mul ((step.pow (index + 1)).mul ((ofInt (index + 1 : ℤ) 0).inv))

end PolynomialSystems.GaussianFraction

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- Unused terms return the zero record, including its unit denominator. -/
def panelTermArmGather (q order index wire : ℕ) : AddressedGate :=
  if index ≤ order then .copy wire else .constant (decide (wire = 2 * 2 ^ q))

/-- Pad the term array at the final gather without changing any arm dimensions. -/
abbrev panelTermArm (q depth order index : ℕ) : LayerSchedule :=
  (panelTermSchedule q depth index).routeInto (bitSource (F q))
    (panelTermArmGather q order index)

/-- Both polynomial and displacement records are broadcast to the complete term bank. -/
abbrev panelTermBank (q depth order : ℕ) : LayerSchedule :=
  broadcastFamily (panelTermArm q depth order) (2 ^ depth)

/-- Pack the term records into the consecutive input slots of the denominator-cleared sum. -/
def panelTermSumRoute (q depth order wire : ℕ) : AddressedGate :=
  .copy (wire / F q * (panelTermArm q depth order 0).width + wire % F q)

/-- Read the exact finite sum of a centered jet against its side displacement. -/
abbrev panelTermSumSchedule (q depth order : ℕ) : LayerSchedule :=
  (panelTermBank q depth order).routeInto (gaussianSumFromRecords q depth)
    (panelTermSumRoute q depth order)

private theorem panelTermArm_eval {q depth order : ℕ} (hq : 3 ≤ 2 ^ q)
    (hl : depth ≤ q)
    (p : GaussianScaledPolynomial) (x : GaussianFraction) (index : Fin (2 ^ depth)) (i : Fin
      (F q)) :
    let terms := fun j : Fin (order + 1) => GaussianFraction.panelIntegralTerm p x j.val
    (panelTermArm q depth order index.val).circuit.eval (panelTermInputs p x) i =
      gaussianFractionRecordBits (GaussianFraction.padSumInputs terms index) i := by
  intro terms
  let T := panelTermSchedule q depth index.val
  let input := panelTermInputs (q := q) p x
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (panelTermArmGather q order index.val i.val).eval (T.contents input T.depth) = _
  by_cases hi : index.val ≤ order
  · have hk : index.val < 2 ^ q := index.isLt.trans_le (Nat.pow_le_pow_right (by decide) hl)
    rw [panelTermArmGather, ite_eq_left hi, GaussianFraction.padSumInputs,
      dite_eq_left (Nat.lt_succ_of_le hi), AddressedGate.eval, ← T.eval_eq_contents]
    exact panelTermSchedule_eval hq (Nat.succ_le_of_lt index.isLt) hk p x i
  · rw [panelTermArmGather, ite_eq_right hi, GaussianFraction.padSumInputs,
      dite_eq_right (fun h => hi (Nat.le_of_lt_succ h)), AddressedGate.eval]
    exact (zeroFractionRecord_bit q i).symm

private theorem panelTermArm_literalCount (q depth order a : ℕ) :
    (panelTermArm q depth order a).literalCount = scaledPolynomialRecordWidth q + F q := rfl

private theorem panelTermArm_resultCount (q depth order a : ℕ) :
    (panelTermArm q depth order a).resultCount = F q := rfl

private theorem panelTermArm_width (q depth order a : ℕ) :
    (panelTermArm q depth order a).width = (panelTermArm q depth order 0).width := rfl

private theorem panelTermArm_depth (q depth order a : ℕ) :
    (panelTermArm q depth order a).depth = (panelTermArm q depth order 0).depth := rfl

/-- The padded rectangular sum has exactly the raw record of the desired finite sum. -/
theorem panelTermSumSchedule_eval {q depth order : ℕ} (hq : 3 ≤ 2 ^ q) (hl : depth ≤ q)
    (ho : order + 1 ≤ 2 ^ depth) (p : GaussianScaledPolynomial) (x : GaussianFraction)
    (i : Fin (F q)) :
    let terms := fun j : Fin (order + 1) => GaussianFraction.panelIntegralTerm p x j.val
    (panelTermSumSchedule q depth order).circuit.eval (panelTermInputs p x) i =
      gaussianFractionRecordBits (GaussianFraction.sumBank terms) i := by
  intro terms
  let T := panelTermArm q depth order
  let B := panelTermBank q depth order
  let S := gaussianSumFromRecords q depth
  let input := panelTermInputs (q := q) p x
  let bank : Fin (2 ^ depth) → GaussianFraction := GaussianFraction.padSumInputs terms
  have hr := broadcastFamily_recordReadout (family := T) (blocks := 2 ^ depth) (length := F q)
    (fun j => (panelTermArm_literalCount q depth order j.val).trans
      (panelTermArm_literalCount q depth order 0).symm)
    (fun j => panelTermArm_width q depth order j.val) (fun j => panelTermArm_depth q depth
      order j.val)
    (fun j => panelTermArm_resultCount q depth order j) input
    (fun j => gaussianFractionRecordBits (bank j)) (fun row bit => panelTermArm_eval hq hl
      p x row bit)
  have load : (fun j : Fin S.literalCount => (panelTermSumRoute q depth order j.val).eval
      (B.contents input B.depth)) = gaussianFractionRecordsBits bank := by
    funext j
    exact congrFun hr ⟨j.val, j.isLt⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change S.contents _ S.depth i.val = _
  rw [load, ← S.eval_eq_contents, gaussianSumFromRecords_eval hl bank,
    GaussianFraction.sumBank_padSumInputs ho]

/-- Compact addressing covers the broadcast, zero padding and final sum. -/
theorem panelTermSumDirectory {q depth order : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn depth)
    (ho : DirectoryNat order) : LayerDirectory (fun x => panelTermSumSchedule (q x) (depth x)
      (order x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let f := (c 3).mul n
  have arm {index : List Bool → ℕ} (hi : DirectoryNat index) :
      LayerDirectory (fun x => panelTermArm (q x) (depth x) (order x) (index x)) := by
    apply (panelTermDirectory hq ht hi).routeInto (LayerDirectory.source f)
    intro shape layer wire hs _ hw
    exact .branch ((hi.comp hs).le (ho.comp hs)) (.copy hw) (.test (hw.eq ((c 2).mul (n.comp hs))))
  have B : LayerDirectory (fun x => panelTermBank (q x) (depth x) (order x)) := by
    apply broadcastFamilyDirectory (DirectoryNat.twoPow ht) (arm (c 0))
    intro shape block layer wire hf hb hl hw
    let n' := n.comp hf
    let A' := panelTermDirectory (hq.comp hf) (ht.comp hf) hb
    have L : LayerDirectory (fun s => panelTermArm (q (shape s)) (depth (shape s)) (order (shape s))
      (block s)) := by
      apply A'.routeInto (LayerDirectory.source ((c 3).mul n'))
      intro shape' layer' wire' hf' _ h
      exact .branch ((hb.comp hf').le ((ho.comp hf).comp hf')) (.copy h)
        (.test (h.eq ((c 2).mul (n'.comp hf'))))
    exact L.router id_mem_FP hl hw
  apply B.routeInto (gaussianSumFromRecordsDirectory hq ht)
  intro shape layer wire hf _ hw
  let w := f.comp hf
  exact .copy (((hw.div w).mul ((arm (c 0)).width.comp hf)).add (hw.mod w))

end RelativizedClasses