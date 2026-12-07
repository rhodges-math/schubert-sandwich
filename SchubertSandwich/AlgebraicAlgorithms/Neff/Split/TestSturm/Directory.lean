import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.LogicDefs
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Head
import SchubertSandwich.AlgebraicAlgorithms.Algebra.FirstPassingDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.AdderDirectory

/-! # Tests layer: directories of the Boolean part and of the head arm of a Sturm arm -/

namespace RelativizedClasses

open Complexity

/-! ## Generic gates -/

/-- The uniform indexed block family gives a directory for the addressed route gate. -/
theorem blockRoute_gate {width literals wire : List Bool → ℕ} (hw : DirectoryNat width)
    (hl : DirectoryNat literals) (hwire : DirectoryNat wire) {g : List Bool → ℕ → ℕ → AddressedGate}
    (hg : ∀ {b i : List Bool → ℕ}, DirectoryNat b → DirectoryNat i →
      DirectoryGate (fun x => g x (b x) (i x))) :
    DirectoryGate (fun x => blockRoute (width x) (literals x) (g x) (wire x)) :=
  .branch ((hwire.mod hw).lt hl) (hg (hwire.div hw) (hwire.mod hw)) (DirectoryGate.constant false)

/-- Each routed word-sum input gate is obtained from the directory for its operand family. -/
theorem wordSumRoute_gate {q wire : List Bool → ℕ} (hq : UnaryFn q) (hwire : DirectoryNat wire)
    {g : List Bool → ℕ → ℕ → AddressedGate}
    (hg : ∀ {b i : List Bool → ℕ}, DirectoryNat b → DirectoryNat i →
      DirectoryGate (fun x => g x (b x) (i x))) :
    DirectoryGate (fun x => wordSumRoute (q x) (g x) (wire x)) := by
  let A := carryAdderDirectory hq
  exact blockRoute_gate A.width A.literalCount hwire (fun hb hi =>
    .branch (hi.lt (DirectoryNat.twoPow hq)) (hg hb hi) (DirectoryGate.constant false))

/-- The prefix count circuit has a uniform connection directory in the word exponent. -/
theorem prefixCountDirectory' {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => prefixCountSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let S := wordSumDirectory hq
  let A := carryAdderDirectory hq
  apply (LayerDirectory.source n).routeInto (S.replicate n)
  intro shape layer wire hs _ hw
  let w := S.width.comp hs
  let a := A.width.comp hs
  let term := (hw.mod w).div a
  exact .branch ((term.lt (hw.div w)).and ((hw.mod w |>.mod a).eq (DirectoryNat.constant 0)))
    (.copy term) (DirectoryGate.constant false)

/-! ## The gates of the Boolean part -/

section Gates

variable {q a b : List Bool → ℕ} (hq : UnaryFn q) (ha : DirectoryNat a) (hb : DirectoryNat b)
include hq

private theorem rowLen_dir : DirectoryNat (fun x => sturmRowLen (q x)) :=
  (DirectoryNat.twoPow hq).add (DirectoryNat.constant 6)

private theorem off1_dir : DirectoryNat (fun x => sturmOff1 (q x)) :=
  (DirectoryNat.twoPow hq).mul (firstPassingDirectory hq).width

private theorem off2_dir : DirectoryNat (fun x => sturmOff2 (q x)) :=
  (DirectoryNat.twoPow hq).mul (wordSumDirectory hq).width

private theorem rec3_dir : DirectoryNat (fun x => sturmRec3 (q x)) :=
  (prefixCountDirectory' hq).width.add ((off2_dir hq).add (off1_dir hq))

private theorem rec4_dir : DirectoryNat (fun x => sturmRec4 (q x)) :=
  (((DirectoryNat.constant 2).mul (DirectoryNat.twoPow hq)).mul (wordSumDirectory hq).width).add
    (rec3_dir hq)

private theorem head_dir : DirectoryNat (fun x => 2 ^ q x * sturmRowLen (q x)) :=
  (DirectoryNat.twoPow hq).mul (rowLen_dir hq)

include ha hb

/-- A row and candidate successor index determine a directory for the next-row gate. -/
theorem sturmNextGate_gate {j m : List Bool → ℕ} (hj : DirectoryNat j) (hm : DirectoryNat m) :
    DirectoryGate (fun x => sturmNextGate (q x) (a x) (b x) (j x) (m x)) :=
  .branch (hj.lt hm) (.branch (hm.eq ha) (DirectoryGate.constant true)
    (.branch (hm.le hb) (.copy (hm.mul (rowLen_dir hq))) (DirectoryGate.constant false)))
    (DirectoryGate.constant false)

/-- The row, predecessor candidate and bit determine the directory for the parity term gate. -/
theorem sturmStepTermGate_gate {j s bit : List Bool → ℕ} (hj : DirectoryNat j) (hs : DirectoryNat s)
    (hbit : DirectoryNat bit) :
    DirectoryGate (fun x => sturmStepTermGate (q x) (a x) (b x) (j x) (s x) (bit x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let R := rowLen_dir hq
  let o1 := off1_dir hq
  exact .branch (hbit.eq (c 0))
    (.branch (hs.eq (c 0)) (.copy (o1.add ((head_dir hq).add (c 4))))
      (.branch (hs.eq (n.sub (c 1))) (.copy (o1.add ((hj.mul R).add (c 1))))
        (.branch ((hj.lt hs).and (hs.le ha))
          (.conj ((hj.mul (firstPassingDirectory hq).width).add hs)
            (o1.add ((hj.mul R).add ((c 6).add ((hb.sub hj).add (ha.sub hs))))))
          (DirectoryGate.constant false))))
    (DirectoryGate.constant false)

omit ha in
/-- The row and stage offset determine the directory for its signed step flag. -/
theorem sturmStepGate_gate {j offset : List Bool → ℕ} (hj : DirectoryNat j) (ho : DirectoryNat
    offset) :
    DirectoryGate (fun x => sturmStepGate (q x) (b x) (j x) (offset x)) :=
  .branch (hj.le hb)
    (.conj (ho.add ((off2_dir hq).add ((off1_dir hq).add (hj.mul (rowLen_dir hq)))))
      (ho.add (hj.mul (wordSumDirectory hq).width)))
    (DirectoryGate.constant false)

/-- The endpoint block, term index and bit specify a gate in the final positivity sum. -/
theorem sturmPosTermGate_gate {blk s bit : List Bool → ℕ} (hblk : DirectoryNat blk)
    (hs : DirectoryNat s)
    (hbit : DirectoryNat bit) :
    DirectoryGate (fun x => sturmPosTermGate (q x) (a x) (b x) (blk x) (s x) (bit x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let R := rowLen_dir hq
  let r3 := rec3_dir hq
  let H := head_dir hq
  let j := hblk.mod n
  let t := hblk.div n
  exact .branch (j.eq ha)
    (.branch ((hs.eq (c 0)).and (hbit.eq (c 0))) (.copy (r3.add (H.add ((c 2).add t))))
      (.branch ((hs.eq (c 1)).and (hbit.eq (c 0))) (DirectoryGate.constant true)
        (DirectoryGate.constant false)))
    (.branch (hs.eq (c 0)) (.copy ((((n.sub (c 1)).sub j).mul (wordSumDirectory hq).width).add
      hbit))
      (.branch (hbit.eq (c 0))
        (.branch (hs.eq (c 1)) (sturmStepGate_gate hq hb j (prefixCountDirectory' hq).width)
          (.branch (hs.eq (c 2)) (.copy (r3.add (H.add (c 4))))
            (.branch (hs.eq (c 3)) (.copy (r3.add ((j.mul R).add (c 1))))
              (.branch (hs.eq (c 4)) (.copy (r3.add ((j.mul R).add ((c 4).add t))))
                (.branch (hs.eq (c 5)) (DirectoryGate.constant true) (DirectoryGate.constant
                  false))))))
        (DirectoryGate.constant false)))

/-- The compact address determines the directory for the row-presence flag. -/
theorem sturmPresentGate_gate {k : List Bool → ℕ} (hk : DirectoryNat k) :
    DirectoryGate (fun x => sturmPresentGate (q x) (a x) (b x) (k x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let R := rowLen_dir hq
  let r4 := rec4_dir hq
  let j := hk.mod n
  let t := hk.div n
  exact .branch (j.eq ha) (.copy (r4.add ((head_dir hq).add t)))
    (.branch (j.le hb) (.conj (r4.add (j.mul R)) (r4.add ((j.mul R).add ((c 2).add t))))
      (DirectoryGate.constant false))

end Gates

/-- The sign gate at a given endpoint and address has a uniform directory. -/
theorem sturmSignGate_gate {q t w : List Bool → ℕ} (hq : UnaryFn q) (ht : DirectoryNat t)
    (hw : DirectoryNat w) : DirectoryGate (fun x => sturmSignGate (q x) (t x) (w x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  exact .branch (hw.lt n) (.copy ((ht.mul n).add ((n.sub (c 1)).sub hw)))
    (.conj ((ht.mul n).add ((n.sub (c 1)).sub (hw.sub n)))
      (((c 2).mul n).add (((ht.mul n).add ((n.sub (c 1)).sub (hw.sub n))).mul
        (wordSumDirectory hq).width)))

/-! ## The Boolean part -/

/-- The complete Boolean sign logic has a uniform directory from the stored degrees. -/
theorem sturmLogicDirectory {q a b : List Bool → ℕ} (hq : UnaryFn q) (ha : DirectoryNat a)
    (hb : DirectoryNat b) : LayerDirectory (fun x => sturmLogic (q x) (a x) (b x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let F := firstPassingDirectory hq
  let W := wordSumDirectory hq
  let V := signVariationDirectory hq
  have lit : DirectoryNat (fun x => sturmArmLiterals (q x)) := (head_dir hq).add (c 5)
  have L1 : LayerDirectory (fun x => sturmLogic1 (q x) (a x) (b x)) := by
    apply (LayerDirectory.source lit).extendWith (F.replicate n)
    intro shape layer wire hs _ hw
    exact blockRoute_gate (F.width.comp hs) (F.literalCount.comp hs) hw (fun hj hm =>
      sturmNextGate_gate (hq.comp hs) (ha.comp hs) (hb.comp hs) hj hm)
  have L2 : LayerDirectory (fun x => sturmLogic2 (q x) (a x) (b x)) := by
    apply L1.extendWith (W.replicate n)
    intro shape layer wire hs _ hw
    exact blockRoute_gate (W.width.comp hs) (W.literalCount.comp hs) hw (fun hj hi =>
      wordSumRoute_gate (hq.comp hs) hi (fun hs' hbit =>
        sturmStepTermGate_gate (hq.comp hs) (ha.comp hs) (hb.comp hs) hj hs' hbit))
  have L3 : LayerDirectory (fun x => sturmLogic3 (q x) (a x) (b x)) := by
    apply L2.extendWith (prefixCountDirectory' hq)
    intro shape layer wire hs _ hw
    exact sturmStepGate_gate (hq.comp hs) (hb.comp hs) (((n.comp hs).sub (c 1)).sub hw) (c 0)
  have L4 : LayerDirectory (fun x => sturmLogic4 (q x) (a x) (b x)) := by
    apply L3.extendWith (W.replicate ((c 2).mul n))
    intro shape layer wire hs _ hw
    exact blockRoute_gate (W.width.comp hs) (W.literalCount.comp hs) hw (fun hblk hi =>
      wordSumRoute_gate (hq.comp hs) hi (fun hs' hbit =>
        sturmPosTermGate_gate (hq.comp hs) (ha.comp hs) (hb.comp hs) hblk hs' hbit))
  have L5 : LayerDirectory (fun x => sturmLogic5 (q x) (a x) (b x)) := by
    apply L4.extendWith (LayerDirectory.source ((c 2).mul n))
    intro shape layer wire hs _ hw
    exact sturmPresentGate_gate (hq.comp hs) (ha.comp hs) (hb.comp hs) hw
  apply L5.routeInto (V.replicate (c 2))
  intro shape layer wire hs _ hw
  exact blockRoute_gate (V.width.comp hs) (V.literalCount.comp hs) hw (fun ht hi =>
    sturmSignGate_gate (hq.comp hs) ht hi)

/-! ## The head arm -/

/-- The head-evaluation arm has a uniform directory in the word exponent and leading degree. -/
theorem sturmHeadArmDirectory {q m : List Bool → ℕ} (hq : UnaryFn q) (hm : DirectoryNat m) :
    LayerDirectory (fun x => sturmHeadArm (q x) (m x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let W := wordSumDirectory hq
  let Z := balancedDisjunctionDirectory hq
  have hS : LayerDirectory (fun x => sturmHeadStage (q x) (m x)) := by
    apply (LayerDirectory.source ((c 2).mul (n.mul n))).extendWith W
    intro shape layer wire hs _ hw
    exact wordSumRoute_gate (hq.comp hs) hw (fun hblk hi =>
      .branch (hblk.lt (hm.comp hs)) (.copy ((hblk.mul (n.comp hs)).add hi)) (DirectoryGate.constant
        false))
  apply hS.extendWith (Z.replicate (c 2))
  intro shape layer wire hs _ hw
  exact blockRoute_gate (Z.width.comp hs) (Z.literalCount.comp hs) hw (fun hblk hi =>
    .branch (hblk.eq (c 0)) (.copy ((W.width.comp hs).add hi)) (.copy hi))

end RelativizedClasses
