import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.Defs

/-! # Tests selection, pass block: compact descriptions of the gates

Every routing gate of the pass block is a `DirectoryGate` when `q` is unary and the remaining
parameters and addresses are compact numbers. -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev cst := DirectoryNat.constant

section Gates

variable {Q C D R K J P A B : List Bool → ℕ}

/-! ## Numbers -/

/-- Compute the word width from the unary word exponent. -/
theorem passN_dir (hq : UnaryFn Q) : DirectoryNat (fun x => 2 ^ Q x) := DirectoryNat.twoPow hq

/-- Compute the width of the packed polynomial record. -/
theorem passW_dir (hq : UnaryFn Q) : DirectoryNat (fun x => scaledPolynomialRecordWidth (Q x)) :=
  (((cst 2).mul ((DirectoryNat.twoPow hq).mul (DirectoryNat.twoPow hq))).add
    (DirectoryNat.twoPow hq)).congr fun _ => rfl

/-- Compute the starting address of the shift and range difference words. -/
theorem passB1_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB1 (Q x)) :=
  (passW_dir hq).add ((cst 2).mul (passN_dir hq))
/-- Compute the starting address of the contour radius record. -/
theorem passB2_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB2 (Q x)) :=
  (passB1_dir hq).add ((cst 5).mul (passN_dir hq))
/-- Compute the starting address of the triangle vertex records. -/
theorem passB3_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB3 (Q x)) :=
  (passB2_dir hq).add ((cst 3).mul (passN_dir hq))
/-- Compute the starting address of the segment avoidance flags. -/
theorem passB4_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB4 (Q x)) :=
  (passB3_dir hq).add ((cst 12).mul ((cst 3).mul (passN_dir hq)))
/-- Compute the starting address of the pairs of edge variation words. -/
theorem passB5_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB5 (Q x)) :=
  (passB4_dir hq).add (cst 9)
/-- Compute the starting address of the oriented edge difference words. -/
theorem passB6_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB6 (Q x)) :=
  (passB5_dir hq).add ((cst 36).mul (passN_dir hq))
/-- Compute the starting address of the partial triangle differences. -/
theorem passB7_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB7 (Q x)) :=
  (passB6_dir hq).add ((cst 18).mul (passN_dir hq))
/-- Compute the starting address of the final triangle words. -/
theorem passB8_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB8 (Q x)) :=
  (passB7_dir hq).add ((cst 6).mul (passN_dir hq))
/-- Compute the starting address of the nonzero band flag. -/
theorem passB9_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB9 (Q x)) :=
  (passB8_dir hq).add ((cst 6).mul (passN_dir hq))
/-- Compute the starting address of the triangle nonnegativity flags. -/
theorem passB10_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB10 (Q x)) :=
  (passB9_dir hq).add (cst 1)
/-- Compute the starting address of the count guards. -/
theorem passB11_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB11 (Q x)) :=
  (passB10_dir hq).add (cst 6)
/-- Compute the starting address of the guarded cone counts. -/
theorem passB12_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB12 (Q x)) :=
  (passB11_dir hq).add (cst 6)
/-- Compute the starting address of the count comparison words. -/
theorem passB13_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB13 (Q x)) :=
  (passB12_dir hq).add ((cst 6).mul (passN_dir hq))
/-- Compute the starting address of the count difference flags. -/
theorem passB14_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB14 (Q x)) :=
  (passB13_dir hq).add ((cst 4).mul (passN_dir hq))
/-- Compute the starting address of the individual pass failure flags. -/
theorem passB15_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB15 (Q x)) :=
  (passB14_dir hq).add (cst 2)
/-- Compute the starting address of the combined failure flag. -/
theorem passB16_dir (hq : UnaryFn Q) : DirectoryNat (fun x => passB16 (Q x)) :=
  (passB15_dir hq).add (cst 16)

/-- Compute the positive denominator of the band slopes. -/
theorem passD_dir (hd : DirectoryNat D) : DirectoryNat (fun x => passD (D x)) :=
  ((hd.mul (((cst 2).mul hd).add (cst 1))).sub (cst 1)).add (cst 1)

/-- Compute the positive denominator used in the geometric sample count. -/
theorem passDen_dir (hd : DirectoryNat D) : DirectoryNat (fun x => passDen (D x)) :=
  (((cst 64).mul (hd.pow 2)).sub (cst 1)).add (cst 1)

/-- Compute the number of geometric samples from the degree and precision parameters. -/
theorem passSamples_dir (hd : DirectoryNat D) (hr : DirectoryNat R) (hc : DirectoryNat C) :
    DirectoryNat (fun x => passSamples (D x) (R x) (C x)) :=
  ((cst 64).mul (hd.pow 2)).mul ((hc.add (cst 3)).add (hr.add (cst 2)))

/-- Compute the integer threshold for the balance condition. -/
theorem passK_dir (hd : DirectoryNat D) : DirectoryNat (fun x => passK (D x)) :=
  ((cst 23).mul hd).div (cst 24)

/-- Compute the first point index of an addressed avoidance segment. -/
theorem passAvoidA_dir (hi : DirectoryNat J) : DirectoryNat (fun x => passAvoidA (J x)) :=
  DirectoryNat.branch (hi.eq (cst 0)) (cst 1) (cst 0)

/-- Compute the second point index of an addressed avoidance segment. -/
theorem passAvoidB_dir (hi : DirectoryNat J) : DirectoryNat (fun x => passAvoidB (J x)) :=
  DirectoryNat.branch (hi.eq (cst 0)) (cst 2)
    (DirectoryNat.branch (hi.le (cst 4)) ((cst 3).add ((cst 3).mul (hi.sub (cst 1))))
      ((cst 4).add ((cst 3).mul (hi.sub (cst 5)))))

/-- Compute the second vertex index of a triangle. -/
theorem passTriB_dir (hi : DirectoryNat J) : DirectoryNat (fun x => passTriB (J x)) :=
  ((cst 3).add ((cst 3).mul ((hi.mod (cst 2)).add (cst 1)))).add (hi.div (cst 2))

/-- Compute the third vertex index of a triangle. -/
theorem passTriC_dir (hi : DirectoryNat J) : DirectoryNat (fun x => passTriC (J x)) :=
  ((cst 3).add ((cst 9).mul (hi.mod (cst 2)))).add (hi.div (cst 2))

/-- Compute the starting point index of an oriented triangle edge. -/
theorem passEdgeA_dir (hi : DirectoryNat J) : DirectoryNat (fun x => passEdgeA (J x)) :=
  DirectoryNat.branch ((hi.mod (cst 3)).eq (cst 0)) (cst 0)
    (DirectoryNat.branch ((hi.mod (cst 3)).eq (cst 1)) (passTriB_dir (hi.div (cst 3)))
      (passTriC_dir (hi.div (cst 3))))

/-- Compute the terminal point index of an oriented triangle edge. -/
theorem passEdgeB_dir (hi : DirectoryNat J) : DirectoryNat (fun x => passEdgeB (J x)) :=
  DirectoryNat.branch ((hi.mod (cst 3)).eq (cst 0)) (passTriB_dir (hi.div (cst 3)))
    (DirectoryNat.branch ((hi.mod (cst 3)).eq (cst 1)) (passTriC_dir (hi.div (cst 3))) (cst 0))

/-! ## Gates -/

/-- Address a bit of the center, an offset point, or a contour vertex. -/
theorem passPointGate_dir (hq : UnaryFn Q) (hc : DirectoryNat C) (hp : DirectoryNat P)
    (hj : DirectoryNat J) : DirectoryGate (fun x => passPointGate (Q x) (C x) (P x) (J x)) := by
  have N := passN_dir hq
  unfold passPointGate
  exact .branch (hp.le (cst 2))
    (.branch (hj.lt N)
      (.branch (hp.eq (cst 0)) (.copy ((passW_dir hq).add hj))
        (.branch (hp.eq (cst 1)) (.copy ((passB1_dir hq).add hj))
          (.copy (((passB1_dir hq).add N).add hj))))
      (.branch (hj.lt ((cst 2).mul N)) (DirectoryGate.constant false)
        (DirectoryGate.test ((hj.sub ((cst 2).mul N)).eq hc))))
    (.copy (((passB3_dir hq).add ((hp.sub (cst 3)).mul ((cst 3).mul N))).add hj))

/-- Address a bit of a rational band slope record. -/
theorem passSlopeGate_dir (hq : UnaryFn Q) (hd : DirectoryNat D) (hk : DirectoryNat K)
    (hj : DirectoryNat J) : DirectoryGate (fun x => passSlopeGate (Q x) (D x) (K x) (J x)) := by
  have N := passN_dir hq
  have W := passW_dir hq
  unfold passSlopeGate
  exact .branch (hj.lt N)
    (.branch (hk.eq (cst 0)) (.copy ((W.add N).add hj))
      (.branch (hk.eq (cst 1)) (.copy (((passB1_dir hq).add ((cst 2).mul N)).add hj))
        (.branch (hj.eq (cst 0)) (DirectoryGate.constant true)
          (.copy ((W.add N).add (hj.sub (cst 1)))))))
    (.branch (hj.lt ((cst 2).mul N)) (DirectoryGate.constant false)
      (.literal (DirectoryNat.testBit
        (DirectoryNat.branch (hk.eq (cst 2)) ((cst 2).mul (passD_dir hd)) (passD_dir hd))
        (hj.sub ((cst 2).mul N)))))

/-- Address the polynomial and endpoint operands of a selected line test. -/
theorem passLineGate_dir (hq : UnaryFn Q) (hc : DirectoryNat C) (ha : DirectoryNat A)
    (hb : DirectoryNat B) (hj : DirectoryNat J) :
    DirectoryGate (fun x => passLineGate (Q x) (C x) (A x) (B x) (J x)) := by
  have N := passN_dir hq
  have W := passW_dir hq
  unfold passLineGate
  exact .branch (hj.lt W) (.copy hj)
    (.branch (hj.lt (W.add ((cst 3).mul N))) (passPointGate_dir hq hc ha (hj.sub W))
      (passPointGate_dir hq hc hb ((hj.sub W).sub ((cst 3).mul N))))

/-- Address the operands of the center and band range subtractions. -/
theorem passSub1Gate_dir (hq : UnaryFn Q) (hr : DirectoryNat R) (hc : DirectoryNat C)
    (hb : DirectoryNat B) (hj : DirectoryNat J) :
    DirectoryGate (fun x => passSub1Gate (Q x) (R x) (C x) (B x) (J x)) := by
  have N := passN_dir hq
  have W := passW_dir hq
  unfold passSub1Gate
  exact .branch (hj.lt N)
    (.branch (hb.eq (cst 2)) (.copy ((W.add N).add hj))
      (.branch (hb.eq (cst 4)) (DirectoryGate.test ((hr.add hc).le hj)) (.copy (W.add hj))))
    (.branch (hb.eq (cst 0)) (DirectoryGate.test ((hj.sub N).eq (cst 0)))
      (.branch ((hb.eq (cst 1)).or (hb.eq (cst 2))) (DirectoryGate.constant true)
        (.branch (hb.eq (cst 3)) (DirectoryGate.test ((hj.sub N).eq (hr.add hc)))
          (.copy (W.add (hj.sub N))))))

/-- Address the center, radius, and slope operands of a vertex computation. -/
theorem passVertexGate_dir (hq : UnaryFn Q) (hd : DirectoryNat D) (hc : DirectoryNat C)
    (hk : DirectoryNat K) (hj : DirectoryNat J) :
    DirectoryGate (fun x => passVertexGate (Q x) (D x) (C x) (K x) (J x)) := by
  have N := passN_dir hq
  unfold passVertexGate
  exact .branch (hj.lt ((cst 3).mul N)) (passPointGate_dir hq hc (cst 0) hj)
    (.branch (hj.lt ((cst 2).mul ((cst 3).mul N)))
      (.copy ((passB2_dir hq).add (hj.sub ((cst 3).mul N))))
      (passSlopeGate_dir hq hd hk (hj.sub ((cst 2).mul ((cst 3).mul N)))))

/-- Address the two variation words used in the first edge subtraction. -/
theorem passL1Gate_dir (hq : UnaryFn Q) (hb : DirectoryNat B) (hj : DirectoryNat J) :
    DirectoryGate (fun x => passL1Gate (Q x) (B x) (J x)) := by
  have N := passN_dir hq
  have h3 := (hb.mod (cst 3)).eq (cst 0)
  unfold passL1Gate
  exact .branch (hj.lt N)
    (.copy ((((passB5_dir hq).add (hb.mul ((cst 2).mul N))).add
      (DirectoryNat.branch h3 N (cst 0))).add hj))
    (.copy ((((passB5_dir hq).add (hb.mul ((cst 2).mul N))).add
      (DirectoryNat.branch h3 (cst 0) N)).add (hj.sub N)))

/-- Address the first two edge differences used in the partial triangle word. -/
theorem passL2Gate_dir (hq : UnaryFn Q) (hb : DirectoryNat B) (hj : DirectoryNat J) :
    DirectoryGate (fun x => passL2Gate (Q x) (B x) (J x)) := by
  have N := passN_dir hq
  unfold passL2Gate
  exact .branch (hj.lt N) (.copy (((passB6_dir hq).add (((cst 3).mul hb).mul N)).add hj))
    (.copy (((passB6_dir hq).add ((((cst 3).mul hb).add (cst 1)).mul N)).add (hj.sub N)))

/-- Address the operands of the final triangle subtraction. -/
theorem passTGate_dir (hq : UnaryFn Q) (hb : DirectoryNat B) (hj : DirectoryNat J) :
    DirectoryGate (fun x => passTGate (Q x) (B x) (J x)) := by
  have N := passN_dir hq
  unfold passTGate
  exact .branch (hj.lt N) (.copy (((passB7_dir hq).add (hb.mul N)).add hj))
    (.copy (((passB6_dir hq).add ((((cst 3).mul hb).add (cst 2)).mul N)).add (hj.sub N)))

/-- Address a count guard, including its band test when required. -/
theorem passHGate_dir (hq : UnaryFn Q) (hi : DirectoryNat J) :
    DirectoryGate (fun x => passHGate (Q x) (J x)) := by
  unfold passHGate
  exact .branch (hi.lt (cst 2)) (.conj ((passB10_dir hq).add hi) (passB9_dir hq))
    (.copy ((passB10_dir hq).add hi))

/-- Address an output bit of a guarded cone count. -/
theorem passCountGate_dir (hq : UnaryFn Q) (hi : DirectoryNat J) :
    DirectoryGate (fun x => passCountGate (Q x) (J x)) := by
  have N := passN_dir hq
  unfold passCountGate
  exact .branch (((hi.mod N).add (cst 1)).lt N)
    (.conj ((passB11_dir hq).add (hi.div N))
      (((passB8_dir hq).add ((hi.div N).mul N)).add ((hi.mod N).add (cst 1))))
    (DirectoryGate.constant false)

/-- Address the cone count and threshold operands of a comparison. -/
theorem passCmpGate_dir (hq : UnaryFn Q) (hd : DirectoryNat D) (hs : DirectoryNat B)
    (hj : DirectoryNat J) : DirectoryGate (fun x => passCmpGate (Q x) (D x) (B x) (J x)) := by
  have N := passN_dir hq
  unfold passCmpGate
  exact .branch (hj.lt N)
    (.branch (hs.lt (cst 2)) (.copy (((passB12_dir hq).add (hs.mul N)).add hj))
      (.literal (DirectoryNat.testBit (passK_dir hd) hj)))
    (.copy (((passB12_dir hq).add (((cst 2).add (hs.mod (cst 2))).mul N)).add (hj.sub N)))

/-- Address an individual pass-condition failure flag. -/
theorem passYGate_dir (hq : UnaryFn Q) (hi : DirectoryNat J) :
    DirectoryGate (fun x => passYGate (Q x) (J x)) := by
  have N := passN_dir hq
  unfold passYGate
  exact .branch (hi.eq (cst 0)) (.neg (((passB1_dir hq).add ((cst 3).mul N)).add (N.sub (cst 1))))
    (.branch (hi.eq (cst 1)) (.neg (((passB1_dir hq).add ((cst 4).mul N)).add (N.sub (cst 1))))
      (.branch (hi.le (cst 10)) (.neg ((passB4_dir hq).add (hi.sub (cst 2))))
        (.branch (hi.le (cst 12)) (.copy ((passB14_dir hq).add (hi.sub (cst 11))))
          (.branch (hi.le (cst 14))
            (.copy (((passB13_dir hq).add (((cst 2).add (hi.sub (cst 13))).mul N)).add
              (N.sub (cst 1))))
            (DirectoryGate.constant false)))))

/-- Address an output field of the selection record. -/
theorem passOutGate_dir (hq : UnaryFn Q) (hc : DirectoryNat C) (hj : DirectoryNat J) :
    DirectoryGate (fun x => passOutGate (Q x) (C x) (J x)) := by
  have N := passN_dir hq
  have W := passW_dir hq
  have F := (cst 1).add ((cst 3).mul N)
  unfold passOutGate
  exact .branch (hj.eq (cst 0)) (.neg (passB16_dir hq))
    (.branch (hj.lt F) (passPointGate_dir hq hc (cst 0) (hj.sub (cst 1)))
      (.branch (hj.lt (F.add N)) (.copy ((W.add N).add ((hj.sub (cst 1)).sub ((cst 3).mul N))))
        (.branch (hj.lt (F.add ((cst 2).mul N)))
          (.copy (((passB12_dir hq).add ((cst 4).mul N)).add
            (((hj.sub (cst 1)).sub ((cst 3).mul N)).sub N)))
          (.copy (((passB12_dir hq).add ((cst 5).mul N)).add
            (((hj.sub (cst 1)).sub ((cst 3).mul N)).sub ((cst 2).mul N)))))))

end Gates

end RelativizedClasses
