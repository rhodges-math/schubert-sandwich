import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadLocalLayout

/-! # The selected site keeps the input reads of its arithmetic circuit -/

namespace RelativizedClasses

/-- Replacing the literal count by an equal number casts the input indices and preserves every
register value. -/
theorem LayerSchedule.withInputCount_contents (T : LayerSchedule) (count : ℕ)
    (h : T.literalCount = count) (input : Fin count → Bool) (step wire : ℕ) :
    (T.withInputCount count h).contents input step wire =
      T.contents (fun i => input (i.cast h)) step wire := by
  subst count
  cases T
  rfl

/-- Relate fixed-input reads before opening either side of a numerical choice. -/
theorem LayerSchedule.withInputCount_contents_congr (A B : LayerSchedule) (he : A = B) (count : ℕ)
    (ha : A.literalCount = count) (hb : B.literalCount = count)
    (input : Fin count → Bool) (wire : ℕ) :
    (A.withInputCount count ha).contents input A.depth wire =
      (B.withInputCount count hb).contents input B.depth wire := by
  subst B
  rfl

/-- If `v ≤ u`, the local schedule returns the registers of the scaled remainder test. -/
theorem sturmSiteLocalSchedule_read_scaled (S : LayerSchedule)
    (q count ec width m n u v w : ℕ) (a b : SturmRowPrefixLayout)
    (h : v ≤ u) (input : Fin S.literalCount → Bool) (wire : ℕ) :
    let C := sturmSiteLocalRows S q count ec width m n u v a b
    let L := SturmRowPrefixLayout.packed q count 0
    let R := SturmRowPrefixLayout.packed q count (sturmPackedRowWidth q count)
    let T := sturmSiteScaledRemainder C q count ec width u v w L R
    let D := sturmSiteLocalSchedule S q count ec width m n u v w a b
    D.contents input D.depth wire = T.contents input T.depth wire := by
  intro C L R T D
  let choice := if v ≤ u then T else sturmSiteCoefficientSign C q w L
  have hChoice : choice = T := ite_eq_left h
  have hCount : choice.literalCount = S.literalCount := (congrArg LayerSchedule.literalCount
    hChoice).trans rfl
  change (choice.withInputCount S.literalCount hCount).contents input choice.depth wire = _
  exact (LayerSchedule.withInputCount_contents_congr choice T hChoice S.literalCount hCount rfl
    input wire).trans
    (LayerSchedule.withInputCount_contents T S.literalCount rfl input T.depth wire)

/-- If `u < v`, the local schedule returns the coefficient-sign registers of its first packed
row. -/
theorem sturmSiteLocalSchedule_read_coefficient (S : LayerSchedule)
    (q count ec width m n u v w : ℕ) (a b : SturmRowPrefixLayout)
    (h : ¬ v ≤ u) (input : Fin S.literalCount → Bool) (wire : ℕ) :
    let C := sturmSiteLocalRows S q count ec width m n u v a b
    let L := SturmRowPrefixLayout.packed q count 0
    let T := sturmSiteCoefficientSign C q w L
    let D := sturmSiteLocalSchedule S q count ec width m n u v w a b
    D.contents input D.depth wire = T.contents input T.depth wire := by
  intro C L T D
  let R := SturmRowPrefixLayout.packed q count (sturmPackedRowWidth q count)
  let choice := if v ≤ u then sturmSiteScaledRemainder C q count ec width u v w L R else T
  have hChoice : choice = T := ite_eq_right h
  have hCount : choice.literalCount = S.literalCount := (congrArg LayerSchedule.literalCount
    hChoice).trans rfl
  change (choice.withInputCount S.literalCount hCount).contents input choice.depth wire = _
  exact (LayerSchedule.withInputCount_contents_congr choice T hChoice S.literalCount hCount rfl
    input wire).trans
    (LayerSchedule.withInputCount_contents T S.literalCount rfl input T.depth wire)

end RelativizedClasses
