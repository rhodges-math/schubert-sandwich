import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchOrdinalLayout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchAddressRead
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadResources
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Core

/-! # Resource bounds for a single augmented Sturm coefficient column -/

namespace RelativizedClasses

open PolynomialSystems WithinExponent PolynomialSystems.Berkowitz

private theorem sturmSiteDirect_width_le (S : LayerSchedule) (q j : ℕ) (a : SturmRowPrefixLayout) :
    (sturmSiteDirectSchedule S q j a).width ≤ S.width + 2 ^ (11 * q + 9) := by
  have hN : WithinExponent q (2 ^ q) := le_rfl
  have hP : 2 ^ q * 2 ^ q ≤ 2 ^ (11 * q + 9) := (hN.mul hN).mono (by omega)
  change max S.width (2 ^ q * 2 ^ q) ≤ _
  exact max_le (Nat.le_add_right _ _) (hP.trans (Nat.le_add_left _ _))

private theorem sturmSiteCoefficient_width_le (S : LayerSchedule) (q j : ℕ)
    (a : SturmRowPrefixLayout) :
    (sturmSiteCoefficientSign S q j a).width ≤ S.width + 2 ^ (11 * q + 9) := by
  have hP : (convolutionSeparated q).width ≤ 2 ^ (11 * q + 9) :=
    WithinExponent.mono (convolutionSeparated_width_le q) (by omega)
  change max S.width (convolutionSeparated q).width ≤ _
  exact max_le (Nat.le_add_right _ _) (hP.trans (Nat.le_add_left _ _))

private theorem sturmSitePivot_width_le (S : LayerSchedule) {q count ec width m n j : ℕ}
    (hc : count ≤ 2 ^ q) (he : ec + 1 ≤ 2 ^ q)
    (common zero : Bool) (a b : SturmRowPrefixLayout) :
    (sturmSitePivotSchedule S q count ec width m n j common zero a b).width ≤ S.width + 2 ^
      (11 * q + 9) := by
  have hP : 2 ^ (10 * q + 6) ≤ 2 ^ (11 * q + 9) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact (sturmSitePivotSchedule_width_le S hc he common zero a b).trans
    (max_le (Nat.le_add_right _ _) (hP.trans (Nat.le_add_left _ _)))

private theorem sturmSiteDirect_depth_le (S : LayerSchedule) (q j : ℕ) (a : SturmRowPrefixLayout) :
    (sturmSiteDirectSchedule S q j a).depth ≤ S.depth + 1200 * (q + 1) ^ 3 := by
  have h : 1 ≤ (q + 1) ^ 3 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos q) 3)
  change S.depth + (1 + 0) ≤ _
  omega

private theorem sturmSiteCoefficient_depth_le (S : LayerSchedule) (q j : ℕ)
    (a : SturmRowPrefixLayout) :
    (sturmSiteCoefficientSign S q j a).depth ≤ S.depth + 1200 * (q + 1) ^ 3 := by
  have h : 1 + (convolutionSeparated q).depth ≤ 1200 * (q + 1) ^ 3 := by
    rw [convolutionSeparated_depth]
    nlinarith [Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  change S.depth + (1 + (convolutionSeparated q).depth) ≤ _
  exact Nat.add_le_add_left h _

private theorem sturmSitePivot_depth_le (S : LayerSchedule) (q count ec width m n j : ℕ)
    (common zero : Bool) (a b : SturmRowPrefixLayout) :
    (sturmSitePivotSchedule S q count ec width m n j common zero a b).depth ≤ S.depth + 1200 *
      (q + 1) ^ 3 := by
  have h : 1 ≤ (q + 1) ^ 3 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos q) 3)
  exact (sturmSitePivotSchedule_depth_le S q count ec width m n j common zero a b).trans (by omega)

/-- The depth increment for any site is cubic in the word exponent. -/
theorem sturmSiteDispatchSchedule_depth_le (S : LayerSchedule) (q count ec width : ℕ)
    (site : SturmSiteFields) (rows : Fin 7 → SturmRowPrefixLayout) (kind : ℕ) :
    (sturmSiteDispatchSchedule S q count ec width site rows kind).depth ≤ S.depth + 1200 *
      (q + 1) ^ 3 := by
  have direct (i : Fin 7) := sturmSiteDirect_depth_le S q site.firstPosition (rows i)
  have leading (j : ℕ) (i : Fin 7) := sturmSiteCoefficient_depth_le S q j (rows i)
  have pivot (m n : ℕ) (common zero : Bool) (i j : Fin 7) :=
    sturmSitePivot_depth_le S q count ec width m n site.firstPosition common zero (rows i) (rows j)
  change (sturmSiteDispatchWorker S q count ec width site rows kind).depth ≤ _
  unfold sturmSiteDispatchWorker
  split
  · exact direct 0
  · exact direct 1
  · exact direct 2
  · exact pivot site.tags.rootDegree site.tags.derivativeDegree true site.secondZero 0 1
  · exact direct 3
  · exact pivot site.tags.squarefreeDegree site.tags.testDegree true site.secondZero 3 2
  · exact direct 4
  · exact direct 5
  · exact direct 6
  · exact pivot site.armLeft site.armRight false false 4 6
  · exact leading site.armLeft 4
  · exact leading site.armRight 6
  · exact sturmSiteLocalSchedule_depth_le S q count ec width site.armLeft site.armRight
      site.firstPosition
      site.secondPosition site.thirdPosition (rows 4) (rows 6)

/-- Dispatching a Sturm site adds at most `1200 * (q + 1)^3` layers to the source. -/
theorem sturmSiteOrdinalSchedule_depth_le (S : LayerSchedule) (q count ec width cap address : ℕ)
    (rows : Fin 7 → SturmRowPrefixLayout) :
    (sturmSiteOrdinalSchedule S q count ec width cap address rows).depth ≤
      S.depth + 1200 * (q + 1) ^ 3 :=
  sturmSiteDispatchSchedule_depth_le S q count ec width _ rows _

end RelativizedClasses
