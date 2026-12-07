import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.PreprocessSiteIndex
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatDivision

/-! # Compact decoding of preprocessing keys and projection sites -/

namespace RelativizedClasses

open Complexity

private theorem preprocessorDivisor_directory {cap check : List Bool → ℕ}
    (hc : DirectoryNat cap) (ht : DirectoryNat check) :
    DirectoryNat (fun x => cap x ^ (7 - check x)) := by
  let c := DirectoryNat.constant
  let select (j : ℕ) {value : List Bool → ℕ} (hv : DirectoryNat value) :=
    DirectoryNat.branch (ht.eq (c j)) (hc.pow (7 - j)) hv
  refine (select 0 (select 1 (select 2 (select 3 (select 4 (select 5 (select 6 (c 1)))))))).congr ?_
  intro x
  generalize he : check x = j
  by_cases hj : j < 7
  · interval_cases j <;> rfl
  · have hi : 7 ≤ j := Nat.le_of_not_gt hj
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    have h2 : j ≠ 2 := by omega
    have h3 : j ≠ 3 := by omega
    have h4 : j ≠ 4 := by omega
    have h5 : j ≠ 5 := by omega
    have h6 : j ≠ 6 := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, ite_false, Nat.sub_eq_zero_of_le hi, pow_zero]

/-- The degree proposed by a preprocessing key for a given check is computable in polynomial
time. -/
theorem sturmPreprocessDegreeDirectory {e key check : List Bool → ℕ}
    (he : UnaryFn e) (hk : DirectoryNat key) (ht : DirectoryNat check) :
    DirectoryNat (fun x => sturmPreprocessDegree (e x) (key x) (check x)) := by
  let cap := DirectoryNat.twoPow he
  exact ((hk.div (.constant 8)).div (preprocessorDivisor_directory cap ht)).mod cap

/-- The test kind associated with a preprocessing check number is polynomial-time computable. -/
theorem sturmPreprocessKindDirectory {check : List Bool → ℕ} (ht : DirectoryNat check) :
    DirectoryNat (fun x => sturmPreprocessKind (check x)) := by
  let c := DirectoryNat.constant
  exact .branch (ht.eq (c 2)) (c 3) (.branch (ht.eq (c 3)) (c 4)
    (.branch (ht.eq (c 4)) (c 2) (.branch (ht.eq (c 5)) (c 5) ht)))

/-- The vanishing flag used by a preprocessing check is a polynomial-time predicate on the key and
check. -/
theorem sturmPreprocessZeroDirectory {key check : List Bool → ℕ} (hk : DirectoryNat key)
    (ht : DirectoryNat check) : FPPred (fun x => sturmPreprocessZero (key x) (check x) = true) := by
  let c := DirectoryNat.constant
  let first := (ht.eq (c 1)).or (ht.eq (c 2))
  let second := (ht.eq (c 4)).or (ht.eq (c 5))
  let third := ht.eq (c 7)
  let bit := fun (i : ℕ) => ((hk.div (c i)).mod (c 2)).eq (c 1)
  refine ((first.and (bit 2)).or (first.not.and ((second.and (bit 1)).or (second.not.and (third.and
    (bit 4)))))).of_iff ?_
  intro x
  by_cases hA : check x = 1 ∨ check x = 2
  · simp [sturmPreprocessZero, hA]
  by_cases hB : check x = 4 ∨ check x = 5
  · simp [sturmPreprocessZero, hA, hB]
  · by_cases hC : check x = 7 <;> simp [sturmPreprocessZero, hA, hB, hC]

/-- The site address for a key, check and candidate degree is computable in polynomial time. -/
theorem sturmPreprocessSiteAddressDirectory {e key check j : List Bool → ℕ}
    (he : UnaryFn e) (hk : DirectoryNat key) (ht : DirectoryNat check) (hj : DirectoryNat j) :
    DirectoryNat (fun x => sturmPreprocessSiteAddress (e x) (key x) (check x) (j x)) := by
  let c := DirectoryNat.constant
  let cap := DirectoryNat.twoPow he
  let tail := (cap.pow 3).mul (c 2)
  let size := (cap.pow 2).mul ((c 13).mul tail)
  let gcd := (ht.eq (c 2)).or (ht.eq (c 5))
  have hFlag : DirectoryNat (fun x => (sturmPreprocessSiteFlag (key x) (check x)).toNat) := by
    refine (DirectoryNat.branch (gcd.and (sturmPreprocessZeroDirectory hk ht)) (c 1) (c 0)).congr ?_
    intro x
    by_cases h : check x = 2 ∨ check x = 5
    · cases hz : sturmPreprocessZero (key x) (check x) <;> simp [sturmPreprocessSiteFlag, h, hz]
    · simp [sturmPreprocessSiteFlag, h]
  exact ((((hk.div (c 4)).mul size).add ((sturmPreprocessKindDirectory ht).mul tail)).add
    ((hj.mul (cap.pow 2)).mul (c 2))).add hFlag

end RelativizedClasses
