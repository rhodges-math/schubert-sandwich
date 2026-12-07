import SchubertSandwich.SchubertIntersections.GenericIntersectionSpec
import SchubertSandwich.SchubertIntersections.LongestSchubertCell
import SchubertSandwich.SchubertIntersections.OppositeFrameMeet
import SchubertSandwich.SchubertIntersections.SmallRanks

/-! # The generic intersection coefficient for the identity factor -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation
open scoped Classical

private theorem schubertCoefficient_id_of_equal_length {n : ℕ} (hn : 2 ≤ n)
    (u w : Equiv.Perm (Fin n)) (hdegree : length u = length w) :
    schubertCoefficient u 1 w = if u = w then 1 else 0 := by
  let v : Equiv.Perm (Fin n) := 1
  have hv : length v = 0 := length_refl n
  have hvrev : v.trans Fin.revPerm = Fin.revPerm := by
    apply Equiv.ext
    intro i
    rfl
  have hbalanced : length w = length u + length v := by
    rw [hv, Nat.add_zero]
    exact hdegree.symm
  obtain ⟨p, hp, _, hspec⟩ := intersectionCount_spec n hn u v w hbalanced 1
  obtain ⟨gh, hgh, hopposite⟩ := exists_opposite_flag_in_parameterOpen hp
  obtain ⟨a, b, hf⟩ := exists_upper_rev_upper gh.2 hopposite
  let S := framedSchubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w 1 gh
  obtain ⟨_, hcard, hcoords⟩ := hspec gh hgh
  change Nat.card S = schubertCoefficient u v w at hcard
  let point := flagTransport n (a.val, cellFlag (u.trans Fin.revPerm) (fun _ => (0 : ℂ)))
  have hmeet (P : S) : u = w ∧ P.val = point := by
    have hcells := (hcoords P).1
    obtain ⟨x, hx⟩ := hcells.1
    obtain ⟨y, hy⟩ := hcells.2.2
    rw [inv_one, flagTransport_one] at hx
    have he : flagTransport n (gh.2⁻¹, cellFlag (u.trans Fin.revPerm) x) = cellFlag w y := by
      rw [hx, hy]
    have hresult := upper_rev_upper_cell_meet hdegree a b x y gh.2 hf he
    rw [hx] at hresult
    exact hresult
  rw [← hcard]
  by_cases hsame : u = w
  · rw [ite_eq_left hsame]
    have hmembers : point ∈ S := by
      subst w
      have hpair := upper_rev_upper_coordinate_meet u a b gh.2 hf
      change point ∈ Set.range (cellFlag (R := ℂ) (u.trans Fin.revPerm)) ∧
        flagTransport n (gh.2⁻¹, point) ∈ Set.range (cellFlag (R := ℂ) u) at hpair
      obtain ⟨x, hx⟩ := hpair.1
      obtain ⟨y, hy⟩ := hpair.2
      change flagTransport n ((1 : Matrix.GeneralLinearGroup (Fin n) ℂ)⁻¹, point) ∈
          schubertSet (u.trans Fin.revPerm) ∧
        flagTransport n (gh.1⁻¹, point) ∈ schubertSet (v.trans Fin.revPerm) ∧
        flagTransport n (gh.2⁻¹, point) ∈ schubertSet u
      rw [inv_one, flagTransport_one, ← hx, hvrev, schubertSet_revPerm_eq_univ]
      refine ⟨cellFlag_mem_schubertSet _ _, Set.mem_univ _, ?_⟩
      rw [hx, ← hy]
      exact cellFlag_mem_schubertSet _ _
    let : Unique S :=
      { default := ⟨point, hmembers⟩
        uniq := fun P => Subtype.ext (hmeet P).2 }
    exact Nat.card_unique
  · rw [ite_eq_right hsame]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun P => hsame (hmeet P).1⟩)

/-- The Schubert coefficient with the identity as its second factor is the Kronecker delta.
The count comes from the unique equal-degree opposite-cell flag on the generic open. -/
theorem schubertCoefficient_identity {n : ℕ} (u w : Equiv.Perm (Fin n)) :
    schubertCoefficient u 1 w = if u = w then 1 else 0 := by
  by_cases hn : 2 ≤ n
  · by_cases hdegree : length u = length w
    · exact schubertCoefficient_id_of_equal_length hn u w hdegree
    · have hnot : length w ≠ length u + length (1 : Equiv.Perm (Fin n)) := by
        rw [show length (1 : Equiv.Perm (Fin n)) = 0 from length_refl n, Nat.add_zero]
        exact Ne.symm hdegree
      have hne : u ≠ w := fun hu => hdegree (congrArg length hu)
      rw [schubertCoefficient_of_not_balanced u 1 w hnot, ite_eq_right hne]
  · have huw : u = w := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      have hu := (u i).isLt
      have hw := (w i).isLt
      omega
    rw [schubertCoefficient_of_rank_le_one (by omega : n ≤ 1), ite_eq_left huw]

end SchubertIntersections
