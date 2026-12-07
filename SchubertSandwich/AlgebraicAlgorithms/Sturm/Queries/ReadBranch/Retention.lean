import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Guards

/-! # The six branch side bits retain their literal guard and leading-sign values -/

namespace RelativizedClasses

open PolynomialSystems

namespace SturmProjectionBranch

private theorem endpointTrailing_read (B : SturmProjectionBranch) (S : LayerSchedule)
    (input : Fin S.literalCount → Bool) (j : Fin 6) :
    let E := B.endpointFrame S
    let P := B.pivotFrame S
    let M := B.metadataWorker S
    let R := B.pivotWorker S
    E.contents input E.depth (M.width + (2 * B.capacity + j.val)) =
      P.contents input P.depth (R.width + (B.localWidth + j.val)) := by
  intro E P M R
  let F := B.factorFrame S
  let W := B.factorWorker S
  let k : Fin (2 * B.capacity + 6) := ⟨2 * B.capacity + j.val, Nat.add_lt_add_left j.isLt _⟩
  let t : Fin (B.capacity * B.capacity + 6) := ⟨B.capacity * B.capacity + j.val,
    Nat.add_lt_add_left j.isLt _⟩
  have hE := sturmCarryFrame_retained F M (2 * B.capacity + 6) (B.metadataRetained S) input k
  have hF := sturmCarryFrame_retained P W (B.capacity * B.capacity + 6) (B.factorRetained S) input t
  change E.contents input E.depth (M.width + k.val) = _ at hE
  change F.contents input F.depth (W.width + t.val) = _ at hF
  have hK : ¬ k.val < 2 * B.capacity := by dsimp only [k]; omega
  have hT : ¬ t.val < B.capacity * B.capacity := by dsimp only [t]; omega
  rw [metadataRetained, ite_eq_right hK, AddressedGate.eval] at hE
  rw [factorRetained, ite_eq_right hT, AddressedGate.eval] at hF
  have hm : k.val - 2 * B.capacity = j.val := Nat.add_sub_cancel_left _ _
  have ht : t.val - B.capacity * B.capacity = j.val := Nat.add_sub_cancel_left _ _
  rw [hm, Nat.add_assoc] at hE
  rw [ht, Nat.add_assoc] at hF
  exact hE.trans hF

/-- The final two side bits are the original coefficient-degree guards. -/
theorem endpointGuard_read (B : SturmProjectionBranch) (S : LayerSchedule)
    (input : Fin S.literalCount → Bool) (side : Bool) :
    let E := B.endpointFrame S
    let D := B.degreeFrame S
    E.contents input E.depth (B.endpointGuard S side) =
      D.contents input D.depth (B.guardAddress side) := by
  intro E D
  let j : Fin 6 := if side then 5 else 4
  have hAddr : B.endpointGuard S side = (B.metadataWorker S).width + (2 * B.capacity + j.val) := by
    cases side <;> rfl
  rw [hAddr]
  refine (endpointTrailing_read B S input j).trans ?_
  let i : Fin (B.localWidth + 6) := ⟨B.localWidth + j.val, Nat.add_lt_add_left j.isLt _⟩
  have hRead := sturmCarryFrame_retained D (B.pivotWorker S) (B.localWidth + 6) (B.pivotRetained
    S) input i
  have hj : 4 ≤ j.val := by cases side <;> decide
  have h0 : ¬ i.val < B.localWidth := by dsimp only [i]; omega
  have h1 : ¬ i.val < B.localWidth + 4 := by dsimp only [i]; omega
  rw [pivotRetained, ite_eq_right h0, ite_eq_right h1, AddressedGate.eval] at hRead
  have hs : decide (i.val = B.localWidth + 5) = side := by
    cases side <;> simp [i, j]
  rw [hs] at hRead
  exact hRead

/-- The parity-prefix circuit reads both original leading coefficient signs. -/
theorem endpointLeading_read {R : Type*} [CommRing R] (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (B : SturmProjectionBranch) (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (h : SturmEndpointSignReads f a b B.leftDegree B.rightDegree B.capacity B.columns
      (S.contents input S.depth) B.base) (side bit : Fin 2) :
    let E := B.endpointFrame S
    E.contents input E.depth ((B.endpointRegisters S).initial (side.val * 2 + bit.val)) =
      sturmSignBit (if side.val = 0 then SignType.sign (f (a.coefficientSign B.leftDegree))
        else SignType.sign (f (b.coefficientSign B.rightDegree))) bit := by
  intro E
  let j : Fin 6 := ⟨side.val * 2 + bit.val, (block_address_lt side bit).trans_le (by decide)⟩
  refine (endpointTrailing_read B S input j).trans ?_
  let D := B.degreeFrame S
  let i : Fin (B.localWidth + 6) := ⟨B.localWidth + j.val, Nat.add_lt_add_left j.isLt _⟩
  have he := sturmCarryFrame_retained D (B.pivotWorker S) (B.localWidth + 6) (B.pivotRetained
    S) input i
  have h0 : ¬ i.val < B.localWidth := by dsimp only [i]; omega
  have h1 : i.val < B.localWidth + 4 := Nat.add_lt_add_left (block_address_lt side bit) _
  rw [pivotRetained, ite_eq_right h0, ite_eq_left h1,
    show i.val - B.localWidth = side.val * 2 + bit.val from Nat.add_sub_cancel_left _ _] at he
  exact he.trans (sturmProjectionLeadingRoute_read f a b B.columns _
    (B.degreeFrame_signs f a b S input h) side bit)

end SturmProjectionBranch

end RelativizedClasses
