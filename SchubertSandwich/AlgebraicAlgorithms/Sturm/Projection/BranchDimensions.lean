import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Schedule

/-! # Shape calculations for the stages of a specialized Sturm query -/

namespace RelativizedClasses

private def sturmSameShape (S T : LayerSchedule) : Prop := S.width = T.width ∧ S.depth = T.depth

private theorem sturmSameShape.refl (S : LayerSchedule) : sturmSameShape S S := ⟨rfl, rfl⟩

private theorem sturmSameShape.source {S T : LayerSchedule} (h : sturmSameShape S T) :
    sturmSameShape (bitSource S.width) (bitSource T.width) := ⟨h.1, rfl⟩

private theorem sturmSameShape.route {S T U V : LayerSchedule} (hS : sturmSameShape S T)
    (hU : sturmSameShape U V) (r r' : ℕ → AddressedGate) :
    sturmSameShape (S.routeInto U r) (T.routeInto V r') := by
  change max S.width U.width = max T.width V.width ∧ S.depth + (1 + U.depth) = T.depth +
    (1 + V.depth)
  rw [hS.1, hS.2, hU.1, hU.2]
  exact ⟨rfl, rfl⟩

private theorem sturmSameShape.carried {S T U V : LayerSchedule} (hS : sturmSameShape S T)
    (hU : sturmSameShape U V) {extra other : ℕ} (h : extra = other) (r r' : ℕ → AddressedGate) :
    sturmSameShape (sturmCarryFrame S U extra r) (sturmCarryFrame T V other r') :=
  hS.route (⟨congrArg₂ (· + ·) hU.1 h, hU.2⟩ :
      sturmSameShape (U.carryAlong extra) (V.carryAlong other)) _ _

private theorem sturmSelection_shape {S T : LayerSchedule} (h : sturmSameShape S T) (p bits : ℕ)
    (a b c d a' b' c' d' : ℕ → ℕ) :
    sturmSameShape (sturmSelectionSchedule S p bits a b c d)
      (sturmSelectionSchedule T p bits a' b' c' d') := by
  let n := bits * 2 ^ p
  change max (max (max S.width (2 * n)) n) bits = max (max (max T.width (2 * n)) n) bits ∧
    S.depth + (1 + 0) + (1 + p) + (1 + 0) = T.depth + (1 + 0) + (1 + p) + (1 + 0)
  rw [h.1, h.2]
  exact ⟨rfl, rfl⟩

private theorem sturmProductDifference_shape {S T : LayerSchedule} (h : sturmSameShape S T)
    (q : ℕ) (E F : SturmEndpointRegisters) :
    sturmSameShape (sturmProductDifference S q E) (sturmProductDifference T q F) := by
  let P := sturmPrefixProducts q
  let V := sturmVariationDifference q
  have hFrame : sturmSameShape (sturmPrefixFrame S q E) (sturmPrefixFrame T q F) := by
    change max S.width (P.width + 2 ^ q) = max T.width (P.width + 2 ^ q) ∧
      S.depth + (1 + P.depth) = T.depth + (1 + P.depth)
    rw [h.1, h.2]
    exact ⟨rfl, rfl⟩
  exact hFrame.route (sturmSameShape.refl V) _ _

private theorem sturmGuardedEndpoint_shape {S T : LayerSchedule} (h : sturmSameShape S T)
    (q : ℕ) (E F : SturmEndpointRegisters) (l r l' r' : ℕ) :
    sturmSameShape (sturmGuardedEndpointWord S q E l r) (sturmGuardedEndpointWord T q F l' r') := by
  let P := sturmProductDifference (bitSource S.width) q E
  let Q := sturmProductDifference (bitSource T.width) q F
  have hP : sturmSameShape P Q := sturmProductDifference_shape h.source q E F
  have hFrame := h.carried hP (rfl : 1 = 1)
    (fun _ => AddressedGate.conj l r) (fun _ => AddressedGate.conj l' r')
  exact hFrame.route (sturmSameShape.refl (bitSource (2 ^ q))) _ _

/-- Degree choices and column addresses determine connections but leave the register shape fixed. -/
theorem SturmProjectionBranch.schedule_dimensions (B C : SturmProjectionBranch) (hq : B.q = C.q)
    (S : LayerSchedule) :
    (B.schedule S).width = (C.schedule S).width ∧ (B.schedule S).depth = (C.schedule S).depth := by
  have hD : sturmSameShape (B.degreeWorker S) (C.degreeWorker S) := by
    unfold degreeWorker sturmProjectionDegreeGuards
    exact (sturmSameShape.refl (bitSource S.width)).route (by
      rw [hq]; exact sturmSameShape.refl _) _ _
  have hDF : sturmSameShape (B.degreeFrame S) (C.degreeFrame S) :=
    (sturmSameShape.refl S).carried hD rfl _ _
  have hR : sturmSameShape (B.pivotWorker S) (C.pivotWorker S) := by
    unfold pivotWorker sturmProjectionPivotRanks
    exact hDF.source.route (by rw [hq]; exact sturmSameShape.refl _) _ _
  have hRF : sturmSameShape (B.pivotFrame S) (C.pivotFrame S) :=
    hDF.carried hR (by simp only [localWidth, hq]) _ _
  have hF : sturmSameShape (B.factorWorker S) (C.factorWorker S) := by
    unfold factorWorker sturmLocalGather
    rw [hq]
    exact sturmSelection_shape hRF.source _ _ _ _ _ _ _ _ _ _
  have hFF : sturmSameShape (B.factorFrame S) (C.factorFrame S) :=
    hRF.carried hF (by simp only [capacity, hq]) _ _
  have hM : sturmSameShape (B.metadataWorker S) (C.metadataWorker S) := by
    unfold metadataWorker sturmPivotMetadata
    rw [hq]
    exact sturmSelection_shape hFF.source _ _ _ _ _ _ _ _ _ _
  have hE : sturmSameShape (B.endpointFrame S) (C.endpointFrame S) :=
    hFF.carried hM (by simp only [capacity, hq]) _ _
  change sturmSameShape (B.schedule S) (C.schedule S)
  unfold schedule
  rw [hq]
  exact sturmGuardedEndpoint_shape hE _ _ _ _ _ _ _

end RelativizedClasses
