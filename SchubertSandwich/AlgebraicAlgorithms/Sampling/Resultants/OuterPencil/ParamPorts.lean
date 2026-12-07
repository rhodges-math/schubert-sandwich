import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.ParamLayout

/-! # Read the three terminal ports of the shared chart circuit -/

namespace RelativizedClasses

open PolynomialSystems

/-- The terminal chart, atom and parameter addresses read the corresponding ports. -/
theorem outerPencilChartWithParameter_ports (S : LayerSchedule)
    (q n b base degree sampleBits outer inner lift direction order width sideBase extra : ℕ)
    (input : Fin S.literalCount → Bool) :
    let C := outerPencilChartWithParameter S q n b base degree sampleBits
      outer inner lift direction order width sideBase extra
    let T := outerPencilParameterWorker q n b base degree sampleBits outer inner lift direction
      order width
    let U := outerPencilChartWorker q n b base degree sampleBits outer inner lift direction
      order width
    let port := projectedChartPort q (n + 1) (base ^ (b + 1)) base order width
    let count := (n + 1) * projectedChartPrefix q
    let args : Fin T.literalCount → Bool := fun i => S.contents input S.depth i.val
    (∀ wire : Fin count, C.contents input C.depth wire.val = U.contents args U.depth wire.val) ∧
    (∀ i : Fin extra, C.contents input C.depth (count + i.val) = S.contents input S.depth
      (sideBase + i.val)) ∧
    (∀ i : Fin (projectedChartPrefix q), C.contents input C.depth (count + extra + i.val) =
      T.contents args T.depth (port.width + i.val)) := by
  intro C T U port count args
  let saved (i : Fin extra) := S.contents input S.depth (sideBase + i.val)
  let hold (i : ℕ) := AddressedGate.copy (sideBase + i)
  let carry := S.routeInto (T.carryAlong extra) (T.carryRoute AddressedGate.copy hold)
  let gather := outerPencilParameterGather count T.width port.width extra
  have hRead (j : Fin (count + extra + projectedChartPrefix q)) :
      C.contents input C.depth j.val =
        (gather j.val).eval ((T.carryAlong extra).contents (T.carryInputs args saved) T.depth) := by
    change (carry.routeInto (bitSource _) gather).contents input _ j.val = _
    rw [LayerSchedule.routeInto_contents, bitSource_contents,
      LayerSchedule.routeCarryAlong_contents]
    rfl
  let raw := outerPencilResultantSchedule (bitSource (projectedChartPrefix q)) q (n + 1) b base
    degree sampleBits
  let grid := base ^ (n + 2 + (b + 2))
  let stride := (parallelDivisionSchedule q (integerGridDeterminantWidth grid sampleBits)).width
  have hBound : port.width + projectedChartPrefix q ≤ T.width := T.resultCount_le
  refine ⟨?_, ?_, ?_⟩
  · intro wire
    let j : Fin (count + extra + projectedChartPrefix q) :=
      wire.castLE ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have hj : j.val < count := wire.isLt
    change C.contents input C.depth j.val = _
    rw [hRead j]
    change (outerPencilParameterGather count T.width port.width extra j.val).eval _ = _
    rw [outerPencilParameterGather, ite_eq_left hj, AddressedGate.eval]
    have hw : j.val < T.width := (wire.isLt.trans_le port.resultCount_le).trans_le
      ((Nat.le_add_right port.width _).trans hBound)
    rw [T.carryAlong_core args saved hw]
    exact resultantChartParameterFrame_core raw q n b base outer inner lift direction stride
      order width args wire
  · intro i
    let j : Fin (count + extra + projectedChartPrefix q) :=
      ⟨count + i.val, (Nat.add_lt_add_left i.isLt count).trans_le (Nat.le_add_right _ _)⟩
    have hlo : ¬ j.val < count := Nat.not_lt.mpr (Nat.le_add_right count i.val)
    have hhi : j.val < count + extra := Nat.add_lt_add_left i.isLt count
    change C.contents input C.depth j.val = _
    rw [hRead j]
    change (outerPencilParameterGather count T.width port.width extra j.val).eval _ = _
    rw [outerPencilParameterGather, ite_eq_right hlo, ite_eq_left hhi, AddressedGate.eval]
    change (T.carryAlong extra).contents _ T.depth (T.width + (count + i.val - count)) = _
    rw [Nat.add_sub_cancel_left, T.carryAlong_retained args saved le_rfl i]
  · intro i
    let j : Fin (count + extra + projectedChartPrefix q) :=
      ⟨count + extra + i.val, Nat.add_lt_add_left i.isLt (count + extra)⟩
    have hlo : ¬ j.val < count := Nat.not_lt.mpr
      ((Nat.le_add_right count extra).trans (Nat.le_add_right (count + extra) i.val))
    have hhi : ¬ j.val < count + extra := Nat.not_lt.mpr (Nat.le_add_right (count + extra) i.val)
    change C.contents input C.depth j.val = _
    rw [hRead j]
    change (outerPencilParameterGather count T.width port.width extra j.val).eval _ = _
    rw [outerPencilParameterGather, ite_eq_right hlo, ite_eq_right hhi, AddressedGate.eval]
    change (T.carryAlong extra).contents _ T.depth (port.width + (count + extra + i.val -
      (count + extra))) = _
    rw [Nat.add_sub_cancel_left, T.carryAlong_core args saved ((Nat.add_lt_add_left i.isLt
      port.width).trans_le hBound)]

end RelativizedClasses
