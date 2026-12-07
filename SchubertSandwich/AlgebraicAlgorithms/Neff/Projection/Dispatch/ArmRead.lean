import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Arm

/-! # Read a masked arm in the common prefix before parallel selection -/

namespace RelativizedClasses

/-- The two runtime degree numerals occupy the designated source words. -/
def NeffProjectionObservedDegrees (q : ℕ) (ports : NeffProjectionPorts) (read : ℕ → Bool)
    (degree normalized : ℕ) : Prop :=
  (∀ bit : Fin (2 ^ q), read (ports.degree + bit.val) = degree.testBit bit.val) ∧
    ∀ bit : Fin (2 ^ q), read (ports.normalized + bit.val) = normalized.testBit bit.val

/-- A legal matching arm gives its shortened padded prefix. Every other arm gives zero. -/
theorem neffProjectionGuardedArm_read {sourceWidth q cap degree normalized : ℕ}
    (arm : LayerSchedule) (ports : NeffProjectionPorts) (hLiteral : arm.literalCount = sourceWidth)
    (input : Fin sourceWidth → Bool) (actualDegree actualNormalized : ℕ)
    (hCap : cap < 2 ^ (2 ^ q)) (hDegree : actualDegree < 2 ^ (2 ^ q))
    (hNormalized : actualNormalized < 2 ^ (2 ^ q))
    (hObserved : NeffProjectionObservedDegrees q ports ((bitSource sourceWidth).contents input 0)
      actualDegree actualNormalized) (bit : Fin (neffProjectionDispatchOutputWidth q cap)) :
    let S := neffProjectionGuardedArm arm sourceWidth q cap degree normalized ports
    S.contents input S.depth bit.val =
      (decide (degree ≤ cap ∧ normalized ≤ cap ∧ actualDegree = degree ∧
        actualNormalized = normalized) &&
        if bit.val < arm.resultCount then
          arm.contents (fun i => input (Fin.cast hLiteral i)) arm.depth bit.val else false) := by
  intro S
  let T := bitSource sourceWidth
  let G := neffProjectionDegreeGuard q cap degree normalized
  let C := neffProjectionCarryDegrees arm sourceWidth q ports
  let M := neffProjectionApplyDegreeGuard arm sourceWidth q cap degree normalized ports
  let args := fun i : Fin arm.literalCount => input (Fin.cast hLiteral i)
  let degrees := fun i : Fin (2 * 2 ^ q) =>
    (neffProjectionDegreeRoute q ports i.val).eval (T.contents input 0)
  let data := fun i : Fin (neffProjectionDispatchOutputWidth q cap) =>
    if i.val < arm.resultCount then arm.contents args arm.depth i.val else false
  have hArgs : (fun i : Fin arm.literalCount => (AddressedGate.copy i.val).eval
      (T.contents input 0)) = args := by
    funext i
    change T.contents input 0 (Fin.cast hLiteral i).val = _
    exact bitSource_contents input (Fin.cast hLiteral i)
  have hC : C.contents input C.depth =
      (arm.carryAlong (2 * 2 ^ q)).contents (arm.carryInputs args degrees) arm.depth := by
    have h := LayerSchedule.routeCarryAlong_contents T arm (2 * 2 ^ q)
      AddressedGate.copy (neffProjectionDegreeRoute q ports) input
    change C.contents input C.depth = _ at h
    rw [hArgs] at h
    exact h
  have hDegrees : (fun i : Fin G.literalCount =>
      (AddressedGate.copy (arm.width + i.val)).eval (C.contents input C.depth)) = degrees := by
    funext i
    rw [AddressedGate.eval, hC, arm.carryAlong_retained args degrees le_rfl i]
  have hData : (fun i : Fin (neffProjectionDispatchOutputWidth q cap) =>
      (neffProjectionTruncateRoute arm i.val).eval (C.contents input C.depth)) = data := by
    funext i
    by_cases hi : i.val < arm.resultCount
    · rw [neffProjectionTruncateRoute, ite_eq_left hi, AddressedGate.eval, hC,
        arm.carryAlong_core args degrees (hi.trans_le arm.resultCount_le)]
      exact (ite_eq_left hi).symm
    · rw [neffProjectionTruncateRoute, ite_eq_right hi, AddressedGate.eval]
      exact (ite_eq_right hi).symm
  have hM : M.contents input M.depth =
      (G.carryAlong (neffProjectionDispatchOutputWidth q cap)).contents
        (G.carryInputs degrees data) G.depth := by
    have h := LayerSchedule.routeCarryAlong_contents C G (neffProjectionDispatchOutputWidth q cap)
      (fun i => .copy (arm.width + i)) (neffProjectionTruncateRoute arm) input
    change M.contents input M.depth = _ at h
    rw [hDegrees, hData] at h
    exact h
  have low (i : Fin (2 ^ q)) : (bitSource (2 * 2 ^ q)).contents degrees 0 i.val =
      actualDegree.testBit i.val := by
    let j : Fin (2 * 2 ^ q) := i.castLE (Nat.le_mul_of_pos_left _ (by decide))
    change (bitSource _).contents degrees 0 j.val = _
    rw [bitSource_contents _ j]
    change (neffProjectionDegreeRoute q ports i.val).eval (T.contents input 0) = _
    rw [neffProjectionDegreeRoute, ite_eq_left i.isLt, AddressedGate.eval]
    exact hObserved.1 i
  have high (i : Fin (2 ^ q)) : (bitSource (2 * 2 ^ q)).contents degrees 0 (2 ^ q + i.val) =
      actualNormalized.testBit i.val := by
    let j : Fin (2 * 2 ^ q) := ⟨2 ^ q + i.val, by
      rw [Nat.two_mul]
      exact Nat.add_lt_add_left i.isLt _⟩
    change (bitSource _).contents degrees 0 j.val = _
    rw [bitSource_contents _ j]
    change (neffProjectionDegreeRoute q ports (2 ^ q + i.val)).eval (T.contents input 0) = _
    rw [neffProjectionDegreeRoute, ite_eq_right (not_lt_of_ge (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left, AddressedGate.eval]
    exact hObserved.2 i
  let out := bitSource (neffProjectionDispatchOutputWidth q cap)
  let route := fun i : ℕ => AddressedGate.conj 0 (G.width + i)
  change (M.routeInto out route).contents input _ bit.val = _
  rw [LayerSchedule.routeInto_contents, bitSource_contents _ bit]
  change (M.contents input M.depth 0 && M.contents input M.depth (G.width + bit.val)) = _
  rw [hM, G.carryAlong_core degrees data ((Nat.zero_lt_succ 0).trans_le G.resultCount_le),
    G.carryAlong_retained degrees data le_rfl bit,
    neffProjectionDegreeGuard_read hCap hDegree hNormalized degrees low high]

end RelativizedClasses
