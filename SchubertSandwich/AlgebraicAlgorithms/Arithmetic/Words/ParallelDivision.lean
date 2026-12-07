import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ParallelDivisionSelection

/-! # Exact signed division using one selected scale among parallel arms -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private abbrev divisionSelectionFrame (q width : ℕ) : LayerSchedule :=
  (divisionArmBank q width).routeInto ((balancedDisjunction q).replicate (2 ^ q))
    (divisionSelectionGate q width)

/-- The highest set divisor bit selects a single exact fixed-scale quotient. -/
abbrev parallelDivisionSchedule (q width : ℕ) : LayerSchedule :=
  (divisionSelectionFrame q width).routeInto (bitSource (2 ^ q))
    (fun i => .copy (i * 2 ^ q))

/-- Indexed bits of the circuit agree with Euclidean signed division for every
positive divisor and signed dividend within the stated input magnitude. -/
theorem parallelDivisionSchedule_eval {q width : ℕ}
    (hwidth : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (a b : ℤ) (hb : 0 < b) (hbwidth : b.natAbs ≤ 2 ^ width)
    (ha : |(a : ℝ)| ≤ (2 : ℝ) ^ width) (i : Fin (2 ^ q)) :
    (parallelDivisionSchedule q width).circuit.eval
      (carryInputs (modularBit (a : Word q)) (modularBit (b : Word q))) i =
      modularBit ((a / b : ℤ) : Word q) i := by
  let n := 2 ^ q
  let A := balancedDisjunction q
  let D := divisionArmBank q width
  let B := divisionSelectionFrame q width
  let args := carryInputs (modularBit (a : Word q)) (modularBit (b : Word q))
  let values : Fin n → Fin n → Bool := fun i j =>
    decide (j.val = b.natAbs.log2) && modularBit ((a / b : ℤ) : Word q) i
  rw [LayerSchedule.eval_eq_contents (parallelDivisionSchedule q width) args i]
  rw [B.routeInto_contents (bitSource n) (fun i => .copy (i * n)) args, bitSource_contents,
    AddressedGate.eval]
  change B.contents args B.depth (i.val * n) = _
  rw [D.routeInto_contents (A.replicate n) (divisionSelectionGate q width) args]
  have he : (fun w : Fin (n * n) => (divisionSelectionGate q width w.val).eval
      (D.contents args D.depth)) = A.packBlocks values := by
    funext w
    have hn : 0 < n := Nat.two_pow_pos q
    let j : Fin n := ⟨w.val / n, (Nat.div_lt_iff_lt_mul hn).mpr w.isLt⟩
    let k : Fin n := ⟨w.val % n, Nat.mod_lt _ hn⟩
    have haddr : j.val * n + k.val = w.val := by
      change w.val / n * n + w.val % n = w.val
      rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
    have h := divisionSelectionGate_eval hwidth a b hb hbwidth ha j k
    rw [haddr] at h
    change _ = if h : w.val % n < n then values j ⟨w.val % n, h⟩ else false
    rw [dite_eq_left k.isLt]
    exact h
  rw [he]
  let j : Fin n := ⟨0, Nat.two_pow_pos q⟩
  change (A.replicate n).contents (A.packBlocks values) A.depth (i.val * n + j.val) = _
  rw [A.replicate_contents values A.depth i j]
  change A.contents (values i) A.depth ((0 : Fin 1).val) = _
  rw [← A.eval_eq_contents (values i) (0 : Fin 1), balancedDisjunction_eval]
  have hbidx : b.natAbs.log2 < n := by
    have h := PolynomialSystems.geometricDivisionScale_le b hb width hbwidth
    unfold PolynomialSystems.geometricDivisionScale at h
    unfold fixedScaleDivisionCapacity at hwidth
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, values, Bool.and_eq_true]
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · intro h
    exact ⟨⟨b.natAbs.log2, hbidx⟩, by simp, h⟩

end RelativizedClasses
