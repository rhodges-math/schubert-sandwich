import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.ClockedSetup
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.Capacity
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.EmitParkedRegister

/-! # A binary public shape with an internal unary geometry clock -/

namespace RelativizedClasses

open Complexity Complexity.TM

private theorem PaddedDirectoryMachines.Budget.mono {family : List Bool → LayerSchedule}
    {h : LayerDirectory family} {p : ℕ} {m : PaddedDirectoryMachines h p}
    {shape : List Bool} {a b : ℕ} (fits : m.Budget shape a) (grow : a ≤ b) :
    m.Budget shape b := by
  have enlarge (field : ArithmeticFieldSpec) (word : List Bool) (ok : field.cost word a) :
      field.cost word b := ⟨ok.1.trans grow, ok.2.1.trans grow, fun e => (ok.2.2 e).trans grow⟩
  exact ⟨fun i => enlarge _ _ (fits.fieldTime i), enlarge _ _ fits.exponent,
    fits.dimensions.trans grow, fits.parser.trans grow, fun n hn => (fits.flagTime n hn).trans grow,
    fun n hn => ⟨(fits.originalTime n hn).1.trans grow, (fits.originalTime n hn).2.trans grow⟩⟩

private theorem clockedDirectoryShape_lengths (geometry : List Bool → ℕ) (raw : List Bool) :
    raw.length ≤ (clockedDirectoryShape geometry raw).length ∧
      geometry raw ≤ (clockedDirectoryShape geometry raw).length := by
  simp only [clockedDirectoryShape, pair_length, List.length_replicate]
  omega

private theorem internalAddress_le_double {family : List Bool → LayerSchedule}
    (geometry : List Bool → ℕ) (p : ℕ) (raw : List Bool) :
    let internal := clockedDirectoryShape geometry raw
    let padded := (directoryPaddedSchedule family p internal).circuit
    padded.addressSpace internal.length ≤ 2 * padded.addressSpace raw.length := by
  intro internal padded
  let base := directoryPaddingBase family internal
  let exponent := base ^ (p + 1)
  have small : internal.length ≤ base := by
    unfold base directoryPaddingBase ParallelBitCircuit.addressSpace
    omega
  have base_lt : 0 < base := directoryPaddingBase_pos family internal
  have grown : base ≤ exponent := by
    unfold exponent
    rw [pow_succ']
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos base_lt)
  have width : padded.width = 2 ^ exponent := rfl
  have binary : padded.width.bits = List.replicate exponent false ++ [true] := by
    rw [width]
    simpa using bits_mul_radix 1 exponent (by decide)
  have size : padded.width.size = exponent + 1 := by
    rw [← Nat.size_eq_bits_len, binary, List.length_append, List.length_replicate,
      List.length_singleton]
  unfold ParallelBitCircuit.addressSpace
  omega

/-- The padded width also pays for a compact binary geometry calculation and its unary expansion.
The directory's observed shape input remains the original binary word. -/
theorem LayerDirectory.logSpaceUniform_padding_clock {family : List Bool → LayerSchedule}
    (h : LayerDirectory family) {geometry : List Bool → ℕ} (hg : DirectoryNat geometry) :
    ∃ power : ℕ, LogSpaceUniform (fun raw =>
      (directoryPaddedSchedule family power (clockedDirectoryShape geometry raw)).circuit) := by
  let clock := registerTransform hg
  obtain ⟨coefficient, degree, _, timeBound⟩ := registerPolynomial_bound clock.timeBound 1
  obtain ⟨power, inner, constant, enough, _, budget⟩ :=
    paddedDirectoryMachines_exists_room h degree
  let machine : ClockedDirectoryMachines h power geometry := ⟨inner, clock⟩
  let allowance := constant + 2 * coefficient + 212
  refine ⟨power, machine.count, seqTM machine.setup machine.response, 2 * (4 * allowance + 8),
    by omega, fun raw query => ?_⟩
  let internal := clockedDirectoryShape geometry raw
  let space := paddedDirectorySpace family power internal
  let base := directoryPaddingBase family internal
  let data := paddedQueryFields query
  let packet := pair raw (directoryQueryWord data)
  let cap := allowance * space
  have basePos : 0 < base := directoryPaddingBase_pos family internal
  have spacePos : 0 < space := by
    unfold space paddedDirectorySpace ParallelBitCircuit.addressSpace
    omega
  have exponent := directoryPaddingPower_le_space family power internal
  change base ^ (power + 1) + 1 ≤ space at exponent
  have baseSpace : base + 1 ≤ space := by
    have enlarge : base ≤ base ^ (power + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos basePos)
    omega
  have rawInternal := clockedDirectoryShape_lengths geometry raw
  have intern : internal.length ≤ base := by
    unfold base directoryPaddingBase ParallelBitCircuit.addressSpace
    omega
  have rawBase : raw.length ≤ base := rawInternal.1.trans intern
  have geomBase : geometry raw ≤ base := rawInternal.2.trans intern
  have writer := timeBound base basePos raw.length (by omega)
  have time : clock.timeBound.eval raw.length ≤ coefficient * space :=
    writer.trans (Nat.mul_le_mul_left coefficient
      ((Nat.pow_le_pow_right basePos (show degree ≤ power + 1 by omega)).trans (by omega)))
  have innerFits := (budget internal).mono (Nat.mul_le_mul_right _ (show constant ≤ allowance by
    unfold allowance
    omega))
  have room (n : ℕ) (small : n ≤ allowance) : n * space ≤ cap := Nat.mul_le_mul_right _ small
  have computeRoom := room (coefficient + 1) (by unfold allowance; omega)
  rw [Nat.add_mul, Nat.one_mul] at computeRoom
  have simpleRoom := room 20 (by unfold allowance; omega)
  have geometryBits : (geometry raw).bits.length ≤ geometry raw := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have geometryCost : machine.GeometryBudget raw cap := by
    have writerFits : 1 + clock.timeBound.eval raw.length ≤ cap := by omega
    refine ⟨by omega, writerFits, by omega, ?_⟩
    simp only [pairInputWorkTime, List.length_replicate]
    omega
  have options : directoryQueryWord data = query.code := paddedQueryFields_code query
  have packetFits : packet.length + 1 ≤ 6 * space := by
    have short := query.packet_length_le raw
    have shapeSize : (directoryPaddedSchedule family power internal).circuit.addressSpace
      raw.length ≤
        space := by
      let circ := (directoryPaddedSchedule family power internal).circuit
      change circ.addressSpace raw.length ≤ circ.addressSpace internal.length
      exact Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_left rawInternal.1 1) circ.depth.size) circ.width.size
    simpa only [packet, options] using short.trans (Nat.mul_le_mul_left 6 shapeSize)
  have parser : 32 * (packet.length + 1) ≤ cap := by
    refine (Nat.mul_le_mul_left 32 packetFits).trans ?_
    rw [← Nat.mul_assoc]
    exact innerFits.parser
  obtain ⟨entry, setup, ready, prepared⟩ :=
    machine.setup_between raw data cap parser geometryCost innerFits.fieldTime
  obtain ⟨finish, run, wrote⟩ := machine.reply raw query entry ready prepared innerFits
  have complete :=
    transcribesAfterSetup machine.setup machine.response packet query.answer
      (by omega : 1 ≤ 4 * cap + 8) ready.parked (setup.mono (by omega)) run wrote
  have fine : 4 * cap + 8 ≤ (4 * allowance + 8) * space := by
    rw [Nat.add_mul, Nat.mul_assoc]
    have extra := Nat.le_mul_of_pos_right 8 spacePos
    unfold cap
    omega
  have linear := Nat.mul_le_mul_left (4 * allowance + 8)
    (internalAddress_le_double (family := family) geometry power raw)
  rw [← Nat.mul_assoc, Nat.mul_comm (4 * allowance + 8) 2] at linear
  simpa only [packet, options] using complete.mono (fine.trans linear)

end RelativizedClasses
