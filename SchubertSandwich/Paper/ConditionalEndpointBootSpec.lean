import SchubertSandwich.Paper.ConditionalEndpointProgram
import SchubertSandwich.Paper.ConditionalDecoder.TargetMachineScoreReadback

/-! # The compact boot packet for a valid chart and selected endpoint -/

namespace Sandwich

open Complexity Encodings Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- Only angular signs affect the admissible projection. -/
theorem TargetChart.normalizedSigns_projection {n : ℕ} (chart : TargetChart n)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    (slab : TargetSlab d[n]) (τ : ℝ) :
    slab.admissibleProjection chart.normalizedSigns (chart.normalizedSigns.map u v w bal) τ =
      slab.admissibleProjection chart (chart.map u v w bal) τ := by
  rw [chart.normalizedSigns_map u v w bal]
  rfl

/-- The input fields produce the exact rank, start, first-minimum pivot, and root parameters. -/
theorem endpointProgramBoot_spec {n L : ℕ} (hn : 2 ≤ n) (b : Polynomial ℕ) (geometry : ℕ)
    (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)) (start polynomial root : ℕ)
    (hs : start ≤ L) (request : DyadicBitRequest)
    (pivot : Fin d[n]) (hp : pivot ∈ (targetScoreOrder (fun i => (m i).val) start).head?) :
    let source := targetDecoderMachineWord n L
      (targetDecoderAdvice ![u, v, w] chart.normalizedSigns m []) []
    let context := pair source (pair start.bits pivot.val.bits)
    let factor := endpointMachineFactor b geometry source
    let width := endpointMachineWidth b source
    let precision := endpointMachinePrecision b source
    let metadata := pair context (pair factor.bits (pair width.bits (pair
      (pair precision.bits root.bits) request.code)))
    request.code.length ≤ endpointRequestLength precision (endpointMachineNumeratorWidth b
      geometry source) →
    endpointProgramBoot b geometry (encodeEndpointBit u v w chart m start polynomial root request) =
      true :: endpointPresenceFrame 0 (factor * factor) 0 polynomial metadata false := by
  intro base ctx factor width precision metadata short
  have hd : 2 ≤ d[n] := by nlinarith
  obtain ⟨j, hj, read⟩ := targetMachineScoreRead_spec hd ![u, v, w] chart.normalizedSigns m [] []
    start hs
  have same : j = pivot := by
    simp only [Option.mem_def] at hj hp
    exact Option.some.inj (hj.symm.trans hp)
  subst j
  obtain ⟨source, hstart, hpoly, hroot, hrequest⟩ := endpointMachineSource_spec hn u v w chart m
    start polynomial root request
  dsimp only [base, precision] at short
  simp only [endpointProgramBoot, source, hstart, hpoly, hroot, hrequest, read, pairFst_pair,
    ite_eq_right (not_lt_of_ge short)]
  rfl

/-- The compact input parser returns zero for an overlong signed position. -/
theorem endpointProgramBoot_reject {n L : ℕ} (hn : 2 ≤ n) (b : Polynomial ℕ) (geometry : ℕ)
    (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)) (start polynomial root : ℕ)
    (request : DyadicBitRequest) :
    let source := targetDecoderMachineWord n L
      (targetDecoderAdvice ![u, v, w] chart.normalizedSigns m []) []
    endpointRequestLength (endpointMachinePrecision b source) (endpointMachineNumeratorWidth b
      geometry source) <
      request.code.length →
    endpointProgramBoot b geometry (encodeEndpointBit u v w chart m start polynomial root request)
      = [false] := by
  intro base long
  obtain ⟨source, _, _, _, hrequest⟩ := endpointMachineSource_spec hn u v w chart m
    start polynomial root request
  dsimp only [base] at long
  simp only [endpointProgramBoot, source, hrequest, ite_eq_left long]

end Sandwich
