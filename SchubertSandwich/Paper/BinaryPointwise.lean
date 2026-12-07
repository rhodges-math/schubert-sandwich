import SchubertSandwich.Paper.BitSampling
import SchubertSandwich.Paper.Pointwise

/-! # Pointwise bounds for binary seeds

Exact binary decoding transports the geometric pointwise inequalities and witness inclusion.
-/

namespace Sandwich

open CompactIncidence Schubert.FinPermutation CubeCovers
open scoped Classical

/-- Guarded event semantics give both bounds and set inclusion for every binary seed. -/
theorem binary_pointwise (n : ℕ) (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (s : ℕ)
    (coeffs : SourceIndex n s → RationalAffineData (coordinateDimension n))
    (hdata : ∀ index, (coeffs index).Approximates
      (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      (fun i => (sourceCenter n s index i : ℝ)) (targetMesh n s))
    (lower upper : List Bool → List Bool → Bool)
    (hLower : ∀ (seed : Fin (seedLength n s) → Bool)
        (bits : Fin (witnessLength n s) → Bool),
      lower (List.ofFn seed) (List.ofFn bits) = true ↔
        ∃ hslot : slotOfWitnessBits n s (List.ofFn bits) < coefficientCap n,
          (fun i => (targetCenter n s (targetIndexOfBits n s (List.ofFn seed)) i : ℝ)) ∈
            lowerEvent coeffs (sourceIndexOfBits n s (List.ofFn bits),
              ⟨slotOfWitnessBits n s (List.ofFn bits), hslot⟩))
    (hUpper : ∀ (seed : Fin (seedLength n s) → Bool)
        (bits : Fin (witnessLength n s) → Bool),
      upper (List.ofFn seed) (List.ofFn bits) = true ↔
        ∃ hslot : slotOfWitnessBits n s (List.ofFn bits) < coefficientCap n,
          (fun i => (targetCenter n s (targetIndexOfBits n s (List.ofFn seed)) i : ℝ)) ∈
            upperEvent coeffs (sourceIndexOfBits n s (List.ofFn bits),
              ⟨slotOfWitnessBits n s (List.ofFn bits), hslot⟩)) :
    let L := fun seed : Fin (seedLength n s) → Bool =>
      acceptedBits (lower (List.ofFn seed)) (witnessLength n s)
    let U := fun seed : Fin (seedLength n s) → Bool =>
      acceptedBits (upper (List.ofFn seed)) (witnessLength n s)
    let c := SchubertIntersections.schubertCoefficient u v w
    ∀ seed, L seed ⊆ U seed ∧ (L seed).card ≤ c ∧ c ≤ (U seed).card := by
  let L := fun seed : Fin (seedLength n s) → Bool =>
    acceptedBits (lower (List.ofFn seed)) (witnessLength n s)
  let U := fun seed : Fin (seedLength n s) → Bool =>
    acceptedBits (upper (List.ofFn seed)) (witnessLength n s)
  let c := SchubertIntersections.schubertCoefficient u v w
  let t := fun seed : Fin (seedLength n s) → Bool => fun i =>
    (targetCenter n s (targetIndexOfBits n s (List.ofFn seed)) i : ℝ)
  have hL (seed : Fin (seedLength n s) → Bool) :
      (L seed).card = (lowerWitnesses coeffs (t seed)).card := by
    exact card_acceptedBits_witness n s (lower (List.ofFn seed))
      (fun witness => t seed ∈ lowerEvent coeffs witness) (hLower seed)
  have hU (seed : Fin (seedLength n s) → Bool) :
      (U seed).card = (upperWitnesses coeffs (t seed)).card := by
    exact card_acceptedBits_witness n s (upper (List.ofFn seed))
      (fun witness => t seed ∈ upperEvent coeffs witness) (hUpper seed)
  have hincluded (seed : Fin (seedLength n s) → Bool) : L seed ⊆ U seed := by
    intro bits hbits
    obtain ⟨hslot, hevent⟩ := (hLower seed bits).mp
      ((mem_acceptedBits _ _ bits).mp hbits)
    apply (mem_acceptedBits _ _ bits).mpr
    exact (hUpper seed bits).mpr
      ⟨hslot, lowerEvent_subset_upperEvent coeffs _ hevent⟩
  have hbounds (seed : Fin (seedLength n s) → Bool) :
      (L seed).card ≤ c ∧ c ≤ (U seed).card := by
    rw [hL, hU]
    exact pointwise n hn u v w hb s coeffs hdata (t seed)
      (targetCenter_mem_targetBox (by omega : 0 < n) s _)
  exact fun seed => ⟨hincluded seed, hbounds seed⟩

end Sandwich
