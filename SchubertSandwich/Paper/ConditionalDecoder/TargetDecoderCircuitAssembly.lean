import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.TranscriberOracleSize
import SchubertSandwich.Paper.ConditionalTargetSelection

/-! # Hardwire the advice of a single polynomial-space indexed evaluator -/

namespace Sandwich

open Complexity RelativizedClasses Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- The fixed reduced predicate gives the uniform oracle-circuit exponent once the indexed
decoder and its advice-length bound have been proved. -/
theorem targetDecoderCircuit_of_pspaceReadout {source : Language} (hspace : source ∈ PSPACE)
    (b : Polynomial ℕ) (degree : ℕ) (hrank : ∀ n ≥ 2, Nat.clog 2 (100 * n) + 4 ≤ b.eval n)
    (readout : ∀ {n ell : ℕ}, 2 ≤ n → 0 < ell → ∀ a : Fin (2 ^ ell) → Bool,
      let target : Fin d[n] → ℝ := targetFromBits (b.eval n) a
      let τ := encodedTargetRadius (b.eval n) d[n] (2 ^ ell)
      (∃ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v),
        NearPolarExceptional u v w bal τ target) →
      ∃ fixed : List Bool, fixed.length + ell ≤ (n + ell) ^ degree ∧
        ∀ r : Fin (2 ^ ell), fixed ++ List.ofFn (targetAddress r) ∈ source ↔ a r = true) :
    TargetDecoderCircuit := by
  intro Q hQ
  obtain ⟨exponent, hC⟩ := exists_pspace_queryOracleCircuit hspace hQ degree
  refine ⟨b, exponent, hrank, ?_⟩
  intro n ell hn hEll a
  dsimp only
  intro hnear
  obtain ⟨fixed, hlength, hread⟩ := readout hn hEll a hnear
  obtain ⟨circuit, hsize, hquery⟩ := hC fixed ell (n + ell) (by omega) hlength
  refine ⟨circuit, hsize, fun r => ?_⟩
  exact Bool.eq_iff_iff.mpr ((hquery (targetAddress r)).trans (hread r))

end Sandwich
