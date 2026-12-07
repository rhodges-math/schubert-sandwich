import SchubertSandwich.Paper.ConditionalTargetCounting
import SchubertSandwich.Paper.ConditionalTargetDecoding
import SchubertSandwich.Paper.ConditionalRankExtension
import SchubertSandwich.Paper.SATCountingMetric
import SchubertSandwich.Permanents.CircuitCookLevinReduction
import SchubertSandwich.Permanents.SharpPThreeCNF
import SchubertSandwich.RelativizedClasses.MetricComposition
import SchubertSandwich.RelativizedClasses.ZimandHardness

/-! # Selecting a regular target under exponential hardness -/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses CompactIncidence Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- The fixed-width binary address, read with the most significant bit first. -/
def targetAddress {ell : ℕ} (r : Fin (2 ^ ell)) : Fin ell → Bool :=
  fun i => r.val.testBit (ell - 1 - i.val)

/-- Closeness to an exceptional value for any one triple yields a small oracle circuit. -/
def TargetDecoderCircuit : Prop :=
  ∀ spaceComplete : Language, PSPACEComplete spaceComplete →
    ∃ (b : Polynomial ℕ) (C : ℕ),
      (∀ n ≥ 2, Nat.clog 2 (100 * n) + 4 ≤ b.eval n) ∧
      ∀ {n ell : ℕ}, 2 ≤ n → 0 < ell → ∀ a : Fin (2 ^ ell) → Bool,
        let t : Fin d[n] → ℝ := targetFromBits (b.eval n) a
        let τ := encodedTargetRadius (b.eval n) d[n] (2 ^ ell)
        (∃ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v),
          NearPolarExceptional u v w bal τ t) →
        ∃ c : OracleCircuit ell, c.size ≤ (n + ell) ^ C ∧
          ∀ r, c.eval spaceComplete (targetAddress r) = a r

/-- One polynomial-time selector gives a dyadic target in the box for every rank at least two.
Above the cutoff the target avoids every balanced triple's exceptional neighborhood. -/
def HasUniformRegularTargets : Prop :=
  ∃ (select : List Bool → List Bool) (cutoff : ℕ), select ∈ FP ∧
    ∀ n ≥ 2, ∃ p : TargetDyadicPair d[n],
      select (unaryList n) = p.code ∧ p.center ∈ targetBox n ∧ 0 < p.radius ∧ p.radius ≤ 1 ∧
      ∀ _ : cutoff ≤ n, ∀ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v),
        ¬ NearPolarExceptional u v w bal p.radius p.center

/-- Polynomial-time regular target selection under Zimand's circuit hardness hypothesis. -/
def ConditionalTargetSelection : Prop :=
  ZimandCircuit → HasUniformRegularTargets

/-- The exact decision and reduction conclusions of the conditional counting result. -/
def ZimandSchubertConclusion : Prop :=
  schubert ∈ SharpP ∧ MetricSharpPComplete schubert ∧
    ∃ query : List Bool → List Bool, query ∈ FP ∧
      ∀ code, Permanents.boundedCNFCount (query code) = schubert code

/-- The conditional counting theorem under Zimand's circuit hardness hypothesis. -/
def ZimandSchubert : Prop :=
  ZimandCircuit → ZimandSchubertConclusion

/-- Exact polynomial witness membership supplies the completeness and parsimonious conclusions. -/
theorem zimandSchubertConclusion_of_mem (h : schubert ∈ SharpP) : ZimandSchubertConclusion := by
  refine ⟨h, ⟨h, ?_⟩, Permanents.sharpP_parsimonious_circuitCNF h⟩
  intro f hf
  obtain ⟨q, hq, hthree⟩ := Permanents.sharpP_parsimonious_threeCNF hf
  have hc x : Permanents.threeCNFCount (q x) = f x := by
    obtain ⟨N, F, hcode, hv, hF, hcount⟩ := hthree x
    rw [hcode, Permanents.threeCNFCount_code N F hv hF, hcount]
  exact MetricReduces.trans ⟨MetricReduction.single q hq hc⟩ ⟨satCountingMetricReduction⟩

end Sandwich
