import Complexitylib.Models.TuringMachine.Combinators.Internal.Window

/-! # Reachable configuration invariants for windowed deterministic rounds -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- A configuration invariant checked through each round holds at all reachable configurations.
The individual windows may have arbitrarily long duration. Each complete nonterminal round
must return to a specified next boundary and make at least one machine step. -/
theorem invariant_of_windowed_rounds {n : ℕ} (machine : TM n)
    (entry : ℕ → Cfg n machine.Q) (last : ℕ) (safe : Cfg n machine.Q → Prop)
    (hround : ∀ j < last, ∃ t, 0 < t ∧ machine.reachesIn t (entry j) (entry (j + 1)) ∧
      ∀ c u, u ≤ t → machine.reachesIn u (entry j) c → safe c)
    (hfinal : ∃ d t, machine.reachesIn t (entry last) d ∧ machine.halted d ∧
      ∀ c u, u ≤ t → machine.reachesIn u (entry last) c → safe c) :
    ∀ j ≤ last, ∀ c, machine.reaches (entry j) c → safe c := by
  have bounded : ∀ t : ℕ, ∀ j ≤ last, ∀ c, machine.reachesIn t (entry j) c → safe c := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro j hj c hrun
      rcases Nat.lt_or_ge j last with hjlt | hjge
      · obtain ⟨s, hs, hpath, hsafety⟩ := hround j hjlt
        by_cases hle : t ≤ s
        · exact hsafety c t hle hrun
        · exact ih (t - s) (by omega) (j + 1) (by omega) c
            (reachesIn_prefix machine hpath hrun (by omega))
      · have hj' : j = last := by omega
        subst j
        obtain ⟨d, s, htrace, hhalt, hsafety⟩ := hfinal
        exact hsafety c t (reachesIn_le_halt machine hrun htrace hhalt) hrun
  intro j hj c h
  obtain ⟨t, ht⟩ := machine.reaches_to_reachesIn h
  exact bounded t j hj c ht

end RelativizedClasses
