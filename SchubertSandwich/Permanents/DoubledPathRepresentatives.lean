import SchubertSandwich.Permanents.DoubledPathGrouping

/-! # Representatives of grouped doubled-path orientations

Counts zero, one and two have representatives (false,false), (false,true), and (true,true).
Every expanded group has the same indegrees as the representative with its exterior directions.
-/

noncomputable section

namespace Permanents

open scoped Classical

/-- A fixed labelled pair realizing each possible forward count. -/
def forwardPairRepresentative (count : Fin 3) : ForwardPair count.val :=
  ⟨(decide (2 ≤ count.val), decide (1 ≤ count.val)), by
    fin_cases count <;> decide⟩

/-- Repeat the fixed pair on every segment and keep the specified exterior directions. -/
def doubledPathRepresentativeData {P O : Type*} (segments : ℕ) (counts : P → Fin 3)
    (outside : O → Bool) : DoubledPathData P O segments :=
  ⟨counts, (fun pair _ => forwardPairRepresentative (counts pair)), outside⟩

/-- The original graph directions of the fixed representative in a count group. -/
def doubledPathRepresentative {P O : Type*} (segments : ℕ) (counts : P → Fin 3)
    (outside : O → Bool) : DoubledEdges P O segments → Bool :=
  doubledPathDataDirections (doubledPathRepresentativeData segments counts outside)

/-- Each expanded labelled group and its fixed representative have equal indegrees. -/
theorem doubledPathRepresentative_indegree {P O V : Type*} [Fintype P] [Fintype O]
    [DecidableEq V] (segments : ℕ) (endpoints : DoubledEdges P O segments → V × V)
    (hparallel : ∀ pair segment,
      endpoints (.inl ((pair, segment), false)) = endpoints (.inl ((pair, segment), true)))
    (data : DoubledPathData P O segments) (vertex : V) :
    orientationIndegree endpoints (doubledPathDataDirections data) vertex =
      orientationIndegree endpoints
        (doubledPathRepresentative segments data.1 data.2.2) vertex := by
  apply orientationIndegree_parallel_eq endpoints
    (fun pair => hparallel pair.1 pair.2)
  · rintro ⟨pair, segment⟩
    change forwardCount (data.2.1 pair segment).val =
      forwardCount (forwardPairRepresentative (data.1 pair)).val
    rw [(data.2.1 pair segment).property, (forwardPairRepresentative (data.1 pair)).property]
  · intro edge
    rfl

end Permanents
