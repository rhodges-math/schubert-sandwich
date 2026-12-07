import SchubertSandwich.Paper.SignedCoefficientTrace

/-! # Unique checkpoints for a coefficient path in a Schubert product -/

namespace Sandwich

open Schubert.FinPermutation SchubertPolynomial

/-- A legal monomial path has its full trace and the indicated last state. -/
theorem dividedTrace_exists_of_run {n B : ℕ} (letters : List (AdjacentPosition n))
    (choices : Fin letters.length → Fin B) (a : DividedPathState n) (output : DividedPathState n)
    (hr : runMonomialPath letters a.2 choices = some output) :
    ∃ trace, DividedTraceValid letters choices a trace ∧
      trace (Fin.last letters.length) = (a.1 ^^ output.1, output.2) := by
  have hf := dividedTrace_final letters choices a
  rw [hr, Option.map_some] at hf
  cases htrace : dividedTraceOfChoices letters choices a with
  | none => rw [htrace] at hf; contradiction
  | some trace =>
    rw [htrace, Option.map_some] at hf
    exact ⟨trace, (dividedTraceOfChoices_iff _ _ _ _).mp htrace, Option.some.inj hf⟩

/-- The checkpoint trace determines the option-valued monomial execution. -/
theorem dividedTrace_run_of_valid {n B : ℕ} (letters : List (AdjacentPosition n))
    (choices : Fin letters.length → Fin B) (a : DividedPathState n)
    (trace : Fin (letters.length + 1) → DividedPathState n)
    (h : DividedTraceValid letters choices a trace) :
    runMonomialPath letters a.2 choices =
      some (a.1 ^^ (trace (Fin.last letters.length)).1, (trace (Fin.last letters.length)).2) := by
  have hf := dividedTrace_final letters choices a
  rw [(dividedTraceOfChoices_iff _ _ _ _).mpr h, Option.map_some] at hf
  cases hr : runMonomialPath letters a.2 choices with
  | none => rw [hr] at hf; contradiction
  | some output =>
    rw [hr, Option.map_some] at hf
    have he := Option.some.inj hf
    rw [he]
    obtain ⟨sign, values⟩ := output
    cases a.1 <;> cases sign <;> rfl

/-- Two legal checkpoint traces with the same start and branch numbers coincide. -/
theorem dividedTrace_unique {n B : ℕ} {letters : List (AdjacentPosition n)}
    {choices : Fin letters.length → Fin B} {a : DividedPathState n}
    {t₁ t₂ : Fin (letters.length + 1) → DividedPathState n}
    (h₁ : DividedTraceValid letters choices a t₁) (h₂ : DividedTraceValid letters choices a t₂) :
    t₁ = t₂ :=
  Option.some.inj (((dividedTraceOfChoices_iff _ _ _ _).mpr h₁).symm.trans
    ((dividedTraceOfChoices_iff _ _ _ _).mpr h₂))

/-- The checkpoint storage for the two polynomial factors and the coefficient extraction. -/
abbrev ProductCheckpoints {n : ℕ} (u v w : Equiv.Perm (Fin n)) :=
  (Fin ((coefficientDDWord (u⁻¹ * Fin.revPerm)).length + 1) → DividedPathState n) ×
  (Fin ((coefficientDDWord (v⁻¹ * Fin.revPerm)).length + 1) → DividedPathState n) ×
  (Fin ((coefficientDDWord w).length + 1) → DividedPathState n)

/-- The common staircase exponent vector of the two initial polynomial factors. -/
def dividedStaircase (n : ℕ) : DividedPathState n := (false, fun i => n - 1 - i.val)

/-- Multiplying two monomials adds their exponents and multiplies their signs. -/
def dividedProductState {n : ℕ} (a b : DividedPathState n) : DividedPathState n :=
  (a.1 ^^ b.1, a.2 + b.2)

/-- Initial, transition and final conditions for the three coefficient paths. -/
def ProductCheckpointsValid {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (choices : StructurePathChoices u v w) (trace : ProductCheckpoints u v w)
    (negative : Bool) : Prop :=
  let U := coefficientDDWord (u⁻¹ * Fin.revPerm)
  let V := coefficientDDWord (v⁻¹ * Fin.revPerm)
  let W := coefficientDDWord w
  DividedTraceValid U choices.1 (dividedStaircase n) trace.1 ∧
    DividedTraceValid V choices.2.1 (dividedStaircase n) trace.2.1 ∧
    DividedTraceValid W choices.2.2
      (dividedProductState (trace.1 (Fin.last U.length)) (trace.2.1 (Fin.last V.length)))
      trace.2.2 ∧
    trace.2.2 (Fin.last W.length) = (negative, 0)

/-- The three traces are uniquely determined by the branch choices and initial staircase. -/
theorem productCheckpoints_unique {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    {choices : StructurePathChoices u v w} {negative : Bool} {t q : ProductCheckpoints u v w}
    (ht : ProductCheckpointsValid u v w choices t negative)
    (hq : ProductCheckpointsValid u v w choices q negative) : t = q := by
  have h₀ : t.1 = q.1 := dividedTrace_unique ht.1 hq.1
  have h₁ : t.2.1 = q.2.1 := dividedTrace_unique ht.2.1 hq.2.1
  have h₂ := ht.2.2.1
  rw [h₀, h₁] at h₂
  exact Prod.ext h₀ (Prod.ext h₁ (dividedTrace_unique h₂ hq.2.2.1))

private theorem pathResult_eq_some {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (choices : StructurePathChoices u v w) (negative : Bool) :
    structurePathResult u v w choices = some (negative, 0) ↔
      ∃ first second last : DividedPathState n,
        runMonomialPath (coefficientDDWord (u⁻¹ * Fin.revPerm)) (dividedStaircase n).2 choices.1 =
          some first ∧
        runMonomialPath (coefficientDDWord (v⁻¹ * Fin.revPerm)) (dividedStaircase n).2 choices.2.1 =
          some second ∧
        runMonomialPath (coefficientDDWord w) (first.2 + second.2) choices.2.2 = some last ∧
        ((dividedProductState first second).1 ^^ last.1) = negative ∧ last.2 = 0 := by
  let U := runMonomialPath (coefficientDDWord (u⁻¹ * Fin.revPerm))
    (dividedStaircase n).2 choices.1
  let V := runMonomialPath (coefficientDDWord (v⁻¹ * Fin.revPerm))
    (dividedStaircase n).2 choices.2.1
  let W (x y : DividedPathState n) := runMonomialPath (coefficientDDWord w) (x.2 + y.2) choices.2.2
  change (U.bind fun x => V.bind fun y => (W x y).bind fun z =>
    some ((dividedProductState x y).1 ^^ z.1, z.2)) = some (negative, 0) ↔ _
  change _ ↔ ∃ first second last, U = some first ∧ V = some second ∧ W first second = some last ∧ _
  cases hU : U with
  | none => simp
  | some first =>
    cases hV : V with
    | none => simp
    | some second =>
      cases hW : W first second with
      | none => simp [hW]
      | some last =>
        simp [hW]
        obtain ⟨sign, values⟩ := last
        cases sign <;> cases negative <;> cases (dividedProductState first second).1 <;> simp

/-- A signed constant path has precisely one triple of valid checkpoint traces. -/
theorem productCheckpoints_existsUnique {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (choices : StructurePathChoices u v w) (negative : Bool) :
    structurePathResult u v w choices = some (negative, 0) ↔
      ∃! t : ProductCheckpoints u v w, ProductCheckpointsValid u v w choices t negative := by
  rw [pathResult_eq_some]
  constructor
  · rintro ⟨first, second, last, hfirst, hsecond, hlast, hsign, hterms⟩
    obtain ⟨t₀, ht₀, hfinal₀⟩ := dividedTrace_exists_of_run _ _ (dividedStaircase n) _ hfirst
    obtain ⟨t₁, ht₁, hfinal₁⟩ := dividedTrace_exists_of_run _ _ (dividedStaircase n) _ hsecond
    have h₀ : t₀ (Fin.last (coefficientDDWord (u⁻¹ * Fin.revPerm)).length) = first := by
      simpa only [dividedStaircase, Bool.false_xor, Prod.eta] using hfinal₀
    have h₁ : t₁ (Fin.last (coefficientDDWord (v⁻¹ * Fin.revPerm)).length) = second := by
      simpa only [dividedStaircase, Bool.false_xor, Prod.eta] using hfinal₁
    obtain ⟨t₂, ht₂, hfinal₂⟩ :=
      dividedTrace_exists_of_run _ _ (dividedProductState first second) _ hlast
    have h₂ : t₂ (Fin.last (coefficientDDWord w).length) = (negative, 0) := by
      rw [hfinal₂, hsign, hterms]
    have ht : ProductCheckpointsValid u v w choices (t₀, t₁, t₂) negative :=
      ⟨ht₀, ht₁, by simpa only [h₀, h₁] using ht₂, h₂⟩
    exact ⟨(t₀, t₁, t₂), ht, fun _ hq => productCheckpoints_unique hq ht⟩
  · rintro ⟨⟨t₀, t₁, t₂⟩, ⟨ht₀, ht₁, ht₂, hlast⟩, _⟩
    let first := t₀ (Fin.last (coefficientDDWord (u⁻¹ * Fin.revPerm)).length)
    let second := t₁ (Fin.last (coefficientDDWord (v⁻¹ * Fin.revPerm)).length)
    let product := dividedProductState first second
    refine ⟨first, second, (product.1 ^^ negative, 0), ?_, ?_, ?_, ?_, rfl⟩
    · simpa only [dividedStaircase, Bool.false_xor, Prod.eta]
        using dividedTrace_run_of_valid _ _ _ _ ht₀
    · simpa only [dividedStaircase, Bool.false_xor, Prod.eta]
        using dividedTrace_run_of_valid _ _ _ _ ht₁
    · have he := dividedTrace_run_of_valid _ _ _ _ ht₂
      rw [hlast] at he
      exact he
    · cases product.1 <;> cases negative <;> rfl

/-- The two factors stay within rank and their product certificates within twice rank. -/
theorem productCheckpoints_bounds {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (choices : StructurePathChoices u v w) (trace : ProductCheckpoints u v w)
    (negative : Bool) (h : ProductCheckpointsValid u v w choices trace negative) :
    (∀ j i, (trace.1 j).2 i ≤ n) ∧
    (∀ j i, (trace.2.1 j).2 i ≤ n) ∧
    (∀ j i, (trace.2.2 j).2 i ≤ 2 * n) := by
  have hs (i : Fin n) : (dividedStaircase n).2 i ≤ n := by
    exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hu := dividedTrace_exponents_le _ _ _ _ h.1 hs
  have hv := dividedTrace_exponents_le _ _ _ _ h.2.1 hs
  refine ⟨hu, hv, dividedTrace_exponents_le _ _ _ _ h.2.2.1 (fun i => ?_)⟩
  have h₀ := hu (Fin.last _) i
  have h₁ := hv (Fin.last _) i
  change (trace.1 (Fin.last _)).2 i + (trace.2.1 (Fin.last _)).2 i ≤ 2 * n
  omega

end Sandwich
