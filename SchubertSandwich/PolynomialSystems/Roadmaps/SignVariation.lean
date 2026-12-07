import Mathlib.Data.List.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Induction

/-! # Sign variation with zero entries omitted -/

namespace PolynomialSystems

private def signChangesFrom (first : Bool) : List Bool → ℕ
  | [] => 0
  | next :: tail => (if first = next then 0 else 1) + signChangesFrom next tail

private def signChanges : List Bool → ℕ
  | [] => 0
  | first :: tail => signChangesFrom first tail

/-- Number of adjacent changes among the nonzero signs.
The option stores zero as none and a positive or negative sign as true or false. -/
def signVariation (signs : List (Option Bool)) : ℕ :=
  signChanges (signs.filterMap id)

/-- A single signed entry gives no variation. -/
@[simp] theorem signVariation_singleton (entry : Option Bool) : signVariation [entry] = 0 := by
  cases entry <;> rfl

private theorem signChangesFrom_between_opposites (first : Bool) (middle : Option Bool)
    (tail : List Bool) :
    signChangesFrom first (middle.toList ++ (!first) :: tail) =
      1 + signChangesFrom (!first) tail := by
  cases middle with
  | none => cases first <;> simp [signChangesFrom]
  | some b => cases first <;> cases b <;> simp [signChangesFrom]

private theorem signChangesFrom_replace_middle (head : Bool) (before : List Bool)
    (left : Bool) (a b : Option Bool) (tail : List Bool) :
    signChangesFrom head (before ++ (left :: (a.toList ++ (!left) :: tail))) =
      signChangesFrom head (before ++ (left :: (b.toList ++ (!left) :: tail))) := by
  induction before generalizing head with
  | nil =>
    simp only [List.nil_append, signChangesFrom]
    rw [signChangesFrom_between_opposites, signChangesFrom_between_opposites]
  | cons first rest ih =>
    simp only [List.cons_append, signChangesFrom, ih]

private theorem signChanges_replace_middle (before : List Bool) (left : Bool)
    (a b : Option Bool) (tail : List Bool) :
    signChanges (before ++ (left :: (a.toList ++ (!left) :: tail))) =
      signChanges (before ++ (left :: (b.toList ++ (!left) :: tail))) := by
  cases before with
  | nil =>
    simp only [List.nil_append, signChanges]
    rw [signChangesFrom_between_opposites, signChangesFrom_between_opposites]
  | cons head rest =>
    simp only [List.cons_append, signChanges]
    exact signChangesFrom_replace_middle head rest left a b tail

/-- A sign entry between opposite nonzero neighbors contributes a fixed variation. -/
theorem signVariation_replace_middle (before tail : List (Option Bool)) (left : Bool)
    (a b : Option Bool) :
    signVariation (before ++ some left :: a :: some (!left) :: tail) =
      signVariation (before ++ some left :: b :: some (!left) :: tail) := by
  have h (x : Option Bool) :
      (some left :: x :: some (!left) :: tail).filterMap id =
        left :: (x.toList ++ (!left) :: tail.filterMap id) := by
    cases x <;> rfl
  simp only [signVariation, List.filterMap_append, h]
  exact signChanges_replace_middle (before.filterMap id) left a b (tail.filterMap id)

private theorem signChangesFrom_map_not (first : Bool) (tail : List Bool) :
    signChangesFrom (!first) (tail.map Bool.not) = signChangesFrom first tail := by
  induction tail generalizing first <;> simp [signChangesFrom, *]

private theorem signChanges_map_not (signs : List Bool) :
    signChanges (signs.map Bool.not) = signChanges signs := by
  cases signs <;> simp [signChanges, signChangesFrom_map_not]

/-- Multiplying all signs by minus one preserves the variation, including at zero entries. -/
theorem signVariation_map_not (signs : List (Option Bool)) :
    signVariation (signs.map (Option.map Bool.not)) = signVariation signs := by
  have he : (signs.map (Option.map Bool.not)).filterMap id =
      (signs.filterMap id).map Bool.not := by
    induction signs with
    | nil => rfl
    | cons first tail ih =>
      cases first with
      | none => exact ih
      | some b => exact congrArg (List.cons (!b)) ih
  simp only [signVariation, he, signChanges_map_not]

/-- The first two nonzero signs contribute one change exactly when they differ. -/
theorem signVariation_cons_pair (a b : Bool) (tail : List (Option Bool)) :
    signVariation (some a :: some b :: tail) =
      (if a = b then 0 else 1) + signVariation (some b :: tail) := rfl

private theorem signVariation_cons_gap (a : Bool) (middle : Option Bool)
    (tail : List (Option Bool)) :
    signVariation (some a :: middle :: some (!a) :: tail) =
      1 + signVariation (some (!a) :: tail) := by
  have h := signVariation_replace_middle [] tail a middle none
  simp only [List.nil_append] at h
  rw [h]
  cases a <;> rfl

/-- Starting from a known nonzero sign, every zero in a Sturm sign list
has opposite nonzero neighbors. -/
inductive SturmSignTail : Bool → List (Option Bool) → Prop
  | last (first : Bool) : SturmSignTail first []
  | next (first second : Bool) (rest : List (Option Bool)) :
      SturmSignTail second rest → SturmSignTail first (some second :: rest)
  | gap (first : Bool) (rest : List (Option Bool)) :
      SturmSignTail (!first) rest → SturmSignTail first (none :: some (!first) :: rest)

/-- Filling any zero signs arbitrarily preserves variation in a Sturm sign list. -/
theorem SturmSignTail.variation_eq {first : Bool} {source target : List (Option Bool)}
    (h : SturmSignTail first source)
    (hkeep : List.Forall₂ (fun a b => a = none ∨ a = b) source target) :
    signVariation (some first :: target) = signVariation (some first :: source) := by
  induction h generalizing target with
  | last first =>
    rw [List.forall₂_nil_left_iff.mp hkeep]
  | next first second rest hrest ih =>
    obtain ⟨entry, entries, hhead, htail, rfl⟩ := List.forall₂_cons_left_iff.mp hkeep
    have he : some second = entry := hhead.resolve_left (by simp)
    rw [← he]
    simp only [signVariation_cons_pair, ih htail]
  | gap first rest hrest ih =>
    obtain ⟨middle, after, _, hafter, rfl⟩ := List.forall₂_cons_left_iff.mp hkeep
    obtain ⟨entry, entries, hhead, htail, rfl⟩ := List.forall₂_cons_left_iff.mp hafter
    have he : some (!first) = entry := hhead.resolve_left (by simp)
    rw [← he]
    simp only [signVariation_cons_gap, ih htail]

/-- The endpoint and local neighbor conditions give the inductive Sturm sign property. -/
theorem sturmSignTail_of_neighbors (first : Bool) (tail : List (Option Bool))
    (hlast : ∃ b : Bool, (some first :: tail).getLast? = some (some b))
    (hlocal : ∀ (before after : List (Option Bool)) (left right : Option Bool),
      some first :: tail = before ++ (left :: none :: right :: after) →
      ∃ b : Bool, left = some b ∧ right = some (!b)) :
    SturmSignTail first tail := by
  induction tail using List.twoStepInduction generalizing first with
  | nil => exact .last first
  | singleton entry =>
    cases entry with
    | some second => exact .next first second [] (.last second)
    | none =>
      obtain ⟨b, hb⟩ := hlast
      simp at hb
  | cons_cons entry next rest ihRest ihCons =>
    cases entry with
    | some second =>
      refine .next first second (next :: rest) ?_
      apply ihCons next
      · simpa only [List.getLast?_cons_cons] using hlast
      · intro before after left right e
        apply hlocal (some first :: before) after left right
        simp only [List.cons_append, e]
    | none =>
      obtain ⟨b, hb, he⟩ := hlocal [] rest (some first) next rfl
      have h : b = first := (Option.some.inj hb).symm
      subst b
      subst next
      refine .gap first rest ?_
      apply ihRest
      · simpa only [List.getLast?_cons_cons] using hlast
      · intro before after left right e
        apply hlocal (some first :: none :: before) after left right
        simp only [List.cons_append, e]

end PolynomialSystems
