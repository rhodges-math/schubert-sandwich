import SchubertSandwich.PolynomialSystems.Roadmaps.SignVariation
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ModularWordBits
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Concatenation of finite sign summaries for parallel variation -/

namespace PolynomialSystems

/-- Keep only the first and last nonzero signs and the number of changes. -/
inductive SignSummary (R : Type*)
  | empty
  | run (first last : Bool) (changes : R)

namespace SignSummary

variable {R : Type*}

/-- Read the variation, also when every entry is zero. -/
def count [Zero R] : SignSummary R → R
  | .empty => 0
  | .run _ _ changes => changes

/-- A single zero contributes no boundary sign. -/
def ofSign [Zero R] : Option Bool → SignSummary R
  | none => .empty
  | some b => .run b b 0

variable [AddMonoid R] [One R]

/-- A crossing contributes one only when the two nonempty boundaries differ. -/
def append : SignSummary R → SignSummary R → SignSummary R
  | .empty, y => y
  | x, .empty => x
  | .run first last a, .run head tail b => .run first tail (a + (if last = head then 0 else 1) + b)

/-- Adjacent sign summaries combine by concatenating their sign lists. -/
instance : Monoid (SignSummary R) where
  one := .empty
  mul := append
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by
    change append (append x y) z = append x (append y z)
    cases x <;> cases y <;> cases z <;> simp only [append, add_assoc]

/-- A one-letter prefix adds precisely the discrepancy of the first boundary. -/
private theorem count_cons_cons (a b : Bool) (rest : SignSummary ℕ) :
    count ((ofSign (some a) : SignSummary ℕ) * (ofSign (some b) * rest)) =
      (if a = b then 0 else 1) + count ((ofSign (some b) : SignSummary ℕ) * rest) := by
  change count (append (ofSign (some a)) (append (ofSign (some b)) rest)) =
    (if a = b then 0 else 1) + count (append (ofSign (some b)) rest)
  cases rest <;> simp only [append, ofSign, count, zero_add, add_zero]

private theorem count_nonzeros (signs : List Bool) :
    count ((signs.map (fun b => ofSign (R := ℕ) (some b))).prod) =
      signVariation (signs.map some) := by
  induction signs with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b tail =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        count_cons_cons]
      change _ = signVariation (some a :: some b :: tail.map some)
      rw [signVariation_cons_pair]
      exact congrArg (fun n => (if a = b then 0 else 1) + n) ih

private theorem prod_filterMap (signs : List (Option Bool)) :
    (signs.map (ofSign (R := ℕ))).prod =
      ((signs.filterMap id).map (fun b => ofSign (R := ℕ) (some b))).prod := by
  induction signs with
  | nil => rfl
  | cons a tail ih =>
    cases a with
    | none =>
      change (1 : SignSummary ℕ) * (tail.map ofSign).prod = _
      rw [one_mul]
      exact ih
    | some b =>
      change ofSign (some b) * (tail.map ofSign).prod =
        ofSign (some b) * ((tail.filterMap id).map (fun b => ofSign (R := ℕ) (some b))).prod
      rw [ih]

private theorem filterMap_some (signs : List Bool) : (signs.map some).filterMap id = signs := by
  simp

/-- Reducing the sign summaries in any balanced order gives exactly the signed variation. -/
theorem count_signs (signs : List (Option Bool)) :
    count ((signs.map (ofSign (R := ℕ))).prod) = signVariation signs := by
  rw [prod_filterMap, count_nonzeros]
  simp only [signVariation, filterMap_some]

/-- Arithmetic inside the sign summaries may take place modulo a fixed power of two. -/
def castWordHom (width : ℕ) : SignSummary ℕ →* SignSummary (ZMod (2 ^ width)) where
  toFun
    | .empty => .empty
    | .run f l n => .run f l n
  map_one' := rfl
  map_mul' x y := by
    cases x with
    | empty => cases y <;> rfl
    | run f l a =>
      cases y with
      | empty => rfl
      | run g h b =>
        change SignSummary.run f h ((↑(a + (if l = g then 0 else 1) + b) : ZMod (2 ^ width))) =
          SignSummary.run f h ((a : ZMod (2 ^ width)) + (if l = g then 0 else 1) + (b : ZMod
            (2 ^ width)))
        by_cases e : l = g <;> simp [e]

/-- The modular reduction returns the corresponding modular variation count. -/
theorem count_signs_word (width : ℕ) (signs : List (Option Bool)) :
    count ((signs.map (ofSign (R := ZMod (2 ^ width)))).prod) = (signVariation signs : ZMod
      (2 ^ width)) := by
  have h : signs.map (ofSign (R := ZMod (2 ^ width))) =
      (signs.map (ofSign (R := ℕ))).map (castWordHom width) := by
    rw [List.map_map]
    congr 1
    funext b
    cases b <;> simp [castWordHom, ofSign]
  have he (value : SignSummary ℕ) :
      count (castWordHom width value) = (↑(count (R := ℕ) value) : ZMod (2 ^ width)) := by
        cases value <;> simp [castWordHom, count]
  rw [h, ← map_list_prod, he, count_signs]

end SignSummary

end PolynomialSystems
