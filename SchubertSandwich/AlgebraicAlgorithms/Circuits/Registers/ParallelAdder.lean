import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.Products
import Complexitylib.Classes.Containments.Internal.BinArith

/-! # Fixed-width addition from balanced carry products -/

namespace RelativizedClasses

open Complexity

/-- A block propagates an incoming carry or generates its own. -/
structure CarryBlock where
  /-- Whether this block generates a carry when its input carry is zero. -/
  generate : Bool
  /-- Whether an incoming carry is propagated by the block. -/
  propagate : Bool

/-- Evaluate the carry out of a block. -/
def CarryBlock.eval (block : CarryBlock) (carry : Bool) : Bool :=
  block.generate || (block.propagate && carry)

/-- Concatenated carry blocks compose their carry actions. -/
instance : Monoid CarryBlock where
  one := ⟨false, true⟩
  mul lower upper := ⟨upper.generate || (upper.propagate && lower.generate),
    upper.propagate && lower.propagate⟩
  one_mul := by rintro ⟨g, p⟩; cases g <;> cases p <;> rfl
  mul_one := by rintro ⟨g, p⟩; cases g <;> cases p <;> rfl
  mul_assoc := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- The empty block passes through the incoming carry. -/
@[simp] theorem CarryBlock.eval_one (carry : Bool) : (1 : CarryBlock).eval carry = carry := by
  cases carry <;> rfl

/-- Multiplication composes carry transitions in increasing bit order. -/
theorem CarryBlock.eval_mul (a b : CarryBlock) (carry : Bool) :
    (a * b).eval carry = b.eval (a.eval carry) := by
  obtain ⟨g, p⟩ := a
  obtain ⟨h, q⟩ := b
  cases g <;> cases p <;> cases h <;> cases q <;> cases carry <;> rfl

/-- The local carry transition for two bits. -/
def CarryBlock.ofBits (a b : Bool) : CarryBlock := ⟨a && b, xor a b⟩

/-- The local transition agrees with the full-adder carry. -/
@[simp] theorem CarryBlock.eval_ofBits (a b carry : Bool) :
    (CarryBlock.ofBits a b).eval carry = majB carry a b := by
  cases a <;> cases b <;> cases carry <;> rfl

/-- Compute one carry by evaluating a balanced product of precisely the lower bits. -/
def lookaheadCarry (carry : Bool) (u v : List Bool) (i : ℕ) : Bool :=
  let blocks := (List.zipWith CarryBlock.ofBits u v).take i
  ((pairProductRounds (Nat.clog 2 blocks.length) blocks).getD 0 1).eval carry

private theorem lookaheadCarry_eq_prod (carry : Bool) (u v : List Bool) (i : ℕ) :
    lookaheadCarry carry u v i = ((List.zipWith CarryBlock.ofBits u v).take i).prod.eval carry := by
  dsimp only [lookaheadCarry]
  rw [pairProductRounds_log_eq_prod]

private theorem lookaheadCarry_zero (carry : Bool) (u v : List Bool) :
    lookaheadCarry carry u v 0 = carry := by
  rw [lookaheadCarry_eq_prod]
  simp

private theorem lookaheadCarry_cons (carry a b : Bool) (u v : List Bool) (i : ℕ) :
    lookaheadCarry carry (a :: u) (b :: v) (i + 1) = lookaheadCarry (majB carry a b) u v i := by
  simp only [lookaheadCarry_eq_prod, List.zipWith_cons_cons, List.take_succ_cons,
    List.prod_cons, CarryBlock.eval_mul, CarryBlock.eval_ofBits]

private theorem lookaheadCarry_eq_carryOut (carry : Bool) (u v : List Bool)
    (hlen : u.length = v.length) : lookaheadCarry carry u v u.length = (addBitsLE carry u v).1 := by
  induction u generalizing carry v with
  | nil => simp [lookaheadCarry_zero]
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      rw [List.length_cons, lookaheadCarry_cons, addBitsLE_cons]
      exact ih _ _ (Nat.succ.inj hlen)

private theorem addBitsLE_getElem (carry : Bool) (u v : List Bool)
    (hlen : u.length = v.length) (i : ℕ) (hi : i < u.length) :
    (addBitsLE carry u v).2[i]'(by simpa using hi) =
      sumB (lookaheadCarry carry u v i) u[i] (v.getD i false) := by
  induction u generalizing carry v i with
  | nil => simp at hi
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      cases i with
      | zero => simp [addBitsLE_cons, lookaheadCarry_zero]
      | succ i =>
        simpa only [addBitsLE_cons, List.getElem_cons_succ, List.getD_cons_succ,
          lookaheadCarry_cons]
          using ih (majB carry a b) v (Nat.succ.inj hlen) i (Nat.lt_of_succ_lt_succ hi)

/-- Compute all sum bits and the final carry by independent balanced carry products. -/
def lookaheadAdd (carry : Bool) (u v : List Bool) : Bool × List Bool :=
  (lookaheadCarry carry u v u.length,
    List.ofFn fun i : Fin u.length => sumB (lookaheadCarry carry u v i.val) u[i] (v.getD i false))

/-- Fixed-width carry lookahead agrees with the exact addition routine. -/
theorem lookaheadAdd_eq_addBitsLE (carry : Bool) (u v : List Bool) (hlen : u.length = v.length) :
    lookaheadAdd carry u v = addBitsLE carry u v := by
  refine Prod.ext (lookaheadCarry_eq_carryOut carry u v hlen) ?_
  dsimp only [lookaheadAdd]
  apply List.ext_getElem (by simp)
  intro i _ hj
  rw [List.getElem_ofFn]
  exact (addBitsLE_getElem carry u v hlen i (by simpa using hj)).symm

end RelativizedClasses
