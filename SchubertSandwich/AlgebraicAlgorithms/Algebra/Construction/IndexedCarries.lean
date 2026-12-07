import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelAdder

/-! # Indexed evaluation of balanced carry blocks -/

namespace RelativizedClasses

open Complexity

/-- The balanced product level at address `j`, pairing consecutive child blocks. -/
def carryProductLevel (leaf : ℕ → CarryBlock) : ℕ → ℕ → CarryBlock
  | 0, j => leaf j
  | level + 1, j => carryProductLevel leaf level (2 * j) * carryProductLevel leaf level (2 * j + 1)

private theorem productRounds_step (level : ℕ) (blocks : List CarryBlock) :
    pairProductRounds (level + 1) blocks = pairProductRound (pairProductRounds level blocks) := by
  induction level generalizing blocks with
  | zero => rfl
  | succ level ih =>
    change pairProductRounds (level + 1) (pairProductRound blocks) =
      pairProductRound (pairProductRounds level (pairProductRound blocks))
    exact ih (pairProductRound blocks)

private theorem carryProductLevel_eq_getD (blocks : List CarryBlock) (level j : ℕ) :
    carryProductLevel (fun i => blocks.getD i 1) level j = (pairProductRounds level blocks).getD
      j 1 := by
  induction level generalizing j with
  | zero => rfl
  | succ level ih =>
    rw [productRounds_step, pairProductRound_getD, carryProductLevel, ih, ih]

/-- After enough rounds, the level-zero address gives the product of the indexed leaves. -/
theorem carryProductLevel_first (blocks : List CarryBlock) (level : ℕ)
    (hlen : blocks.length ≤ 2 ^ level) :
    carryProductLevel (fun i => blocks.getD i 1) level 0 = blocks.prod := by
  rw [carryProductLevel_eq_getD]
  exact pairProductRounds_first_eq_prod hlen

/-- Form the elementary carry transition using one conjunction and one disjunction. -/
def CarryBlock.ofBitsOr (a b : Bool) : CarryBlock := ⟨a && b, a || b⟩

/-- Disjunctive propagation gives the same full-adder transition as exclusive propagation. -/
@[simp] theorem CarryBlock.eval_ofBitsOr (a b carry : Bool) :
    (CarryBlock.ofBitsOr a b).eval carry = majB carry a b := by
  cases a <;> cases b <;> cases carry <;> rfl

private theorem carryBlockProd_eq_ofBitwiseEval {a b : List CarryBlock}
    (hlen : a.length = b.length)
    (heval : ∀ j < a.length, ∀ c,
      (a.getD j 1).eval c = (b.getD j 1).eval c) (c : Bool) : a.prod.eval c = b.prod.eval c := by
  induction a generalizing b c with
  | nil => have h := List.length_eq_zero_iff.mp hlen.symm; subst b; rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hhead : x.eval c = y.eval c := by simpa using heval 0 (by simp) c
      simp only [List.prod_cons, CarryBlock.eval_mul, hhead]
      exact ih (Nat.succ.inj hlen) (fun j hj t => by
        simpa only [List.getD_cons_succ] using heval (j + 1) (by simpa using hj) t) _

/-- The carry into bit `i` from a padded balanced product of lower-bit blocks. -/
theorem lookaheadCarry_ofBitsOr (incoming : Bool) (u v : List Bool) (i level : ℕ)
    (hlen : u.length ≤ 2 ^ level) :
    let L := (List.zipWith CarryBlock.ofBitsOr u v).take i
    (carryProductLevel (fun j => L.getD j 1) level 0).eval incoming =
      lookaheadCarry incoming u v i := by
  let L := (List.zipWith CarryBlock.ofBitsOr u v).take i
  let R := (List.zipWith CarryBlock.ofBits u v).take i
  change (carryProductLevel (fun j => L.getD j 1) level 0).eval incoming =
    ((pairProductRounds (Nat.clog 2 R.length) R).getD 0 1).eval incoming
  have hL : L.length ≤ 2 ^ level := by
    simp only [L, List.length_take, List.length_zipWith]
    omega
  rw [carryProductLevel_first _ _ hL, pairProductRounds_log_eq_prod]
  have hLR : L.length = R.length := by simp [L, R]
  apply carryBlockProd_eq_ofBitwiseEval hLR _ incoming
  intro j hj c
  have hj' : j < R.length := hLR ▸ hj
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
  simp only [L, R, List.getElem_take, List.getElem_zipWith,
    CarryBlock.eval_ofBitsOr, CarryBlock.eval_ofBits]

end RelativizedClasses
