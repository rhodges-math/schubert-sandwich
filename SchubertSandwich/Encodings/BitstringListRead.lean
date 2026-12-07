import SchubertSandwich.Encodings.BitstringLists

/-! # Read a delimited list entry -/

namespace Encodings

open Complexity Function

/-- A delimited bitstring list returns its indexed entry. -/
theorem bitstringListAt_getElem (xs : List (List Bool)) (i : ℕ) (hi : i < xs.length) :
    bitstringListAt (bitstringListCode xs) i = xs[i] := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => cases hi
    | cons head tail =>
      have hbody : bitstringListBody (head :: tail) = pair head (bitstringListBody tail) := by
        simp only [bitstringListBody, List.flatMap_cons, pair, List.append_nil]
      simp only [bitstringListAt, bitstringListCode, pairSnd_pair, Function.iterate_zero_apply,
        hbody, pairFst_pair, List.getElem_cons_zero]
  | succ i ih =>
    cases xs with
    | nil => cases hi
    | cons head tail =>
      have htail : i < tail.length := Nat.lt_of_succ_lt_succ hi
      change _ = tail[i]'htail
      rw [← ih tail htail]
      simp only [bitstringListAt, bitstringListCode, pairSnd_pair, iterate_succ_apply]
      have hbody : bitstringListBody (head :: tail) = pair head (bitstringListBody tail) := by
        simp only [bitstringListBody, List.flatMap_cons, pair, List.append_nil]
      rw [hbody, pairSnd_pair]

end Encodings

