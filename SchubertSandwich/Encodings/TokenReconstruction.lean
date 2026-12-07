import SchubertSandwich.Encodings.TokenStreams

/-!
# Reconstructing a validated token stream

Exact validation of every token determines its consumed prefix. Concatenating the re-encoded
values and the final unconsumed suffix therefore recovers the original bitstring exactly.
-/

namespace Encodings

/-- A stream of accepted tokens is exactly their canonical concatenation followed by its tail. -/
theorem tokenTail_reconstruct (cap : ℕ) (code : List Bool) (count : ℕ)
    (htoken : ∀ index < count, PositiveToken cap (tokenTail code index)) :
    code = positiveListCode ((List.range count).map
      (fun index => positiveValueBound cap (tokenTail code index))) ++ tokenTail code count := by
  revert htoken
  induction count with
  | zero =>
      intro _
      simp [positiveListCode, tokenTail]
  | succ count ih =>
      intro htoken
      have hprevious := ih (fun index hi => htoken index (Nat.lt_trans hi (Nat.lt_succ_self _)))
      have hnext := (htoken count (Nat.lt_succ_self _)).2
      change tokenTail code count =
        positiveIntCode (positiveValueBound cap (tokenTail code count)) ++
          positiveRemainder (tokenTail code count) at hnext
      rw [← tokenTail_succ] at hnext
      calc
        code = positiveListCode ((List.range count).map
            (fun index => positiveValueBound cap (tokenTail code index))) ++
              tokenTail code count := hprevious
        _ = positiveListCode ((List.range count).map
            (fun index => positiveValueBound cap (tokenTail code index))) ++
              (positiveIntCode (positiveValueBound cap (tokenTail code count)) ++
                tokenTail code (count + 1)) := congrArg _ hnext
        _ = _ := by
          simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
            positiveListCode, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.append_assoc]

end Encodings
