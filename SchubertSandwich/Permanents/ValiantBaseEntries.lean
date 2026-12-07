import SchubertSandwich.Permanents.ValiantNextOccurrence

/-!
# Natural-coordinate variable and clause edges

Four vertex blocks contain variable dummies, clause dummies and the two occurrence copies.
Ordered searches give the next cycle vertex, with the dummy closing every fibre cycle.
-/

namespace Permanents

/-- The variable-cycle successor after one occurrence, expressed in flat coordinates. -/
def variableNextVertex (V C M : ℕ) (var : ℕ → ℕ) (j : ℕ) : ℕ :=
  let next := nextFibreOccurrence M var (var j) (j + 1)
  if next < M then V + C + next else var j

/-- The clause-cycle successor after one occurrence, expressed in flat coordinates. -/
def clauseNextVertex (V C M : ℕ) (clause : ℕ → ℕ) (j : ℕ) : ℕ :=
  let next := nextFibreOccurrence M clause (clause j) (j + 1)
  if next < M then V + C + M + next else V + clause j

/-- The unmarked loop-and-cycle edges before private subdivisions and XOR attachments. -/
def clauseBaseEntry (V C M : ℕ) (var clause : ℕ → ℕ) (sign : ℕ → Bool)
    (row column : ℕ) : ℤ :=
  if column < V then
    let next := nextFibreOccurrence M var column 0
    let successor := if next < M then V + C + next else column
    (if row = column then 1 else 0) + (if row = successor then 1 else 0)
  else if column < V + C then
    let next := nextFibreOccurrence M clause (column - V) 0
    let successor := if next < M then V + C + M + next else column
    (if row = column then 1 else 0) - (if row = successor then 1 else 0)
  else if column < V + C + M then
    let j := column - (V + C)
    if sign j then (if row = variableNextVertex V C M var j then 1 else 0)
    else (if row = column then 1 else 0)
  else if column < V + C + 2 * M then
    let j := column - (V + C + M)
    (if row = column then 1 else 0) +
      (if row = clauseNextVertex V C M clause j then 1 else 0)
  else 0

/-- The two original source vertices marked by each literal occurrence. -/
def clauseSource (V C M : ℕ) (j port : ℕ) : ℕ :=
  if port = 0 then V + C + j else V + C + M + j

/-- The variable false-literal edge and the clause marked loop have these targets. -/
def clauseTarget (V C M : ℕ) (var : ℕ → ℕ) (sign : ℕ → Bool) (j port : ℕ) : ℕ :=
  if port = 0 then
    if sign j then V + C + j else variableNextVertex V C M var j
  else V + C + M + j

/-- Every original loop-and-cycle entry has magnitude at most two. -/
theorem clauseBaseEntry_abs_le (V C M : ℕ) (var clause : ℕ → ℕ) (sign : ℕ → Bool)
    (row column : ℕ) : |clauseBaseEntry V C M var clause sign row column| ≤ 2 := by
  unfold clauseBaseEntry
  dsimp only
  repeat' split_ifs
  all_goals norm_num

end Permanents
