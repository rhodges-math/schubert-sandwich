import SchubertSandwich.Paper.PieriEventOrder
import SchubertSandwich.Encodings.BoundedSortingQuery

/-! # Natural-index algorithms for the Pieri permutations

Initial values enumerate every event without a separate event encoding. Bounded prefix counts
sort their position keys, and local formulas recover the initial, target and column permutations.
-/

namespace Sandwich

open Encodings LinearProgramming

/-- Read an event's scan block and offset from its initial value and the interval endpoints. -/
def pieriNaturalKeyParts (m : ℕ) (left right : ℕ → ℕ) (value : ℕ) : ℕ × ℕ :=
  if value < 3 * (2 * m) then
    let job := value / 3
    let tag := value % 3
    if tag = 0 then (4 * left job, job)
    else if tag = 2 then (4 * right job + 2, job)
    else (4 * m, job)
  else if value = 3 * (2 * m) then (4 * m + 2, 0)
  else if value < 3 * (2 * m) + 1 + 3 * m then
    let localIndex := value - (3 * (2 * m) + 1)
    let site := localIndex / 3
    let tag := localIndex % 3
    if tag = 2 then (4 * site + 3, 0) else (4 * site + 1, tag)
  else (4 * m + 1, value - (3 * (2 * m) + 1 + 3 * m))

/-- The executable natural position key of the event bearing the given initial value. -/
def pieriNaturalKey (m : ℕ) (left right : ℕ → ℕ) (value : ℕ) : ℕ :=
  (pieriNaturalKeyParts m left right value).1 * pieriKeyBase m +
    (pieriNaturalKeyParts m left right value).2

/-- The common bounded key-search range for a valid interval instance. -/
def pieriKeyBound (m : ℕ) : ℕ := (4 * m + 3) * pieriKeyBase m

/-- Count all position keys strictly below the indicated threshold. -/
def pieriNaturalPrefix (m : ℕ) (left right : ℕ → ℕ) (threshold : ℕ) : ℕ :=
  ((Finset.range (pieriRank m)).filter
    (fun value => pieriNaturalKey m left right value < threshold)).card

/-- The first key whose prefix contains more than the requested number of positions. -/
def pieriNaturalKeyAt (m : ℕ) (left right : ℕ → ℕ) (row : ℕ) : ℕ :=
  firstIdx (fun key => row < pieriNaturalPrefix m left right (key + 1)) (pieriKeyBound m)

/-- The initial permutation value at the given position in the event scan. -/
def pieriNaturalInitial (m : ℕ) (left right : ℕ → ℕ) (row : ℕ) : ℕ :=
  let key := pieriNaturalKeyAt m left right row
  pieriKeyValue m (key / pieriKeyBase m, key % pieriKeyBase m)

/-- Reading the specified cycle's successor turns the initial value into the target value. -/
def pieriNaturalTargetValue (m value : ℕ) : ℕ :=
  if value < 3 * (2 * m) then
    if value % 3 = 2 then value - 1 else value + 2
  else if value = 3 * (2 * m) then 0 else value

/-- The target permutation value is the successor value of the corresponding marked event. -/
def pieriNaturalTarget (m : ℕ) (left right : ℕ → ℕ) (row : ℕ) : ℕ :=
  pieriNaturalTargetValue m (pieriNaturalInitial m left right row)

/-- The natural cut position, with sites preceding the appended dummy triples. -/
def pieriNaturalCut (m : ℕ) (left right : ℕ → ℕ) (index : ℕ) : ℕ :=
  let key := if index < m then (4 * index + 1) * pieriKeyBase m + 1
    else (4 * m + 1) * pieriKeyBase m + 3 * (index - m) + 1
  pieriNaturalPrefix m left right key

/-- The first separated column factor whose support contains the requested position. -/
def pieriNaturalFactorAt (m : ℕ) (left right : ℕ → ℕ) (row : ℕ) : ℕ :=
  firstIdx (fun index => let cut := pieriNaturalCut m left right index
    row + 1 = cut ∨ row = cut ∨ row = cut + 1) (m + 2 * m)

/-- Evaluate the product of separated two-box column factors at a position. -/
def pieriNaturalColumn (m : ℕ) (left right : ℕ → ℕ) (row : ℕ) : ℕ :=
  let index := pieriNaturalFactorAt m left right row
  if index < m + 2 * m then
    if row = pieriNaturalCut m left right index + 1 then row - 2 else row + 1
  else row

end Sandwich
