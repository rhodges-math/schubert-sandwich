import SchubertSandwich.Encodings.TokenStreams
import SchubertSandwich.Encodings.BoundedPermutations

/-!
# Rank-prefixed permutation triple codes

The external stream starts with a positive rank and then three one-based permutation lists.
Its total parser checks every token, all permutation conditions and the exact end of the stream
before translating entries to the existing zero-based binary triple encoding.
-/

noncomputable section

namespace Encodings

open Complexity
open scoped Classical

/-- Encode a rank followed by the three lists of positive one-based entries. -/
def permutationCode (rank : ℕ) (first second third : List ℕ) : List Bool :=
  positiveIntCode rank ++ positiveListCode (first ++ second ++ third)

/-- Read the rank with one value beyond the maximum possible valid input rank as a sentinel. -/
def paperRank (code : List Bool) : ℕ := positiveValueBound (code.length + 1) code

/-- Read a one-based entry, retaining `rank + 1` as the out-of-range sentinel. -/
def paperEntry (code : List Bool) (index : ℕ) : ℕ :=
  positiveValueBound (paperRank code + 1) (tokenTail code (index + 1))

/-- Translate one parsed list to the existing zero-based natural-number representation. -/
def paperList (code : List Bool) (component : ℕ) : List ℕ :=
  (List.range (paperRank code)).map fun index =>
    paperEntry code (component * paperRank code + index) - 1

/-- The internal triple produced from the total bounded external-entry parser. -/
def paperTripleCandidate (code : List Bool) : List Bool :=
  encodeTriple (paperList code 0) (paperList code 1) (paperList code 2)

/-- Every token, list condition and the exact end position of a positive-rank triple are checked. -/
def PaperTripleValid (code : List Bool) : Prop :=
  PositiveToken (code.length + 1) code ∧ paperRank code ≤ code.length ∧
    (∀ index < 3 * paperRank code,
      PositiveToken (paperRank code + 1) (tokenTail code (index + 1)) ∧
        paperEntry code index ≤ paperRank code) ∧
    tokenTail code (3 * paperRank code + 1) = [] ∧
    ValidPermutationTriple (paperTripleCandidate code)

/-- Translate the exact external permutation encoding, returning an invalid code on rejection. -/
def paperTripleToInternal (code : List Bool) : List Bool :=
  if PaperTripleValid code then paperTripleCandidate code else []

/-- A rejected external string is translated to the fixed empty invalid internal code. -/
theorem paperTripleToInternal_of_invalid {code : List Bool} (h : ¬PaperTripleValid code) :
    paperTripleToInternal code = [] := ite_eq_right h

/-- An accepted external string is translated by the sole parsed-list serializer. -/
theorem paperTripleToInternal_of_valid {code : List Bool} (h : PaperTripleValid code) :
    paperTripleToInternal code = paperTripleCandidate code := ite_eq_left h

/-- The fixed rejected output cannot be a canonical internal triple. -/
theorem not_validPermutationTriple_nil : ¬ValidPermutationTriple [] := by
  intro h
  have hlength := congrArg List.length h.1
  simp only [boundedTripleCode, length_encodeTriple, List.length_nil] at hlength
  omega

/-- Accepted external triples have strictly positive parsed rank. -/
theorem paperRank_pos {code : List Bool} (h : PaperTripleValid code) : 0 < paperRank code :=
  h.1.1

/-- Accepted external triples translate to valid internal permutation triples. -/
theorem validPermutationTriple_translation {code : List Bool} (h : PaperTripleValid code) :
    ValidPermutationTriple (paperTripleToInternal code) := by
  rw [paperTripleToInternal_of_valid h]
  exact h.2.2.2.2

/-- Every complete triple code has enough bits to bound its declared rank by input length. -/
theorem rank_le_length_permutationCode (rank : ℕ) (first second third : List ℕ)
    (hfirst : first.length = rank) (hsecond : second.length = rank)
    (hthird : third.length = rank) :
    rank ≤ (permutationCode rank first second third).length := by
  have hentries := length_le_positiveListCode_length (first ++ second ++ third)
  simp only [List.length_append, hfirst, hsecond, hthird] at hentries
  simp only [permutationCode, List.length_append]
  omega

/-- The total rank parser recovers the exact rank of any three lists of that length. -/
theorem paperRank_permutationCode (rank : ℕ) (first second third : List ℕ)
    (hfirst : first.length = rank) (hsecond : second.length = rank)
    (hthird : third.length = rank) :
    paperRank (permutationCode rank first second third) = rank := by
  have hbound := rank_le_length_permutationCode rank first second third hfirst hsecond hthird
  unfold paperRank permutationCode
  rw [positiveValueBound_code_append, min_eq_left]
  exact Nat.le_succ_of_le hbound

/-- Dropping the rank and an entry prefix leaves precisely the remaining encoded entries. -/
theorem tokenTail_permutationCode (rank : ℕ) (first second third : List ℕ) (index : ℕ)
    (hindex : index ≤ (first ++ second ++ third).length) :
    tokenTail (permutationCode rank first second third) (index + 1) =
      positiveListCode ((first ++ second ++ third).drop index) := by
  unfold tokenTail permutationCode
  rw [Function.iterate_succ_apply, positiveRemainder_code_append]
  simpa only [List.append_nil, tokenTail] using
    tokenTail_positiveListCode (first ++ second ++ third) [] index hindex

end Encodings
