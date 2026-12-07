import SchubertSandwich.Encodings.PermutationCodeValidation

/-! # Uniqueness of canonical permutation encodings

Positive one-based entries are recovered from their zero-based values by successor.
Consequently, equal internal triples from two valid external codes imply equal codes.
-/

namespace Encodings

open Complexity

private theorem map_pred_recover (values : List ℕ) :
    (∀ value ∈ values, 0 < value) →
      (values.map (fun value => value - 1)).map Nat.succ = values := by
  induction values with
  | nil => intro _; rfl
  | cons value values ih =>
    intro hpositive
    simp only [List.map_cons]
    have hv := hpositive value (by simp)
    rw [show (value - 1).succ = value by omega,
      ih (fun x hx => hpositive x (by simp [hx]))]

private theorem map_pred_injective_pos (first second : List ℕ)
    (hfirst : ∀ value ∈ first, 0 < value) (hsecond : ∀ value ∈ second, 0 < value)
    (h : first.map (fun value => value - 1) = second.map (fun value => value - 1)) :
    first = second :=
  (map_pred_recover first hfirst).symm.trans
    ((congrArg (List.map Nat.succ) h).trans (map_pred_recover second hsecond))

/-- Valid external permutation triples are uniquely determined by their internal translation. -/
theorem paperTripleToInternal_injective {first second : List Bool}
    (hfirst : PaperTripleValid first) (hsecond : PaperTripleValid second)
    (h : paperTripleToInternal first = paperTripleToInternal second) : first = second := by
  obtain ⟨n, a, b, c, _, ha, hb, hc, hbound, hcode, _⟩ :=
    (paperTripleValid_iff first).mp hfirst
  obtain ⟨m, x, y, z, _, hx, hy, hz, hbound', hcode', _⟩ :=
    (paperTripleValid_iff second).mp hsecond
  rw [paperTripleToInternal_of_valid hfirst, paperTripleToInternal_of_valid hsecond,
    hcode, hcode',
    paperTripleCandidate_permutationCode n a b c ha hb hc (fun value hvalue =>
      (hbound value hvalue).2),
    paperTripleCandidate_permutationCode m x y z hx hy hz (fun value hvalue =>
      (hbound' value hvalue).2)] at h
  unfold encodeTriple at h
  have hlists := DataEncode.bitstringEncode_injective h
  obtain ⟨hax, htail⟩ := List.cons.inj hlists
  obtain ⟨hby, htail⟩ := List.cons.inj htail
  have hcz := (List.cons.inj htail).1
  have hax' : a = x := map_pred_injective_pos a x
    (fun value hv => (hbound value (by simp [hv])).1)
    (fun value hv => (hbound' value (by simp [hv])).1) hax
  have hby' : b = y := map_pred_injective_pos b y
    (fun value hv => (hbound value (by simp [hv])).1)
    (fun value hv => (hbound' value (by simp [hv])).1) hby
  have hcz' : c = z := map_pred_injective_pos c z
    (fun value hv => (hbound value (by simp [hv])).1)
    (fun value hv => (hbound' value (by simp [hv])).1) hcz
  have hnm : n = m := ha.symm.trans ((congrArg List.length hax').trans hx)
  rw [hcode, hcode', hnm, hax', hby', hcz']

end Encodings
