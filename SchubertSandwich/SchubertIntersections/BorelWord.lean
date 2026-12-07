import SchubertSandwich.FlagVarieties.Schubert.BorelAbsorption
import Mathlib.Data.List.OfFn

/-!
# Upper-factor absorption through finite words

Successive adjacent absorption preserves the ordered matrix product. The
parameter transformation is bijective because its head coordinate is a
scalar affine bijection and its tail has the same recursive property.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.FinPermutation
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

/-- The ordered product of signed adjacent representatives in increasing word order. -/
def simpleBruhatWord {m : ℕ} (a : Fin m → AdjacentPosition n) (t : Fin m → K) :
    Matrix.GeneralLinearGroup (Fin n) K :=
  (List.ofFn fun i => simpleBruhatUnit (a i) (t i)).prod

/-- An empty signed Bruhat word has identity product. -/
@[simp] theorem simpleBruhatWord_nil (a : Fin 0 → AdjacentPosition n) (t : Fin 0 → K) :
    simpleBruhatWord a t = 1 := by
  simp only [simpleBruhatWord, List.ofFn_zero, List.prod_nil]

/-- A nonempty signed word begins with its first adjacent representative. -/
theorem simpleBruhatWord_succ {m : ℕ} (a : Fin (m + 1) → AdjacentPosition n)
    (t : Fin (m + 1) → K) :
    simpleBruhatWord a t = simpleBruhatUnit (a 0) (t 0) *
      simpleBruhatWord (fun i => a i.succ) (fun i => t i.succ) := by
  simp only [simpleBruhatWord, List.ofFn_succ, List.prod_cons]

/-- The changed word parameters together with the final upper invertible factor. -/
def borelWordData : {m : ℕ} → (Fin m → AdjacentPosition n) → UpperUnits n K →
    (Fin m → K) → (Fin m → K) × UpperUnits n K
  | 0, _, b, t => (t, b)
  | m + 1, a, b, t =>
    let D := borelWordData (fun i : Fin m => a i.succ)
      (borelAbsorption (a 0) b (t 0)) (fun i => t i.succ)
    (Fin.cons (borelBruhatParameter (a 0) b (t 0)) D.1, D.2)

end SchubertIntersections
