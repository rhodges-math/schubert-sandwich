import SchubertSandwich.RelativizedClasses.CountEncoding
import SchubertSandwich.RelativizedClasses.Counting
import Mathlib.Data.Nat.Size
import Mathlib.Data.Fintype.Pi

/-! # Polynomial binary output length of witness counts

A fixed polynomial witness bound allows at most two to that many accepting strings. The canonical
binary count consequently has at most one more bit than the witness length.
-/

namespace RelativizedClasses

/-- The canonical binary values of a natural-valued function have polynomial length. -/
def PolynomialCountOutput (f : List Bool → ℕ) : Prop :=
  ∃ bound : Polynomial ℕ, ∀ x, (binaryCountCode (f x)).length ≤ bound.eval x.length

/-- A verifier has at most as many accepting witnesses as the complete
fixed-width Boolean domain. -/
theorem witnessCount_le_two_pow (verifier : Complexity.Language) (width : ℕ) (input : List Bool) :
    witnessCount verifier width input ≤ 2 ^ width := by
  classical
  unfold witnessCount
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Machine-defined polynomial witness counts have polynomial-length canonical binary outputs. -/
theorem sharpP_polynomialCountOutput {f : List Bool → ℕ} (hf : f ∈ SharpP) :
    PolynomialCountOutput f := by
  obtain ⟨p, verifier, _, hcount⟩ := hf
  refine ⟨p + 1, fun x => ?_⟩
  simp only [binaryCountCode, Polynomial.eval_add, Polynomial.eval_one, Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  have hbound : f x ≤ 2 ^ p.eval x.length := by
    rw [hcount x]
    exact witnessCount_le_two_pow verifier _ x
  exact hbound.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))

end RelativizedClasses
