import SchubertSandwich.Encodings.BoundedPermutations
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Polynomial-time inversion counts

One bounded search over the square of the vector length counts increasing pairs of positions
whose values decrease. Finite row-major reindexing gives the usual inversion-pair cardinality.
-/

noncomputable section

namespace Encodings

open Complexity LinearProgramming

/-- Inversions of a finite natural vector, counted by row-major position pairs. -/
def naturalInversionCount (n : ℕ) (a : ℕ → ℕ) : ℕ :=
  ((Finset.range (n * n)).filter fun q => q / n < q % n ∧ a (q % n) < a (q / n)).card


/-- Row-major inversion counting equals the usual finite inversion-pair cardinality. -/
theorem naturalInversionCount_eq_card (n : ℕ) (a : ℕ → ℕ) :
    naturalInversionCount n a =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
        p.1.val < p.2.val ∧ a p.2.val < a p.1.val).card := by
  let g : Fin n × Fin n → ℕ := fun p =>
    if p.1.val < p.2.val ∧ a p.2.val < a p.1.val then 1 else 0
  calc
    _ = ∑ q : Fin (n * n), g (finProdFinEquiv.symm q) := by
      change naturalInversionCount n a =
        ∑ q : Fin (n * n), if q.val / n < q.val % n ∧ a (q.val % n) < a (q.val / n) then 1 else 0
      rw [Fin.sum_univ_eq_sum_range (fun q : ℕ =>
        if q / n < q % n ∧ a (q % n) < a (q / n) then 1 else 0) (n * n)]
      exact Finset.card_filter _ _
    _ = ∑ p : Fin n × Fin n, g p := by
      rw [← finProdFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply]
    _ = _ := (Finset.card_filter _ _).symm

/-- Inversion count of one bounded parsed natural list. -/
def boundedTripleInversionCount (reverse : Bool) (n listIndex : ℕ) (z : List Bool) : ℕ :=
  naturalInversionCount n (fun i => boundedVectorEntry reverse n listIndex i z)

/-- Counting inversions of a bounded parsed list is polynomial-time in unary. -/
theorem boundedTripleInversionCount_unary (reverse : Bool)
    {Z : List Bool → List Bool} {N B : List Bool → ℕ}
    (hZ : Z ∈ FP) (hN : UnaryFn N) (hB : UnaryFn B) :
    UnaryFn fun z => boundedTripleInversionCount reverse (N z) (B z) (Z z) := by
  have hZ1 := mem_FP_comp pairFst_mem_FP hZ
  have hN1 := hN.comp pairFst_mem_FP
  have hB1 := hB.comp pairFst_mem_FP
  have hrow := UnaryFn.idx.div hN1
  have hcol := UnaryFn.idx.mod hN1
  have hleft := boundedVectorEntry_unary reverse hZ1 hN1 hB1 hrow
  have hright := boundedVectorEntry_unary reverse hZ1 hN1 hB1 hcol
  have htest := (FPPred.lt hrow hcol).and (FPPred.lt hright hleft)
  apply ((hN.mul hN).count htest).of_eq
  intro z
  simp only [boundedTripleInversionCount, naturalInversionCount, Function.comp_apply,
    pairFst_pair, pairSnd_pair, List.length_replicate]

end Encodings
