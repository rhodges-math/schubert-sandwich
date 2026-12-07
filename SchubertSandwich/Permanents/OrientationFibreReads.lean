import SchubertSandwich.Permanents.ValiantOccurrenceRanks
import SchubertSandwich.Permanents.ValiantFormulaFieldsRead

/-! # Effective fibre counts for the labelled multigraph -/

namespace Permanents

open Complexity
open scoped BigOperators

/-- Count copies of one label in the requested prefix of occurrence indices. -/
def rawFibreCount (stop : ℕ) (label : ℕ → ℕ) (value : ℕ) : ℕ :=
  ((Finset.range stop).filter fun i => label i = value).card

/-- Fibre prefix counts are polynomial-time unary numbers. -/
theorem rawFibreCount_unary {O V : List Bool → ℕ} {A : List Bool → ℕ → ℕ}
    (hO : UnaryFn O) (hV : UnaryFn V)
    (hA : UnaryFn (fun z => A (pairFst z) (pairSnd z).length)) :
    UnaryFn (fun z => rawFibreCount (O z) (A z) (V z)) := by
  refine (hO.count (FPPred.eq hA (hV.comp pairFst_mem_FP))).of_eq fun z => ?_
  simp only [rawFibreCount, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- A bounded natural predicate and the same predicate on Fin have equal cardinality. -/
theorem card_filter_range_fin {m : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range m).filter P).card = (Finset.univ.filter fun j : Fin m => P j.val).card := by
  rw [Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if P i then 1 else 0)]

/-- The raw total count agrees with the finite label fibre. -/
theorem rawFibreCount_eq_fibreCount {m n : ℕ} (label : Fin m → Fin n) (read : ℕ → ℕ)
    (ha : ∀ j : Fin m, read j.val = (label j).val) (v : Fin n) :
    rawFibreCount m read v.val = fibreCount label v := by
  rw [rawFibreCount, card_filter_range_fin, fibreCount]
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [ha, Fin.ext_iff]

/-- The raw count before an occurrence agrees with its finite rank in that fibre. -/
theorem rawFibreCount_eq_fibreRank {m n : ℕ} (label : Fin m → Fin n) (read : ℕ → ℕ)
    (ha : ∀ j : Fin m, read j.val = (label j).val) (j : Fin m) :
    rawFibreCount j.val read (read j.val) = fibreRank label j := by
  have hs : (Finset.range j.val).filter (fun k => read k = read j.val) =
      (Finset.range m).filter (fun k => k < j.val ∧ read k = read j.val) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨h.1.trans j.isLt, h⟩, fun h => h.2⟩
  rw [rawFibreCount, hs, card_filter_range_fin, fibreRank]
  congr 1
  apply Finset.filter_congr
  intro k _
  rw [ha k, ha j, Fin.ext_iff]
  rfl

/-- Padded pair blocks contain one entry for a variable with no occurrences. -/
def paddedFibrePrefix (stop occurrences : ℕ) (label : ℕ → ℕ) : ℕ :=
  ∑ v ∈ Finset.range stop, max (rawFibreCount occurrences label v) 1

/-- Scanning the sum of the padded fibre sizes is a unary polynomial-time computation. -/
theorem paddedFibrePrefix_unary {O I : List Bool → ℕ} {A : List Bool → ℕ → ℕ}
    (hO : UnaryFn O) (hI : UnaryFn I)
    (hA : UnaryFn (fun z => A (pairFst z) (pairSnd z).length)) :
    UnaryFn (fun z => paddedFibrePrefix (I z) (O z) (A z)) := by
  have hread : UnaryFn (fun z => A (pairFst (pairFst z)) (pairSnd z).length) := by
    refine (hA.comp (mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
      pairSnd_mem_FP)).of_eq fun z => ?_
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair]
  have hs := rawFibreCount_unary (A := fun q i => A (pairFst q) i)
    (hO.comp pairFst_mem_FP) UnaryFn.index hread
  refine (hI.sum (hs.max (UnaryFn.const 1))).of_eq fun z => ?_
  simp only [paddedFibrePrefix, pairFst_pair, pairSnd_pair, List.length_replicate]

end Permanents
