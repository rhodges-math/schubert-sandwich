import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.HandoffBoundary
import Mathlib.Data.List.GetD

/-! # Use the padded real split output in the ordered projection list -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private theorem ofFn_getD {α : Type*} (values : List α) (fallback : α) {n : ℕ}
    (hLen : values.length = n) : List.ofFn (fun i : Fin n => values.getD i.val fallback)
      = values := by
  subst n
  rw [show (fun i : Fin values.length => values.getD i.val fallback) = values.get from
    funext (List.getD_eq_get values fallback), List.ofFn_get]

private theorem filterMap_ofFn_getD {α β : Type*} (values : List α) (fallback : α)
    {n : ℕ} (hLen : values.length = n) (f : α → Option β) :
    (List.ofFn (fun i : Fin n => f (values.getD i.val fallback))).filterMap id
      = values.filterMap f := by
  change (List.ofFn (f ∘ (fun i : Fin n => values.getD i.val fallback))).filterMap id = _
  rw [← List.map_ofFn, ofFn_getD values fallback hLen, List.filterMap_map, Function.id_comp]

private theorem filterMap_ofFn_decoded {α β : Type*} {n : ℕ} (records : Fin n → α)
    (decode : α → Option β) (expected : Fin n → Option β)
    (h : ∀ i, decode (records i) = expected i) :
    (List.ofFn records).filterMap decode = (List.ofFn expected).filterMap id := by
  have hFunctions : decode ∘ records = expected := funext h
  calc
    _ = ((List.ofFn records).map decode).filterMap id := by
      simp only [List.filterMap_map, Function.id_comp]
    _ = _ := by rw [List.map_ofFn, hFunctions]

/-- Stable removal of inactive slots reproduces the reference real-root list. -/
theorem NeffRealSplitShape.filterMap_records (s : NeffRealSplitShape) (p : GaussianScaledPolynomial)
    (records : Fin s.leafCount → Option GaussianFraction)
    (h : ∀ i, (records i).map (fun z => z.value.re) = s.leaf p i) :
    (List.ofFn records).filterMap (fun r => r.map (fun z => z.value.re)) =
      s.budget.realRootList (s.polynomial p) := by
  let q := s.polynomial p
  let L := paddedBinaryLayer (neffPaddedChildren s.budget.split) q s.treeDepth
  have hLen : L.length = s.leafCount := paddedBinaryLayer_length _ _ _
  have hDecoded := filterMap_ofFn_decoded (n := s.leafCount) (β := ℚ)
    records (fun r => r.map (fun z => z.value.re)) (s.leaf p) h
  rw [hDecoded]
  change (List.ofFn (fun i : Fin s.leafCount => neffLinearLeaf (L.getD i.val 1))).filterMap id =
    neffSplitLeaves s.budget.split s.treeDepth q
  rw [filterMap_ofFn_getD L 1 hLen, neffSplitLeaves_eq_padded]

/-- The number of valid records fits the original degree bound, even when the padded layer is
larger. -/
theorem NeffRealSplitShape.active_count_le (s : NeffRealSplitShape) (p : GaussianScaledPolynomial)
    (records : Fin s.leafCount → Option GaussianFraction)
    (h : ∀ i, (records i).map (fun z => z.value.re) = s.leaf p i)
    {radius separation : ℝ} (hGuard : s.budget.Guard radius separation)
    (hValid : s.budget.Valid radius separation (s.polynomial p)) :
    ((List.ofFn records).filterMap id).length ≤ s.budget.initialDegree := by
  let r := s.budget.realRootList (s.polynomial p)
  have hMatch := s.budget.realRootList_accuracy hGuard hValid
  have hCard := Multiset.card_eq_card_of_rel hMatch
  simp only [Multiset.coe_card, List.length_map] at hCard
  have hLen : ((List.ofFn records).filterMap id).length = r.length := by
    have hList := s.filterMap_records p records h
    have hCompact : ((List.ofFn records).filterMap id).map (fun z => z.value.re) =
        (List.ofFn records).filterMap (fun r => r.map (fun z => z.value.re)) := by
      rw [List.map_filterMap]
      rfl
    rw [← List.length_map (f := fun z : GaussianFraction => z.value.re), hCompact, hList]
  rw [hLen, ← hCard]
  have hD : ((s.polynomial p).map (Rat.castHom ℝ)).natDegree ≤ (s.polynomial p).natDegree :=
    Polynomial.natDegree_map_le
  exact (Polynomial.card_roots' _).trans (hD.trans hValid.degree_le)

end RelativizedClasses
