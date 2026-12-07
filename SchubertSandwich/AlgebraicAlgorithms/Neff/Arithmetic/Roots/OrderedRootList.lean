import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.MultisetMatching
import Mathlib.Data.List.Forall2
import Mathlib.FieldTheory.Separable

/-! # Put the exact real roots in the fixed order of the rational estimates -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- A multiset matching can be written in the order of the given second list. -/
theorem exists_orderedLeft_of_multisetRel {α β : Type*} {r : α → β → Prop}
    {s : Multiset α} {t : List β} (h : Multiset.Rel r s (t : Multiset β)) :
    ∃ l : List α, (l : Multiset α) = s ∧ List.Forall₂ r l t := by
  induction t generalizing s with
  | nil =>
    have hs : s = 0 := Multiset.rel_zero_right.mp h
    exact ⟨[], hs.symm, List.Forall₂.nil⟩
  | cons b t ih =>
    change Multiset.Rel r s (b ::ₘ (t : Multiset β)) at h
    obtain ⟨a, rest, hab, hrest, hs⟩ := Multiset.rel_cons_right.mp h
    obtain ⟨l, hl, hlt⟩ := ih hrest
    refine ⟨a :: l, ?_, List.Forall₂.cons hab hlt⟩
    change a ::ₘ (l : Multiset α) = s
    rw [hl, hs]

/-- The approximate leaves admit a matching exact real-root array in their
own order. The exact array has no repeated values for a separable input. -/
theorem exists_realRootArray_of_matchedList {p : ℝ[X]} (hsep : p.Separable)
    (estimates : List ℚ) {ε : ℝ}
    (h : Multiset.Rel (fun x y : ℝ => |x - y| ≤ ε) p.roots
      (estimates.map (Rat.castHom ℝ) : Multiset ℝ)) :
    ∃ values : Fin estimates.length → ℝ,
      (List.ofFn values : Multiset ℝ) = p.roots ∧ Function.Injective values ∧
        ∀ i, |(estimates.get i : ℝ) - values i| ≤ ε := by
  classical
  obtain ⟨l, hl, hmatch⟩ := exists_orderedLeft_of_multisetRel h
  have hlen : l.length = estimates.length := hmatch.length_eq.trans (by simp)
  let values : Fin estimates.length → ℝ := fun i => l.get (Fin.cast hlen.symm i)
  have hlist : List.ofFn values = l := (List.ofFn_congr hlen l.get).symm.trans (List.ofFn_get l)
  have hvalues : (List.ofFn values : Multiset ℝ) = p.roots := by rwa [hlist]
  have hn := nodup_roots hsep
  rw [← hvalues] at hn
  refine ⟨values, hvalues, List.nodup_ofFn.mp hn, fun i => ?_⟩
  have hi : i.val < (estimates.map (Rat.castHom ℝ)).length := by
    rw [List.length_map]
    exact i.isLt
  have he := hmatch.get (i := i.val) (by rw [hlen]; exact i.isLt) hi
  rw [abs_sub_comm]
  change |l.get (Fin.cast hlen.symm i) - (estimates.get i : ℝ)| ≤ ε
  simpa only [List.get_eq_getElem, List.getElem_map, Rat.coe_castHom, Fin.val_cast] using he

end PolynomialSystems
