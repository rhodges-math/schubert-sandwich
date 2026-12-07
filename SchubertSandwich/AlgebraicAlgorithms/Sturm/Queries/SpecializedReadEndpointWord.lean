import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadDifference
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadFactors
import SchubertSandwich.LinearProgramming.Words.Basic

/-! # Exact signed output of a specialized endpoint query -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

private theorem sturmVariation_boundNonzero (signs : List Bool) :
    signVariation (signs.map some) ≤ signs.length - 1 := by
  induction signs using List.twoStepInduction with
  | nil => decide
  | singleton b => simp
  | cons_cons a b tail _ ih =>
    rw [List.map_cons, List.map_cons, signVariation_cons_pair]
    have ha : (if a = b then 0 else 1 : ℕ) ≤ 1 := by split <;> decide
    have hb := ih b
    simp only [List.length_cons, List.map_cons] at hb
    simp only [List.length_cons]
    omega

/-- Only triples within the active degrees contribute to an endpoint sign. -/
theorem sturmEndpointFeed_factor_congr {N : ℕ} (degrees : List ℕ) (left right : SignType)
    (negative : Bool) (factor other : ℕ → SignType)
    (h : ∀ j, j + 2 < degrees.length → factor j = other j) :
    sturmEndpointFeed (N := N) degrees left right factor negative =
      sturmEndpointFeed degrees left right other negative := by
  funext i
  unfold sturmEndpointFeed
  by_cases hi : i.val < degrees.length
  · have he : sturmLeadingSign left right factor i.val = sturmLeadingSign left right other
      i.val := by
      unfold sturmLeadingSign
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hd := Nat.mod_add_div i.val 2
      exact h _ (by omega)
    rw [ite_eq_left hi, ite_eq_left hi, he]
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- The signed difference fits the word that stores the variation counts. -/
theorem sturmVariationDifference_fits {q : ℕ} (left right : Fin (2 ^ q) → Option Bool) :
    LinearProgramming.Fits (2 ^ q)
      ((signVariation (List.ofFn left) : ℤ) - signVariation (List.ofFn right)) := by
  have hLen (l : List (Option Bool)) : signVariation l ≤ l.length - 1 := by
    have h : signVariation l = signVariation ((l.filterMap id).map some) := by
      simp only [signVariation, List.filterMap_map, Function.id_comp, List.filterMap_some]
    rw [h]
    exact (sturmVariation_boundNonzero _).trans (Nat.sub_le_sub_right (List.length_filterMap_le
      _ l) _)
  have hL := hLen (List.ofFn left)
  have hR := hLen (List.ofFn right)
  simp only [List.length_ofFn] at hL hR
  have hb : (2 ^ q - 1 : ℕ) < 2 ^ (2 ^ q - 1) := Nat.lt_two_pow_self
  have hb' : ((2 ^ q - 1 : ℕ) : ℤ) < 2 ^ (2 ^ q - 1) := by exact_mod_cast hb
  change |(signVariation (List.ofFn left) : ℤ) - signVariation (List.ofFn right)| < 2 ^ (2 ^ q - 1)
  apply (abs_lt).mpr
  have hL' : (signVariation (List.ofFn left) : ℤ) ≤ ((2 ^ q - 1 : ℕ) : ℤ) := by exact_mod_cast hL
  have hR' : (signVariation (List.ofFn right) : ℤ) ≤ ((2 ^ q - 1 : ℕ) : ℤ) := by exact_mod_cast hR
  omega

end RelativizedClasses
