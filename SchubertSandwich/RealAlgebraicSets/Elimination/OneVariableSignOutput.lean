import SchubertSandwich.PolynomialSystems.Elimination.FiniteUnivariateSamples
import SchubertSandwich.PolynomialSystems.Elimination.UnivariateSignCells
import SchubertSandwich.PolynomialSystems.Elimination.SignVectorDNF
import SchubertSandwich.RealAlgebraicSets.Elimination.BlockSignInvariant

/-! # The accepted connected cells of the free variable give an integer DNF -/

namespace PolynomialSystems

open Polynomial

variable {ι : Type*} [Fintype ι]

private theorem map_iterate_derivative_int_real (p : Polynomial ℤ) (j : ℕ) :
    ((derivative^[j]) p).map (Int.castRingHom ℝ) = (derivative^[j]) (p.map (Int.castRingHom ℝ)) :=
      by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← derivative_map, ih]

/-- Refine the free-variable signs by the derivatives, test one point per
realized cell, and output the conjunctions for the accepted cells. -/
theorem exists_oneVariableSignOutput (p : ι → Polynomial ℤ) {D : ℕ}
    (hD : ∀ i, (p i).natDegree ≤ D) (truth : ℝ → Prop)
    (hTruth : ConstantOnSignComponents (fun i x => (p i).eval₂ (Int.castRingHom ℝ) x) truth) :
    ∃ output : RealQEOutput, (∀ x, output.holds x ↔ truth x) ∧
      output.length ≤ 2 * (Fintype.card ι * (D + 1) * D) + 2 ∧
      output.flatten.length ≤ (2 * (Fintype.card ι * (D + 1) * D) + 2) * (Fintype.card ι * (D +
        1)) ∧
      ∀ atom ∈ output.flatten, ∃ (i : ι) (j : Fin (D + 1)), atom.polynomial = (derivative^[j.val])
        (p i) := by
  classical
  let F := Int.castRingHom ℝ
  let q := fun i => (p i).map F
  let tests : ι × Fin (D + 1) → Polynomial ℤ := fun i => (derivative^[i.2.val]) (p i.1)
  let r := fun i => (tests i).map F
  let profiles (x : ℝ) := fun i => SignType.sign ((tests i).eval₂ F x)
  have hQ (i : ι) : (q i).natDegree ≤ D := natDegree_map_le.trans (hD i)
  have hR (i : ι × Fin (D + 1)) : (r i).natDegree ≤ D :=
    natDegree_map_le.trans ((natDegree_iterate_derivative _ _).trans ((Nat.sub_le _ _).trans (hD
      i.1)))
  have hProfile (x : ℝ) : profiles x = derivativeSignVector q D x := by
    funext i
    change SignType.sign ((tests i).eval₂ F x) = _
    rw [← eval_map]
    simp only [tests, F, q, map_iterate_derivative_int_real, derivativeSignVector]
  have hCell {x y : ℝ} (h : profiles y = profiles x) : truth x ↔ truth y := by
    have h := derivativeSignRegion_subset_component q hQ x
      (show derivativeSignVector q D y = derivativeSignVector q D x from by rwa [← hProfile,
        ← hProfile])
    exact hTruth x y (by simpa only [q, eval_map] using h)
  let samples := univariateSignSamples r
  let accepted := samples.filter truth
  let vectors := accepted.toList.map profiles
  let output := signVectorDNF tests vectors
  have hv : vectors.length ≤ 2 * (Fintype.card ι * (D + 1) * D) + 2 := by
    change (accepted.toList.map profiles).length ≤ _
    rw [List.length_map, Finset.length_toList]
    exact (Finset.card_filter_le _ _).trans (by
      simpa only [Fintype.card_prod, Fintype.card_fin] using univariateSignSamples_card_le r hR)
  refine ⟨output, fun x => ?_, (signVectorDNF_size tests vectors).1.trans_le hv, ?_, ?_⟩
  · change (signVectorDNF tests vectors).holds x ↔ truth x
    rw [signVectorDNF_holds_iff]
    change profiles x ∈ vectors ↔ truth x
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hx
      have ht : truth y := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
      exact (hCell he).mpr ht
    · intro hx
      obtain ⟨y, hy, hY⟩ := exists_univariateSignSample r x
      have hEq : profiles y = profiles x := by
        funext i
        simpa only [r, eval_map] using hY i
      exact List.mem_map.mpr ⟨y, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hy, (hCell hEq).mp
        hx⟩), hEq⟩
  · change (signVectorDNF tests vectors).flatten.length ≤ _
    rw [(signVectorDNF_size tests vectors).2, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hv
  · intro atom hAtom
    obtain ⟨clause, hClause, hA⟩ := List.mem_flatten.mp hAtom
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hClause
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA
    let j := (Fintype.equivFin (ι × Fin (D + 1))).symm i
    exact ⟨j.1, j.2, rfl⟩

end PolynomialSystems
