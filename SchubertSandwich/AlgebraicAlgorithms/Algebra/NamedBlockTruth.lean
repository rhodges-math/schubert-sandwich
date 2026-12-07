import SchubertSandwich.AlgebraicAlgorithms.Algebra.NamedChartRoots
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.RefinedSignComponents

/-! # Test a quantifier on the usable root names at a fixed base point -/

namespace PolynomialSystems

open MvPolynomial Set

variable {blocks : List RealBlock} {block : RealBlock}

/-- After fixing the base, a sign-component invariant of the total space restricts to the fiber. -/
theorem BlockState.fiberSignInvariant (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ) :
    let E := prefixBlockEquiv blocks block
    let g := fun i => map (samplingBaseEval base) (splitBlockPolynomial E (S.polynomial i))
    ConstantOnSignComponents (fun i x => aeval x (g i)) (fun x => S.truth (Sum.elim x base
      ∘ E)) := by
  intro E g x y hy
  let F (z : Fin block.2 → ℝ) := Sum.elim z base ∘ E
  let A := {z : Fin block.2 → ℝ | ∀ i, SignType.sign (aeval z (g i)) = SignType.sign
    (aeval x (g i))}
  let B := {z : Fin (quantifiedVariableCount (blocks ++ [block]) + 1) → ℝ |
    ∀ i, SignType.sign (eval₂ (Int.castRingHom ℝ) z (S.polynomial i)) =
    SignType.sign (eval₂ (Int.castRingHom ℝ) (F x) (S.polynomial i))}
  have hF : Continuous F := by
    apply continuous_pi
    intro j
    change Continuous (fun z : Fin block.2 → ℝ => Sum.elim z base (E j))
    rcases E j with k | k
    · exact continuous_apply k
    · exact continuous_const
  have hMap (z : Fin block.2 → ℝ) (i : Fin S.tests) :
      aeval z (g i) = eval₂ (Int.castRingHom ℝ) (F z) (S.polynomial i) :=
    aeval_splitBlockPolynomial E (S.polynomial i) base z
  have hsub : F '' A ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩ i
    rw [← hMap z i, ← hMap x i]
    exact hz i
  have hx : x ∈ A := fun _ => rfl
  have hIm := hF.continuousOn.image_connectedComponentIn_subset hx (mem_image_of_mem F hy)
  exact S.invariant (F x) (F y) (connectedComponentIn_mono _ hsub hIm)

/-- The exact tree reduction for one block uses the root names from all of its charts. -/
theorem BlockState.holds_iff_usableChartRoots (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    {d : ℕ} (hd : 1 < d) (he : Even d) (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1) :
    let E := prefixBlockEquiv blocks block
    let g := fun i => map (samplingBaseEval base) (splitBlockPolynomial E (S.polynomial i))
    let P := fun x => S.truth (Sum.elim x base ∘ E)
    block.1.holds P ↔ match block.1 with
      | .exists' => ∃ r : UsableChartRoot g d, P (r.point g)
      | .forall' => ∀ r : UsableChartRoot g d, P (r.point g) := by
  intro E g P
  have hG (i : Fin S.tests) : (g i).totalDegree ≤ d - 1 :=
    (totalDegree_map_le _ _).trans ((splitBlockPolynomial_totalDegree_le E _).trans (hDegree i))
  have h := holds_iff_for_sampleBlockPoints g hd he hG P (S.fiberSignInvariant base) block.1
  refine h.trans ?_
  cases block.1
  · constructor
    · rintro ⟨x, hx, hP⟩
      obtain ⟨r, rfl⟩ := (mem_sampleBlockPoints_iff_chartRoot g x).mp hx
      exact ⟨r, hP⟩
    · rintro ⟨r, hr⟩
      exact ⟨r.point g, (mem_sampleBlockPoints_iff_chartRoot g _).mpr ⟨r, rfl⟩, hr⟩
  · constructor
    · intro hP r
      exact hP _ ((mem_sampleBlockPoints_iff_chartRoot g _).mpr ⟨r, rfl⟩)
    · intro hP x hx
      obtain ⟨r, rfl⟩ := (mem_sampleBlockPoints_iff_chartRoot g x).mp hx
      exact hP r

end PolynomialSystems
