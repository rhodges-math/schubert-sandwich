import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Fold
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.BlockState

/-! # Truth on the full augmented sign profile -/

namespace PolynomialSystems

open MvPolynomial RelativizedClasses

variable {blocks : List RealBlock} {block : RealBlock}

/-- The entry order is the state's stored family, including all appended tests. -/
noncomputable def BlockState.signVector (S : BlockState blocks)
    (x : Fin (quantifiedVariableCount blocks + 1) → ℝ) : Fin S.tests → SignType :=
  fun i => SignType.sign (eval₂ (Int.castRingHom ℝ) x (S.polynomial i))

/-- A deterministic truth read is exact at every realized sign profile. -/
def BlockState.SignTruth (S : BlockState blocks) (read : (Fin S.tests → SignType) → Bool) : Prop :=
  ∀ x, read (S.signVector x) = true ↔ S.truth x

/-- Specialize all current state tests at the fixed base point. -/
noncomputable def BlockState.lastFiberPolynomials (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ) :
    Fin S.tests → MvPolynomial (Fin block.2) ℝ :=
  samplingSpecialize (fun j => splitBlockPolynomial (prefixBlockEquiv blocks block)
    (S.polynomial j)) base

/-- Evaluating the last-block fibre polynomials gives the full sign vector at the combined fibre and
base point. -/
theorem BlockState.lastFiberSignVector (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ) (fiber : Fin block.2 → ℝ) :
    (fun i => SignType.sign (aeval fiber (S.lastFiberPolynomials base i))) =
      S.signVector (Sum.elim fiber base ∘ prefixBlockEquiv blocks block) := by
  funext i
  exact congrArg SignType.sign (aeval_splitBlockPolynomial (prefixBlockEquiv blocks block)
    (S.polynomial i) base fiber)

/-- Substituting the base point into the last block preserves the original total-degree upper
bound. -/
theorem BlockState.lastFiberDegree_le (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    {B : ℕ} (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ B) (i : Fin S.tests) :
    (S.lastFiberPolynomials base i).totalDegree ≤ B :=
  (totalDegree_map_le _ _).trans ((splitBlockPolynomial_totalDegree_le _ _).trans (hDegree i))

/-- The existing named-root reduction turns the recovered finite fold into exact block truth. -/
theorem BlockState.lastFold_eq_true (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    {d capacity : ℕ} (hd : 1 < d) (he : Even d)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (truth : (Fin S.tests → SignType) → Bool) (hTruth : S.SignTruth truth)
    (read : SamplingShape S.tests block.2 d → ℕ → Bool)
    (hRead : ∀ s, SamplingRecoveredRows (S.lastFiberPolynomials base) s capacity (read s)) :
    samplingRecoveredTruthFold block.1 read capacity truth = true ↔
      (S.eliminateLastAugmented d hd he hDegree).truth base := by
  let g := S.lastFiberPolynomials base
  let P := fun fiber => S.truth (Sum.elim fiber base ∘ prefixBlockEquiv blocks block)
  have hG (i : Fin S.tests) : (g i).totalDegree ≤ d :=
    (S.lastFiberDegree_le base hDegree i).trans (Nat.sub_le _ _)
  have hPoint (r : UsableChartRoot g d) :
      truth (fun i => SignType.sign (aeval (r.point g) (g i))) = true ↔ P (r.point g) := by
    change truth (fun i => SignType.sign (aeval (r.point g) (S.lastFiberPolynomials base i)))
      = true ↔ _
    rw [S.lastFiberSignVector base (r.point g)]
    exact hTruth _
  change _ ↔ block.1.holds P
  refine (samplingTruthFold_iff_usableRoots g he hG block.1 read hRead truth).trans ?_
  have hRoot := S.holds_iff_usableChartRoots base hd he hDegree
  change block.1.holds P ↔ (match block.1 with
    | .exists' => ∃ r : UsableChartRoot g d, P (r.point g)
    | .forall' => ∀ r : UsableChartRoot g d, P (r.point g)) at hRoot
  refine Iff.trans ?_ hRoot.symm
  cases block.1 <;> simp only [hPoint]

end PolynomialSystems
