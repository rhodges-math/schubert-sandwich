import SchubertSandwich.RealAlgebraicSets.Elimination.ProjectBlockInvariant
import SchubertSandwich.PolynomialSystems.Elimination.LastQuantifierBlock
import SchubertSandwich.PolynomialSystems.Elimination.LastBlockEquiv

/-! # Successive projection of a fixed list of quantified blocks -/

namespace PolynomialSystems

open MvPolynomial

/-- The family and truth predicate after a prefix of elimination steps. -/
structure BlockState (blocks : List RealBlock) where
  /-- The number of polynomial sign tests. -/
  tests : ℕ
  /-- The polynomials tested in the remaining variables and the free variable. -/
  polynomial : Fin tests → MvPolynomial (Fin (quantifiedVariableCount blocks + 1)) ℤ
  /-- The truth predicate at this stage of elimination. -/
  truth : (Fin (quantifiedVariableCount blocks + 1) → ℝ) → Prop
  invariant : ConstantOnSignComponents
    (fun i x => eval₂ (Int.castRingHom ℝ) x (polynomial i)) truth

/-- Split out the last bound block while preserving the order of the base coordinates. -/
def prefixBlockEquiv (blocks : List RealBlock) (block : RealBlock) :
    Fin (quantifiedVariableCount (blocks ++ [block]) + 1) ≃
      Fin block.2 ⊕ Fin (quantifiedVariableCount blocks + 1) :=
  (finCongr (congrArg (· + 1) (quantifiedVariableCount_snoc blocks block))).trans
    (lastBlockEquiv (quantifiedVariableCount blocks) block.2)

/-- A single application of the connected-component projection invariant. -/
noncomputable def BlockState.eliminateLast {blocks : List RealBlock} {block : RealBlock}
    (S : BlockState (blocks ++ [block])) (d : ℕ) (hd : 1 < d) (he : Even d)
    (hG : ∀ i, (S.polynomial i).totalDegree ≤ d - 1) : BlockState blocks where
  tests := (samplingProjectionOrdinal S.tests block.2 d).size
  polynomial := projectedBlockFamily (prefixBlockEquiv blocks block) S.polynomial d
  truth := fun x => block.1.holds fun y => S.truth (Sum.elim y x ∘ prefixBlockEquiv blocks block)
  invariant := projectBlock_constantOnSignComponents (prefixBlockEquiv blocks block)
    S.polynomial hd he hG block.1 S.truth S.invariant

/-- Eliminating the last block preserves the meaning of the remaining prefix. -/
theorem BlockState.eliminateLast_holds {blocks : List RealBlock} {block : RealBlock}
    (S : BlockState (blocks ++ [block])) (d : ℕ) (hd : 1 < d) (he : Even d)
    (hG : ∀ i, (S.polynomial i).totalDegree ≤ d - 1) (x : ℝ) :
    quantifyRealBlocks blocks (S.eliminateLast d hd he hG).truth x =
      quantifyRealBlocks (blocks ++ [block]) S.truth x := by
  rw [quantifyRealBlocks_snoc]
  congr 1
  funext base
  change block.1.holds (fun fiber => S.truth (Sum.elim fiber base ∘ prefixBlockEquiv blocks
    block)) = _
  congr 1
  funext fiber
  congr 1
  change (Sum.elim fiber base ∘ lastBlockEquiv (quantifiedVariableCount blocks) block.2) ∘
    Fin.cast (congrArg (· + 1) (quantifiedVariableCount_snoc blocks block)) = _
  rw [lastBlockEquiv_apply_elim]

end PolynomialSystems
