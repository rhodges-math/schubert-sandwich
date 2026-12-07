import SchubertSandwich.Paper.IntegerCoefficientAssembly

/-!
# Polynomial-time integer affine arithmetic

Coordinate averages require only a branch on the row/column order and integer additions.
The marker requires two bounded diagonal sums at the same working width.
-/

namespace Sandwich

open CompactIncidence Complexity LinearProgramming

/-- Integer target-coordinate numerators are polynomial-time from the needed entry queries. -/
theorem integerHermitianNumerator_wordFn {W I J : List Bool → ℕ}
    {Re Im : List Bool → ℕ → ℕ → ℤ}
    (hW : UnaryFn W) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hdiag : WordFn W fun z => Im z (I z) (I z))
    (him : WordFn W fun z => Im z (I z) (J z))
    (him' : WordFn W fun z => Im z (J z) (I z))
    (hre : WordFn W fun z => Re z (I z) (J z))
    (hre' : WordFn W fun z => Re z (J z) (I z)) :
    WordFn W fun z => integerHermitianNumerator (Re z) (Im z) (I z) (J z) :=
  WordFn.ite (FPPred.eq hI hJ) ((WordFn.const hW 2).mul hdiag)
    (WordFn.ite (FPPred.lt hJ hI) (him.add him') (hre.sub hre'))

/-- Both matrix coordinates of a packed Hermitian entry have unary polynomial output. -/
theorem unaryFn_hermitianCoordinateDecode {N K : List Bool → ℕ}
    (hN : UnaryFn N) (hK : UnaryFn K) :
    UnaryFn (fun z => (hermitianCoordinateDecode (N z) (K z)).1) ∧
    UnaryFn (fun z => (hermitianCoordinateDecode (N z) (K z)).2) := by
  have hrow : UnaryFn (fun z => hermitianCoordinateRow (N z) (K z)) := by
    have hindex := UnaryFn.index
    have htest := FPPred.le ((hindex.add (UnaryFn.const 1)).mul hindex)
      ((hK.sub hN).comp pairFst_mem_FP)
    exact (hN.count htest).of_eq fun z => by
      simp only [hermitianCoordinateRow, List.length_replicate, pairFst_pair, pairSnd_pair]
  have hoff := (hK.sub hN).sub (hrow.mul (hrow.sub (UnaryFn.const 1)))
  have hdiag := FPPred.lt hK hN
  have heven := FPPred.eq (hoff.mod (UnaryFn.const 2)) (UnaryFn.const 0)
  have hhalf := hoff.div (UnaryFn.const 2)
  refine ⟨(UnaryFn.ite hdiag hK (UnaryFn.ite heven hrow hhalf)).of_eq ?_,
    (UnaryFn.ite hdiag hK (UnaryFn.ite heven hhalf hrow)).of_eq ?_⟩
  all_goals
    intro z
    unfold hermitianCoordinateDecode
    split
    · rfl
    · dsimp only
      split <;> rfl

/-- The sole natural target-row decoder and Hermitian numerator are polynomial-time. -/
theorem integerTargetNumerator_wordFn {W N R : List Bool → ℕ}
    {Re Im : List Bool → Bool → ℕ → ℕ → ℤ}
    (hW : UnaryFn W) (hN : UnaryFn N) (hR : UnaryFn R)
    (hRe : ∀ (b : Bool) (I J : List Bool → ℕ), UnaryFn I → UnaryFn J →
      WordFn W fun z => Re z b (I z) (J z))
    (hIm : ∀ (b : Bool) (I J : List Bool → ℕ), UnaryFn I → UnaryFn J →
      WordFn W fun z => Im z b (I z) (J z)) :
    WordFn W fun z => integerTargetNumerator (N z) (Re z) (Im z) (R z) := by
  have hn₂ := hN.mul hN
  obtain ⟨hi, hj⟩ := unaryFn_hermitianCoordinateDecode hN (hR.mod hn₂)
  have hthird := (FPPred.eq (hR.div hn₂) (UnaryFn.const 0)).not
  have hselect (F : List Bool → Bool → ℕ → ℕ → ℤ)
      (hF : ∀ (b : Bool) (I J : List Bool → ℕ), UnaryFn I → UnaryFn J →
        WordFn W fun z => F z b (I z) (J z))
      {I J : List Bool → ℕ} (hI : UnaryFn I) (hJ : UnaryFn J) :
      WordFn W fun z => F z (decide (R z / (N z * N z) ≠ 0)) (I z) (J z) := by
    apply (WordFn.ite hthird (hF true I J hI hJ) (hF false I J hI hJ)).of_eq
    intro z
    by_cases h : R z / (N z * N z) = 0
    · simp only [h, ne_eq, not_true_eq_false, decide_false, ite_false]
    · simp only [h, ne_eq, not_false_eq_true, decide_true, ite_true]
  exact integerHermitianNumerator_wordFn hW hi hj
    (hselect Im hIm hi hi) (hselect Im hIm hi hj) (hselect Im hIm hj hi)
    (hselect Re hRe hi hj) (hselect Re hRe hj hi)

/-- Trace value and derivative numerators are polynomial-time from two diagonal entry streams. -/
theorem integerTraceJetNumerator_wordFn {W N A C : List Bool → ℕ}
    {Re : List Bool → Bool → ℕ → ℕ → ℤ}
    (hW : UnaryFn W) (hN : UnaryFn N) (hA : UnaryFn A) (hC : UnaryFn C)
    (hfirst : WordFn (fun y => W (pairFst y)) fun y =>
      Re (pairFst y) false (pairSnd y).length (pairSnd y).length)
    (hsecond : WordFn (fun y => W (pairFst y)) fun y =>
      Re (pairFst y) true (pairSnd y).length (pairSnd y).length) :
    WordFn W fun z => integerTraceJetNumerator (N z) (A z) (C z) (Re z) := by
  have hconstant := ((WordFn.const hW 4).mul (WordFn.ofNat hW hN)).mul_pow
    (hA.add (UnaryFn.const 2))
  have hvalue := WordFn.ite (FPPred.eq hC (UnaryFn.const 0)) hconstant (WordFn.zero hW)
  exact (hvalue.sub ((WordFn.const hW 4).mul (WordFn.sum hW hN hfirst))).sub
    ((WordFn.const hW 4).mul (WordFn.sum hW hN hsecond))

/-- The common integer marker value numerator is polynomial-time from its diagonal streams. -/
theorem integerTraceMarkerNumerator_wordFn {W N A : List Bool → ℕ}
    {Re : List Bool → Bool → ℕ → ℕ → ℤ}
    (hW : UnaryFn W) (hN : UnaryFn N) (hA : UnaryFn A)
    (hfirst : WordFn (fun y => W (pairFst y)) fun y =>
      Re (pairFst y) false (pairSnd y).length (pairSnd y).length)
    (hsecond : WordFn (fun y => W (pairFst y)) fun y =>
      Re (pairFst y) true (pairSnd y).length (pairSnd y).length) :
    WordFn W fun z => integerTraceMarkerNumerator (N z) (A z) (Re z) :=
  integerTraceJetNumerator_wordFn (Re := Re) hW hN hA (UnaryFn.const 0) hfirst hsecond

end Sandwich
