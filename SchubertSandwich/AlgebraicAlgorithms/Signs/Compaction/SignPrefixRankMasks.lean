import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignPrefixGram
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignBankPrefix
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelDegreeDirectory

/-! # Parallel one-hot degrees of the reversed Gram polynomials -/

namespace RelativizedClasses

open Matrix Polynomial Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Form the modular Gram matrix restricted to the active leading square. -/
def signPrefixGramMatrix {q m : ℕ} (h : m ≤ 2 ^ q) (A : MatrixWord q)
    (keep : Fin (2 ^ q) → Bool) (k : Fin (2 ^ q)) : Matrix (Fin m) (Fin m) (Word q) :=
  let B := signPrefixMatrix m k.val A keep
  PolynomialSystems.Berkowitz.restrictMatrixWord (B.transpose * B) h

/-- Each block contains a complete dense characteristic coefficient array. -/
abbrev signPrefixCoefficientBank (q m : ℕ) : LayerSchedule :=
  let D := PolynomialSystems.Berkowitz.berkowitzDenseCoefficients q m
  (signPrefixGramBank q m).routeInto (D.replicate (2 ^ q))
    (signBankPrefixRoute (flatMatrixProduct q).width D)

/-- Read the packed coefficients of the reversed characteristic polynomial of the selected prefix
Gram matrix. -/
theorem signPrefixCoefficientBank_bit {q m : ℕ} (h : m + 1 ≤ 2 ^ q) (A : MatrixWord q)
    (keep : Fin (2 ^ q) → Bool) (k : Fin (2 ^ q)) (i : Fin (2 ^ q * 2 ^ q)) :
    (signPrefixCoefficientBank q m).contents (signPrefixInputs A keep)
      (signPrefixCoefficientBank q m).depth
      (k.val * (PolynomialSystems.Berkowitz.berkowitzDenseCoefficients q m).width + i.val) =
    polynomialPrefixBits (signPrefixGramMatrix ((Nat.le_succ m).trans h) A keep k).charpolyRev
      i := by
  let D := PolynomialSystems.Berkowitz.berkowitzDenseCoefficients q m
  let G (j : Fin (2 ^ q)) := signPrefixMatrix m j.val A keep
  let data : Fin (2 ^ q) → Fin D.literalCount → Bool :=
    fun j => matrixWordBits ((G j).transpose * G j)
  have hRead (j : Fin (2 ^ q)) (bit : Fin D.literalCount) :
      (signPrefixGramBank q m).contents (signPrefixInputs A keep) (signPrefixGramBank q m).depth
        (j.val * (flatMatrixProduct q).width + bit.val) = data j bit :=
    signPrefixGramBank_bit A keep j bit
  let bit : Fin D.width := i.castLE D.resultCount_le
  have he := signBankPrefixRoute_contents (source := signPrefixGramBank q m)
    (stride := (flatMatrixProduct q).width)
    (signPrefixInputs A keep) data hRead k bit
  refine he.trans ?_
  change D.contents (data k) D.depth i.val = _
  rw [← D.eval_eq_contents _ i]
  obtain ⟨degree, j, hi⟩ := exists_block_address i
  have hi' : i = polynomialPrefixAddress degree j := Fin.ext hi
  rw [hi', polynomialPrefixBits_at]
  exact PolynomialSystems.Berkowitz.berkowitzDenseCoefficients_eval h ((G k).transpose * G
    k) degree j

/-- Select the highest nonzero coefficient of every reversed polynomial. -/
abbrev signPrefixRankMasks (q m : ℕ) : LayerSchedule :=
  let D := parallelDegreeMask q
  (signPrefixCoefficientBank q m).routeInto (D.replicate (2 ^ q))
    (signBankPrefixRoute (PolynomialSystems.Berkowitz.berkowitzDenseCoefficients q m).width D)

private theorem charpolyRev_word_ne_zero {q m : ℕ} (M : Matrix (Fin m) (Fin m) (Word q)) :
    M.charpolyRev ≠ 0 := by
  let _ : Fact (1 < (2 : ℕ) ^ 2 ^ q) := ⟨Nat.one_lt_pow (Nat.two_pow_pos q).ne' (by decide)⟩
  have hd : M.charpoly.natDegree = m := by simp
  have hCoeff : M.charpolyRev.coeff 0 = 1 := by
    rw [PolynomialSystems.Berkowitz.revCoeff_eq M (Nat.zero_le _), Nat.sub_zero]
    exact (congrArg (fun k => M.charpoly.coeff k) hd.symm).trans
      (coeff_natDegree.trans M.charpoly_monic)
  intro hz
  rw [hz, coeff_zero] at hCoeff
  exact zero_ne_one hCoeff

/-- Exactly the degree address is selected inside each block. -/
theorem signPrefixRankMasks_bit {q m : ℕ} (h : m + 1 ≤ 2 ^ q) (A : MatrixWord q)
    (keep : Fin (2 ^ q) → Bool) (k degree : Fin (2 ^ q)) :
    (signPrefixRankMasks q m).contents (signPrefixInputs A keep)
      (signPrefixRankMasks q m).depth (k.val * (parallelDegreeMask q).width + degree.val) =
    decide (degree.val = (signPrefixGramMatrix ((Nat.le_succ m).trans h) A keep
      k).charpolyRev.natDegree) := by
  let h' := (Nat.le_succ m).trans h
  let D := parallelDegreeMask q
  let G := signPrefixGramMatrix h' A keep
  let data : Fin (2 ^ q) → Fin D.literalCount → Bool := fun j => polynomialPrefixBits
    (G j).charpolyRev
  have hRead (j : Fin (2 ^ q)) (bit : Fin D.literalCount) :
      (signPrefixCoefficientBank q m).contents (signPrefixInputs A keep)
        (signPrefixCoefficientBank q m).depth
        (j.val * (PolynomialSystems.Berkowitz.berkowitzDenseCoefficients q m).width + bit.val)
          = data j bit :=
    signPrefixCoefficientBank_bit h A keep j bit
  let bit : Fin D.width := degree.castLE D.resultCount_le
  have he := signBankPrefixRoute_contents (source := signPrefixCoefficientBank q m)
    (stride := (PolynomialSystems.Berkowitz.berkowitzDenseCoefficients q m).width)
    (signPrefixInputs A keep) data hRead k bit
  refine he.trans ?_
  change D.contents _ D.depth degree.val = _
  rw [← D.eval_eq_contents _ degree]
  exact parallelDegreeMask_eval _ (charpolyRev_word_ne_zero (G k))
    ((PolynomialSystems.Berkowitz.revDegree_le (G k)).trans_lt (Nat.lt_of_succ_le h)) degree

/-- Compute the directory for all prefix Gram characteristic-polynomial coefficients. -/
theorem signPrefixCoefficientBankDirectory {q m : List Bool → ℕ} (hq : UnaryFn q)
    (hm : DirectoryNat m) : LayerDirectory (fun x => signPrefixCoefficientBank (q x) (m x)) := by
  let D := PolynomialSystems.Berkowitz.berkowitzDenseCoefficientsDirectory hq hm
  exact (signPrefixGramBankDirectory hq hm).routeInto (D.replicate (DirectoryNat.twoPow hq))
    (signBankPrefixRouter D (PolynomialSystems.Berkowitz.flatMatrixProductDirectory hq).width)

/-- Compute the directory for converting each prefix characteristic polynomial into its one-hot
degree mask. -/
theorem signPrefixRankMasksDirectory {q m : List Bool → ℕ} (hq : UnaryFn q)
    (hm : DirectoryNat m) : LayerDirectory (fun x => signPrefixRankMasks (q x) (m x)) := by
  let D := parallelDegreeMaskDirectory hq
  exact (signPrefixCoefficientBankDirectory hq hm).routeInto (D.replicate (DirectoryNat.twoPow hq))
    (signBankPrefixRouter D (PolynomialSystems.Berkowitz.berkowitzDenseCoefficientsDirectory
      hq hm).width)

end RelativizedClasses
