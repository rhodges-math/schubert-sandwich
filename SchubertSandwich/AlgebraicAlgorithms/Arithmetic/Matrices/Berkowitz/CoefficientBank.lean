import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.ToeplitzWires

/-! # Multiply the encoded Toeplitz factors to obtain the characteristic coefficients -/

namespace PolynomialSystems.Berkowitz

open RelativizedClasses Matrix

/-- The high address chooses one Toeplitz factor. -/
def toeplitzBankRoute (q n wire : ℕ) : AddressedGate :=
  let W := (flatMatrixProduct q).width
  matrixOperandGate q (toeplitzFactorGate q n (wire / W)) (wire % W)

/-- Route the signed columns into a balanced product of padded Toeplitz factors. -/
abbrev berkowitzCoefficientBank (q n : ℕ) : LayerSchedule :=
  (berkowitzColumnGrid q n).routeInto (matrixProductBank q q) (toeplitzBankRoute q n)

private theorem toeplitzBankRoute_packed {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q) :
    (fun i : Fin (matrixProductBank q q).literalCount => (toeplitzBankRoute q n i.val).eval
      ((berkowitzColumnGrid q n).contents (matrixWordBits A) (berkowitzColumnGrid q n).depth)) =
      matrixProductBankInputs (packedToeplitzFactor A hn) := by
  funext i
  let read := (berkowitzColumnGrid q n).contents (matrixWordBits A) (berkowitzColumnGrid q n).depth
  let W := (flatMatrixProduct q).width
  let F := packedToeplitzFactor A hn
  have he := matrixOperandGate_eval (F (i.val / W)) read (toeplitzFactorGate q n (i.val / W))
    (toeplitzFactorGate_eval A hn (i.val / W)) (i.val % W)
  change (matrixOperandGate q (toeplitzFactorGate q n (i.val / W)) (i.val % W)).eval read = _
  rw [he]
  have h := matrixProductBankInput_at_zero F (t := q) i
  dsimp only at h
  conv_rhs at h => rw [LayerSchedule.contents, dite_eq_left i.isLt]
  exact h

private theorem prod_padded_getD {T : Type*} [Monoid T] (xs : List T) (l : ℕ) (hl : xs.length ≤ l) :
    ((List.range l).map (fun i => xs.getD i 1)).prod = xs.prod := by
  induction xs generalizing l with
  | nil =>
    simp only [List.getD_nil, List.prod_nil]
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, mul_one, ih (Nat.zero_le _)]
  | cons a xs ih =>
    cases l with
    | zero =>
      simp only [List.length_cons] at hl
      omega
    | succ l =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons, List.getD_cons_zero,
        List.prod_cons]
      apply congrArg (a * ·)
      exact ih l (Nat.le_of_succ_le_succ hl)

/-- The padded Toeplitz factor product is the embedded Berkowitz product for the active square
restriction. -/
theorem packedToeplitzFactor_prod {q n : ℕ} (A : MatrixWord q) (h : n + 1 ≤ 2 ^ q) :
    let hn := (Nat.le_succ n).trans h
    let M := restrictMatrixWord A hn
    let e := finCongr (Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.two_pow_pos q)))
    ((List.range (2 ^ q)).map (packedToeplitzFactor A hn)).prod =
      (Matrix.reindexRingEquiv _ e) (zeroPadded (2 ^ q - 1 + 1) (product n M)) := by
  dsimp only
  let hn := (Nat.le_succ n).trans h
  let M := restrictMatrixWord A hn
  let e := finCongr (Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.two_pow_pos q)))
  let F := Matrix.reindexRingEquiv (ZMod (2 ^ (2 ^ q))) e
  have hFactors (r : ℕ) : packedToeplitzFactor A hn r =
      F ((paddedFactors (2 ^ q - 1) n M).getD r 1) := by
    change F (indexedToeplitzFactor (2 ^ q - 1) M r) = _
    rw [indexedToeplitzFactor_eq_getD]
  change ((List.range (2 ^ q)).map (packedToeplitzFactor A hn)).prod =
    F (zeroPadded (2 ^ q - 1 + 1) (product n M))
  have hFun : packedToeplitzFactor A hn = F ∘ (fun r => (paddedFactors (2 ^ q - 1) n M).getD r 1) :=
    funext hFactors
  rw [hFun, ← List.map_map, ← map_list_prod]
  rw [prod_padded_getD _ _ (by simpa only [paddedFactors_length] using h)]
  rw [paddedFactors_prod M (by omega)]

/-- The first column of the final matrix holds all reversed coefficients. -/
theorem berkowitzCoefficientBank_contents {q n : ℕ} (A : MatrixWord q) (h : n + 1 ≤ 2 ^ q)
    (i : Fin (n + 1)) (bit : Fin (2 ^ q)) :
    (berkowitzCoefficientBank q n).contents (matrixWordBits A) (berkowitzCoefficientBank q n).depth
      (matrixTerm (Fin.castLE h i) (0 : Fin (2 ^ q)) bit).val =
      modularBit (revCoefficients (restrictMatrixWord A ((Nat.le_succ n).trans h)) i) bit := by
  rw [LayerSchedule.routeInto_contents, toeplitzBankRoute_packed A ((Nat.le_succ n).trans h)]
  rw [← LayerSchedule.eval_eq_contents, matrixProductBank_eval, matrixWordBits_term]
  have hProd := packedToeplitzFactor_prod A h
  dsimp only at hProd
  rw [hProd]
  let M := restrictMatrixWord A ((Nat.le_succ n).trans h)
  have hi := i.isLt
  have hWidth : 2 ^ q - 1 + 1 = 2 ^ q := Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.two_pow_pos _))
  change modularBit (zeroPadded _ (product n M) (Fin.cast hWidth.symm (Fin.castLE h i))
    (Fin.cast hWidth.symm (0 : Fin (2 ^ q)))) bit = _
  simp only [zeroPadded, Matrix.of_apply, Fin.val_cast, Fin.val_castLE, Fin.val_zero,
    dite_eq_left hi]
  change modularBit (product n M i 0) bit = _
  rw [product_eq]

end PolynomialSystems.Berkowitz
