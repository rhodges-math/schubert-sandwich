import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.Inactive
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.StationaryRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.PureRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.Read
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.PackedReadWord

/-! # Exact modular words of the flattened gradient equations -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev BasePolynomial (b : ℕ) := MvPolynomial (Fin b) ℤ

variable {n b : ℕ}

private theorem negativePurePowers_base_degree (d : ℕ) :
    (negativePurePowers d : MvPolynomial (Fin n) (BasePolynomial b)).totalDegree ≤ d := by
  rw [negativePurePowers, totalDegree_neg]
  apply totalDegree_finsetSum_le
  intro j _
  exact (isHomogeneous_X_pow j d).totalDegree_le

/-- The stationarity coefficient source feeds the negative pure-power deformation. -/
abbrev outerPencilFromStationary (S : LayerSchedule) (q n B d : ℕ) : LayerSchedule :=
  outerPencilBank S q n B (outerPurePencilGate q n B d)

/-- Read one gradient equation coefficient from the arithmetic bank. -/
theorem outerPencilFromStationary_coeff {q B d outer inner : ℕ} (hB : 1 < B)
    (hCap : B ^ (n + 1 + (b + 2)) ≤ 2 ^ q)
    (p : MvPolynomial (Fin n) (Polynomial (BasePolynomial b)))
    (hDegree : (flattenStationarity n b p).totalDegree < B) (hp : p.totalDegree < B)
    (hd : d < B)
    (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hRead : ∀ a : Fin (2 ^ q), ∀ bit : Fin (2 ^ q),
      S.contents input S.depth (a.val * 2 ^ q + bit.val) =
        modularBit ((radixWordPolynomial (q := q) B (flattenStationarity n b p)).coeff a.val) bit)
    (j : Fin n) (e : Fin n →₀ ℕ) (t : Option (Fin n) →₀ ℕ) (u : Fin b →₀ ℕ)
    (he : ∀ i, e i < B) (ht : ∀ i, t i < B) (ho : outer < B) (hi : inner < B) (hu : ∀ i, u i < B)
    (bit : Fin (2 ^ q)) :
    let C := outerPencilFromStationary S q n B d
    let position := outerPencilEquationPosition q B j e t outer inner u
    C.contents input C.depth (position * (productSchedule q).width + bit.val) =
      modularBit (((flatGradientEquations p (negativePurePowers d) j).coeff e).coeff
        (resultantFlatExponent t outer inner u) : Word q) bit := by
  intro C position
  let stationary := Polynomial.coeff (radixWordPolynomial (q := q) B (flattenStationarity n b p))
  let P (address : ℕ) : Word q := if address < 2 ^ q then stationary address else
    packedReadWord (fun k => S.contents input S.depth (address * 2 ^ q + k.val))
  have hP (address : ℕ) (bit : Fin (2 ^ q)) :
      S.contents input S.depth (address * 2 ^ q + bit.val) = modularBit (P address) bit := by
    by_cases h : address < 2 ^ q
    · simpa only [P, ite_eq_left h] using hRead ⟨address, h⟩ bit
    · change _ = modularBit (if address < 2 ^ q then stationary address else
        packedReadWord (fun k => S.contents input S.depth (address * 2 ^ q + k.val))) bit
      rw [ite_eq_right h, modularBit_packedReadWord]
  let Q := outerPurePencilValue (q := q) n B d
  let pos : Fin (outerPencilWords q n B) := ⟨position,
    outerPencilEquationPosition_lt hB hCap j e t u he ht ho hi hu⟩
  have hQ := outerPurePencilGate_eval (q := q) (n := n) (base := B) (degree := d) (S.contents
    input S.depth)
  have hC := outerPencilBank_coeff S input P Q (outerPurePencilGate q n B d) hP hQ pos bit
  refine hC.trans (congrArg (fun x : Word q => modularBit x bit) ?_)
  have hAddress := outerPencilAddress_of_exponents hB hCap j e t u he ht ho hi hu
  dsimp only at hAddress
  change ((outerPencilAddress q n B position).firstOperand P (Q position) -
    (outerPencilAddress q n B position).secondOperand P) * ↑(outerPencilAddress q n B
      position).degreeFactor = _
  dsimp only [position]
  rw [hAddress]
  by_cases h : t = 0 ∧ outer < 2 ∧ e j + 1 < B
  · have hP0 := outerPencilStationaryCoeff_of_exponents hB hCap p hDegree j e t u he ht ho
      hi hu h.2.2
    have hQ0 := outerPurePencilValue_eq_coeff hB hd hCap j e t u he ht ho hi hu h.2.2
    have hPrior : inner + B * (radixExponent B (e + Finsupp.single j 1) + B ^ n * radixExponent
      B u) <
        2 ^ q := by
      rw [shiftedSpatial_radix]
      have hCap' : B ^ (n + b + 1) ≤ 2 ^ q :=
        (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hB) (by omega)).trans hCap
      exact priorStationarityAddress_lt hB
        hCap' e j u he h.2.2 hi hu
    dsimp only at hP0
    rw [hAddress] at hP0
    change stationary (inner + B * (radixExponent B (e + Finsupp.single j 1) + B ^ n *
      radixExponent B u)) =
      ((((p.coeff (e + Finsupp.single j 1)).coeff inner).coeff u : ℤ) : Word q) at hP0
    have hPV : P (inner + B * (radixExponent B (e + Finsupp.single j 1) + B ^ n * radixExponent
      B u)) =
        ((((p.coeff (e + Finsupp.single j 1)).coeff inner).coeff u : ℤ) : Word q) := by
      simp only [P, ite_eq_left hPrior, hP0]
    rw [flatGradientEquations_coeff_pencil, ite_eq_left h.1]
    change _ = _
    have ho0 : outer = 0 ∨ outer = 1 := by omega
    rcases ho0 with h0 | h0
    · simp [h, h0, OuterPencilAddress.firstOperand, OuterPencilAddress.secondOperand,
        hPV, Int.cast_mul, Int.cast_natCast]
    · have hQ1 := hQ0
      rw [h.1, h0] at hQ1
      simp [h, h0, OuterPencilAddress.firstOperand, OuterPencilAddress.secondOperand,
        Q, hPV, hQ1, AddMonoidAlgebra.coeff_sub, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  · rw [flatGradientCoefficient_eq_zero_of_guard p (negativePurePowers d) j e t u hp
      ((negativePurePowers_base_degree d).trans_lt hd) h]
    have hdec : decide (t = 0 ∧ outer < 2 ∧ e j + 1 < B) = false := decide_eq_false h
    simp only [OuterPencilAddress.firstOperand, OuterPencilAddress.secondOperand, hdec,
      Bool.false_eq_true, Bool.false_and, ite_false, sub_zero, zero_mul, Int.cast_zero]

end RelativizedClasses
