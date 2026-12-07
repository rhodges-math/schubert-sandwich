import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Bank.Core
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBankAlgebra

/-! # Exact coefficients of the objective and the copied feasibility rows -/

namespace PolynomialSystems

open MvPolynomial

/-- The objective is the degree-d spatial moment at value one, constant in the inner parameter. -/
noncomputable def samplingObjectivePolynomial {n k : ℕ} (h : n ≤ k) (d : ℕ) :
    MvPolynomial (Fin (k + 2)) ℤ :=
  rename Fin.succ (spatialMomentConstraint h d 1)

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems

/-- The first row writes the exact radix coefficient for the constant-in-parameter moment. -/
theorem samplingObjectiveRoute_first {q n k d radix : ℕ} (h : n ≤ k) (hb : 0 < radix)
    (read : ℕ → Bool) (slot bit : Fin (2 ^ q)) :
    (samplingObjectiveRoute q n d radix (polynomialPrefixAddress slot bit).val).eval read =
      polynomialPrefixBits (radixWordPolynomial (q := q) radix (samplingObjectivePolynomial h d))
        (polynomialPrefixAddress slot bit) := by
  have hw := (polynomialPrefixAddress slot bit).isLt
  change slot.val * 2 ^ q + bit.val < 2 ^ q * 2 ^ q at hw
  simp only [samplingObjectiveRoute, polynomialPrefixAddress, block_address_div slot bit,
    block_address_mod slot bit, ite_eq_left hw]
  change _ = polynomialPrefixBits
    (radixWordPolynomial radix (samplingObjectivePolynomial h d)) (polynomialPrefixAddress slot bit)
  rw [polynomialPrefixBits_at, samplingObjectivePolynomial, radixWordPolynomial,
    Polynomial.coeff_map,
    radixPolynomial_rename_succ, Polynomial.coeff_expand hb]
  by_cases hz : slot.val % radix = 0
  · rw [ite_eq_left hz, ite_eq_left (Nat.dvd_of_mod_eq_zero hz), Int.coe_castRingHom,
      radixPolynomial_spatialMoment]
    exact stationarityMomentRoute_eval (fun _ => 1) 0 (slot.val / radix) bit read
  · have hn : ¬ radix ∣ slot.val := fun hd => hz (Nat.mod_eq_zero_of_dvd hd)
    simp [hz, hn, AddressedGate.eval, modularBit]

/-- Every later row is read from the corresponding row of the old bank. -/
theorem samplingObjectiveRoute_tail {q n d radix : ℕ} (read : ℕ → Bool)
    (row : Fin (n + 1)) (pos : Fin (2 ^ q * 2 ^ q)) :
    (samplingObjectiveRoute q n d radix
      (row.succ.val * (2 ^ q * 2 ^ q) + pos.val)).eval read =
      read (row.val * (2 ^ q * 2 ^ q) + pos.val) := by
  let W := 2 ^ q * 2 ^ q
  change (if (row.val + 1) * W + pos.val < W then _
    else AddressedGate.copy ((row.val + 1) * W + pos.val - W)).eval read = _
  have hup : ¬ (row.val + 1) * W + pos.val < W := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [ite_eq_right hup, AddressedGate.eval, Nat.add_mul, Nat.one_mul]
  congr 1
  change row.val * W + W + pos.val - W = row.val * W + pos.val
  omega

/-- The first row is the objective, and each subsequent row is its original feasibility line. -/
theorem samplingObjectiveBank_fullPrefix {q n k d radix : ℕ} {source : LayerSchedule}
    (h : n ≤ k) (hb : 0 < radix) (input : Fin source.literalCount → Bool)
    (rows : Fin (n + 1) → MvPolynomial (Fin (k + 2)) ℤ)
    (hRead : ∀ (row : Fin (n + 1)) (pos : Fin (2 ^ q * 2 ^ q)),
      source.contents input source.depth (row.val * (2 ^ q * 2 ^ q) + pos.val) =
        polynomialPrefixBits (radixWordPolynomial (q := q) radix (rows row)) pos)
    (row : Fin (n + 2)) (pos : Fin (2 ^ q * 2 ^ q)) :
    let S := samplingObjectiveBank source q n d radix
    S.contents input S.depth (row.val * (2 ^ q * 2 ^ q) + pos.val) =
      polynomialPrefixBits (radixWordPolynomial radix
        (Fin.cases (samplingObjectivePolynomial h d) rows row)) pos := by
  intro S
  let T := bitSource ((n + 2) * (2 ^ q * 2 ^ q))
  have hRoute (j : Fin (n + 2)) :
      S.contents input S.depth (j.val * (2 ^ q * 2 ^ q) + pos.val) =
        (samplingObjectiveRoute q n d radix (j.val * (2 ^ q * 2 ^ q) + pos.val)).eval
          (source.contents input source.depth) := by
    let R := samplingObjectiveRoute q n d radix
    let ix : Fin T.literalCount :=
      ⟨j.val * (2 ^ q * 2 ^ q) + pos.val, block_address_lt j pos⟩
    change (source.routeInto T R).contents input (source.routeInto T R).depth ix.val = _
    rw [LayerSchedule.routeInto_contents, bitSource_contents]
  rw [hRoute]
  refine Fin.cases ?_ (fun i => ?_) row
  · simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, Fin.cases_zero]
    obtain ⟨slot, bit, hpos⟩ := exists_block_address pos
    have he : pos = polynomialPrefixAddress slot bit := Fin.ext hpos
    rw [he]
    exact samplingObjectiveRoute_first h hb (source.contents input source.depth) slot bit
  · change (samplingObjectiveRoute q n d radix
      (i.succ.val * (2 ^ q * 2 ^ q) + pos.val)).eval (source.contents input source.depth) =
      polynomialPrefixBits (radixWordPolynomial radix (rows i)) pos
    exact (samplingObjectiveRoute_tail (source.contents input source.depth) i pos).trans
      (hRead i pos)

/-- The deformation stage supplies all non-objective rows without an additional assumption. -/
theorem samplingObjectiveDeformation_fullPrefix {source : LayerSchedule} {q k m n d radix D : ℕ}
    (hb : 1 < radix) (hSpatial : n ≤ k) (input : Fin source.literalCount → Bool)
    (g : Fin m → MvPolynomial (Fin k) ℤ)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial radix (g i))) (hDegree : ∀ i, (g i).totalDegree ≤ D)
    (hRadix : max (D + 1) d + 1 < radix) (s : SamplingShape m n d)
    (t : SamplingProjectionAddress m n d) (row : Fin (n + 2))
    (pos : Fin (2 ^ q * 2 ^ q)) :
    let address := ((samplingProjectionOrdinal m n d).index (s, t)).val
    let P := samplingDeformationBank source q m n d radix address
    let S := samplingObjectiveBank P q n d radix
    S.contents input S.depth (row.val * (2 ^ q * 2 ^ q) + pos.val) =
      polynomialPrefixBits (radixWordPolynomial radix
        (Fin.cases (samplingObjectivePolynomial hSpatial d)
          (samplingDeformationPolynomial hSpatial g s) row)) pos := by
  intro address P S
  exact samplingObjectiveBank_fullPrefix (source := P) hSpatial (Nat.zero_lt_of_lt hb) input
    (samplingDeformationPolynomial hSpatial g s)
    (samplingDeformationBank_fullPrefix hb hSpatial input g hRead hDegree hRadix s t) row pos

end RelativizedClasses
