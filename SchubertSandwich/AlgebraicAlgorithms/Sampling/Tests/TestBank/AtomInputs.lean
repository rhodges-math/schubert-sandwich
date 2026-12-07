import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.Packing
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBankAlgebra

/-! # Insert a zero parameter digit in each original atom coefficient -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The word representation flattens the parameter before evaluating the radix substitution. -/
noncomputable def samplingChartWordHom (q b base : ℕ) :
    Polynomial (MvPolynomial (Fin b) ℤ) →+* (Word q)[X] :=
  (Polynomial.mapRingHom (Int.castRingHom (Word q))).comp
    ((radixPolynomial base).comp (flattenUnivariate b))

private theorem samplingChartWordHom_C {q b : ℕ} (base : ℕ) (p : MvPolynomial (Fin b) ℤ) :
    samplingChartWordHom q b base (Polynomial.C p) = gramPencilShift q base p := by
  change (radixPolynomial base (flattenUnivariate b (Polynomial.C p))).map
    (Int.castRingHom (Word q)) = _
  rw [flattenUnivariate_C_eq_rename, gramPencilShift]
  congr 1
  let E := (Polynomial.expand ℤ base).toRingHom
  have hC : E.comp Polynomial.C = Polynomial.C := by
    apply RingHom.ext
    intro c
    change Polynomial.expand ℤ base (Polynomial.C c) = _
    rw [Polynomial.expand_C]
  unfold radixPolynomial
  rw [eval₂Hom_rename]
  change _ = E (eval₂Hom Polynomial.C (fun i : Fin b => Polynomial.X ^ (base ^ i.val)) p)
  rw [map_eval₂Hom, hC]
  have hVar : ((fun i : Fin (b + 1) => (Polynomial.X : Polynomial ℤ) ^ (base ^ i.val)) ∘ Fin.succ) =
      fun i : Fin b => E (Polynomial.X ^ (base ^ i.val)) := by
    funext i
    change (Polynomial.X : Polynomial ℤ) ^ (base ^ (i.val + 1)) =
      Polynomial.expand ℤ base (Polynomial.X ^ (base ^ i.val))
    rw [map_pow, Polynomial.expand_X, ← pow_mul, Nat.mul_comm base, ← pow_succ]
  rw [hVar]

/-- A padded atom coefficient is zero outside the original row and spatial address ranges. -/
noncomputable def samplingChartAtomCoefficient {m n b : ℕ} (base : ℕ)
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (row term : ℕ) :
    MvPolynomial (Fin b) ℤ :=
  if hr : row < m then
    if term < base ^ n then (g ⟨row, hr⟩).coeff (exponentAtAddress base term) else 0
  else 0

/-- The base coefficient at a represented spatial monomial is unchanged by the address encoding. -/
theorem samplingChartAtomCoefficient_at {m n b base : ℕ} (hb : 1 < base)
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ)) (row : Fin m)
    (e : Fin n →₀ ℕ) (he : ∀ i, e i < base) :
    samplingChartAtomCoefficient base g row.val (radixExponent base e) = (g row).coeff e := by
  rw [samplingChartAtomCoefficient, dite_eq_left row.isLt, ite_eq_left (radixExponent_lt hb e he),
    exponentAtAddress_radixExponent (Nat.zero_lt_of_lt hb) e he]

/-- Only the zero parameter digit can contain an original base coefficient. -/
def samplingChartAtomRoute (q rows spatialCount baseCount base : ℕ)
    (raw : ℕ → ℕ → ℕ → ℕ → AddressedGate) (row term wire : ℕ) : AddressedGate :=
  let degree := wire / 2 ^ q
  if row < rows ∧ term < spatialCount ∧ degree % base = 0 ∧ degree / base < baseCount then
    raw row term (degree / base) (wire % 2 ^ q)
  else .constant false

/-- Original source addresses are uniform in a row and both exponent indices. -/
def SamplingChartRawDirectory (raw : List Bool → ℕ → ℕ → ℕ → ℕ → AddressedGate) : Prop :=
  ∀ {shape : List Bool → List Bool} {row term index bit : List Bool → ℕ}, shape ∈ FP →
    DirectoryNat row → DirectoryNat term → DirectoryNat index → DirectoryNat bit →
    DirectoryGate (fun x => raw (shape x) (row x) (term x) (index x) (bit x))

/-- Loading a constant coefficient polynomial only adds a low-digit test and padding. -/
theorem samplingChartAtomRoute_directory {q rows spatialCount baseCount base : List Bool → ℕ}
    {raw : List Bool → ℕ → ℕ → ℕ → ℕ → AddressedGate}
    (hq : UnaryFn q) (hr : DirectoryNat rows) (hs : DirectoryNat spatialCount)
    (hCount : DirectoryNat baseCount) (hb : DirectoryNat base) (hRaw : SamplingChartRawDirectory
      raw) :
    SamplingChartAtomDirectory (fun x => samplingChartAtomRoute (q x) (rows x) (spatialCount x)
      (baseCount x) (base x) (raw x)) := by
  intro shape row term wire hp hi ht hw
  let w := DirectoryNat.twoPow (hq.comp hp)
  let d := hw.div w
  let b := hb.comp hp
  let pos := d.div b
  exact .branch ((hi.lt (hr.comp hp)).and ((ht.lt (hs.comp hp)).and
    (((d.mod b).eq (.constant 0)).and (pos.lt (hCount.comp hp)))))
    (hRaw hp hi ht pos (hw.mod w)) (.constant false)

/-- A padded flat coefficient input has exactly the constant polynomial's word prefix. -/
theorem samplingChartAtomRoute_prefix {q n b m base : ℕ} (hb : 1 < base)
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (hDegree : ∀ (row : Fin m) (e : Fin n →₀ ℕ), ((g row).coeff e).totalDegree < base)
    (raw : ℕ → ℕ → ℕ → ℕ → AddressedGate) (read : ℕ → Bool)
    (hRaw : ∀ (row : Fin m) (e : Fin n →₀ ℕ), (∀ i, e i < base) →
      ∀ (f : Fin b →₀ ℕ), (∀ i, f i < base) → ∀ bit : Fin (2 ^ q),
        (raw row.val (radixExponent base e) (radixExponent base f) bit.val).eval read =
          modularBit (((g row).coeff e).coeff f : Word q) bit)
    (row term : Fin (2 ^ q)) (position : Fin (2 ^ q * 2 ^ q)) :
    (samplingChartAtomRoute q m (base ^ n) (base ^ b) base raw row.val term.val position.val).eval
      read =
      polynomialPrefixBits (samplingChartWordHom q b base
        (Polynomial.C (samplingChartAtomCoefficient base g row.val term.val))) position := by
  have hb' := Nat.zero_lt_of_lt hb
  obtain ⟨d, bit, hw⟩ := exists_block_address position
  have hPos : position = polynomialPrefixAddress d bit := Fin.ext hw
  rw [hPos, samplingChartWordHom_C, gramPencilShift_bit hb']
  simp only [samplingChartAtomRoute, polynomialPrefixAddress, block_address_div d bit,
    block_address_mod d bit]
  by_cases hr : row.val < m
  · by_cases ht : term.val < base ^ n
    · let r : Fin m := ⟨row.val, hr⟩
      let e := exponentAtAddress (n := n) base term.val
      have he : ∀ i, e i < base := exponentAtAddress_lt hb' _
      have ht' : radixExponent base e = term.val := radixExponent_exponentAtAddress hb ⟨term.val,
        ht⟩
      rw [samplingChartAtomCoefficient, dite_eq_left hr, ite_eq_left ht]
      simp only [hr, ht, true_and]
      by_cases hzero : d.val % base = 0
      · by_cases hAddr : d.val / base < base ^ b
        · let f := exponentAtAddress (n := b) base (d.val / base)
          have hf : ∀ i, f i < base := exponentAtAddress_lt hb' _
          have hDecoded : radixExponent base f = d.val / base :=
            radixExponent_exponentAtAddress hb ⟨d.val / base, hAddr⟩
          rw [ite_eq_left ⟨hzero, hAddr⟩, ite_eq_left hzero, ← hDecoded,
            coeff_radixPolynomial base hb _ (hDegree r e) _ hf, ← ht']
          exact hRaw r e he f hf bit
        · rw [ite_eq_right (fun h => hAddr h.2), ite_eq_left hzero, AddressedGate.eval]
          have h := (natDegree_radixPolynomial_lt base hb _ (hDegree r e)).trans_le
            (Nat.le_of_not_gt hAddr)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
          simp only [Int.cast_zero, modularBit, ZMod.val_zero, Nat.zero_testBit]
      · rw [ite_eq_right (fun h => hzero h.1), ite_eq_right hzero, AddressedGate.eval]
    · simp [ht, samplingChartAtomCoefficient, hr, AddressedGate.eval, modularBit]
  · simp [hr, samplingChartAtomCoefficient, AddressedGate.eval, modularBit]

end RelativizedClasses
