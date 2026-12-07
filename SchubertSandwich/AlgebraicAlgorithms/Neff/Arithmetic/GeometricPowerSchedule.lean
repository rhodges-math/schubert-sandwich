import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.HomogeneousComposeSchedule

/-! # The finite geometric panel polynomial from the common composition circuit -/

namespace PolynomialSystems.GaussianScaledPolynomial

open Polynomial Finset
open scoped Polynomial BigOperators

/-- The coefficients of the outer geometric polynomial are all one. -/
noncomputable def geometricOuter (order : ℕ) : GaussianScaledPolynomial :=
  ⟨∑ j ∈ Finset.range (order + 1), monomial j 1, 1, Nat.one_pos⟩

/-- Read one power weight, with zeros in the padded coefficient prefix. -/
theorem geometricOuter_coeff (order i : ℕ) :
    (geometricOuter order).numerator.coeff i = if i ≤ order then 1 else 0 := by
  simp only [geometricOuter, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range,
    Nat.lt_succ_iff]

/-- Substitution into the geometric polynomial gives the exact shared-denominator power sum. -/
theorem homogeneousCompose_geometricOuter (p : GaussianScaledPolynomial) (order : ℕ) :
    (geometricOuter order).homogeneousCompose p order = p.powerSum order := by
  have e : ((geometricOuter order).homogeneousCompose p order).numerator =
      (p.powerSum order).numerator := by
    simp only [homogeneousCompose, powerSum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [geometricOuter_coeff, ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), map_one,
      one_mul, mul_comm]
  have h : ((geometricOuter order).homogeneousCompose p order).denominator = (p.powerSum
    order).denominator := by
    simp [homogeneousCompose, geometricOuter, powerSum]
  cases h₀ : (geometricOuter order).homogeneousCompose p order
  cases h₁ : p.powerSum order
  simp_all only

end PolynomialSystems.GaussianScaledPolynomial

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The outer input consists of unit real coefficients and one denominator bit. -/
def gaussianGeometricOuterBit (q order wire : ℕ) : Bool :=
  decide ((wire < 2 ^ q * 2 ^ q ∧ wire / (2 ^ q) ≤ order ∧ wire % (2 ^ q) = 0) ∨
    wire = gaussianCoefficientCapacity q)

private theorem geometricOuterBits_eq {q order : ℕ}
    (i : Fin (gaussianCoefficientCapacity q + 2 ^ q)) :
    polynomialWithDenominatorBits
      ((GaussianScaledPolynomial.geometricOuter order).numerator.map (gaussianWordReduction
        q)) 1 i =
      gaussianGeometricOuterBit q order i.val := by
  let n := 2 ^ q
  let G := gaussianCoefficientCapacity q
  let O := (GaussianScaledPolynomial.geometricOuter order).numerator.map (gaussianWordReduction q)
  by_cases h : i.val < G
  · let w : Fin G := ⟨i.val, h⟩
    obtain ⟨im, j, bit, he⟩ := exists_gaussianCoefficientAddress w
    let k : Fin G := ⟨gaussianCoefficientAddress q im j.val bit.val, gaussianCoefficientAddress_lt
      im j bit⟩
    have wh : w = k := Fin.ext he
    have hh : i = k.castLE (Nat.le_add_right _ _) := Fin.ext he
    rw [hh, polynomialWithDenominatorBits_numerator]
    have b := gaussianPolynomialBits_component O im j bit
    change gaussianPolynomialBits O k = _ at b
    rw [b, coeff_map, GaussianScaledPolynomial.geometricOuter_coeff]
    obtain ⟨hc, hd, hm⟩ := gaussianCoeffAddress_decode im j bit
    have hk : k.val < G := k.isLt
    have hn : n > 0 := Nat.two_pow_pos q
    have hbound : k.val < n * n ↔ im = false := by
      calc
        _ ↔ decide (n*n ≤ k.val) = false := by simp
        _ ↔ _ := by rw [hc]
    have hne : k.val ≠ G := hk.ne
    change _ = decide ((k.val < n*n ∧ k.val / n ≤ order ∧ k.val % n = 0) ∨ k.val = G)
    have hcond : ((k.val < n*n ∧ k.val / n ≤ order ∧ k.val % n = 0) ∨ k.val = G) ↔
        (im = false ∧ k.val / n ≤ order ∧ bit.val = 0) := by
      rw [or_iff_left hne, hbound]
      have hkmod : k.val % n = bit.val := hm
      rw [hkmod]
    rw [decide_eq_decide.mpr hcond]
    cases im
    · have hd' := block_address_div j bit
      have haddr : k.val / n = j.val := by
        change gaussianCoefficientAddress q false j.val bit.val / n = _
        simpa only [gaussianCoefficientAddress, Bool.toNat_false, zero_mul, zero_add] using hd'
      have er : decide (false = false ∧ k.val / n ≤ order ∧ bit.val = 0) =
          decide (j.val ≤ order ∧ bit.val = 0) := decide_eq_decide.mpr (by simp [haddr])
      rw [er]
      by_cases hj : j.val ≤ order
      · rw [ite_eq_left hj, map_one, PolynomialSystems.QuadraticComponents.component_false,
        QuadraticAlgebra.re_one, modularBit_one]
        exact decide_eq_decide.mpr (by simp only [hj, true_and])
      · simp [hj, PolynomialSystems.QuadraticComponents.component_false, modularBit]
    · by_cases hj : j.val ≤ order <;> simp [hj,
      PolynomialSystems.QuadraticComponents.component_true, QuadraticAlgebra.im_one, modularBit]
  · let k : Fin n := ⟨i.val - G, by have hi : i.val < G + n := i.isLt; omega⟩
    have e : i = ⟨G + k.val, Nat.add_lt_add_left k.isLt G⟩ :=
      Fin.ext (by change i.val = G + (i.val - G); omega)
    rw [e, polynomialDenominatorBits_read, modularBit_one, gaussianGeometricOuterBit]
    change decide (k.val = 0) = decide ((G + k.val < n*n ∧ _) ∨ G + k.val = G)
    have hG : n*n ≤ G := by change n*n ≤ 2 * (n*n); omega
    have hn : ¬ G + k.val < n*n := by omega
    have hcond : ((G + k.val < n*n ∧ (G + k.val) / n ≤ order ∧ (G + k.val) % n = 0) ∨
        G + k.val = G) ↔ k.val = 0 := by simp [hn]
    rw [decide_eq_decide.mpr hcond]

/-- Gather the unit-weight outer frame beside the source polynomial. -/
def gaussianGeometricPowerLoad (q order wire : ℕ) : AddressedGate :=
  let N := gaussianCoefficientCapacity q + 2 ^ q
  if wire < N then .constant (gaussianGeometricOuterBit q order wire)
  else .copy (wire - N)

/-- The geometric sum is a single call to the degree-indexed homogeneous composition. -/
abbrev gaussianGeometricPowerSchedule (q order : ℕ) : LayerSchedule :=
  (bitSource (gaussianCoefficientCapacity q + 2 ^ q)).routeInto
    (homogeneousComposeSchedule q order) (gaussianGeometricPowerLoad q order)

/-- The panel-jet power sum returns both exact modular numerator and denominator words. -/
theorem gaussianGeometricPowerSchedule_eval {q order : ℕ} (hq : 2 ≤ q) (ho : order <
    taylorBankHalf q)
    (p : GaussianScaledPolynomial) (hp : order * p.numerator.natDegree < taylorBankHalf q)
    (i : Fin (gaussianCoefficientCapacity q + 2 ^ q)) :
    (gaussianGeometricPowerSchedule q order).circuit.eval
      (polynomialWithDenominatorBits (p.numerator.map (gaussianWordReduction q)) p.denominator) i =
      polynomialWithDenominatorBits ((p.powerSum order).numerator.map (gaussianWordReduction q))
        (p.powerSum order).denominator i := by
  let N := gaussianCoefficientCapacity q + 2 ^ q
  let P := polynomialWithDenominatorBits (p.numerator.map (gaussianWordReduction q)) p.denominator
  let O := GaussianScaledPolynomial.geometricOuter order
  have load : (fun j : Fin (2 * N) =>
      (gaussianGeometricPowerLoad q order j.val).eval ((bitSource N).contents P 0)) =
        homogeneousComposeInputs O p := by
    funext j
    unfold homogeneousComposeInputs carryInputs gaussianGeometricPowerLoad
    by_cases h : j.val < N
    · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
      change gaussianGeometricOuterBit q order j.val =
        polynomialWithDenominatorBits (O.numerator.map (gaussianWordReduction q)) ((1 : ℕ)
          : Word q) ⟨j.val,h⟩
      rw [Nat.cast_one]
      exact (geometricOuterBits_eq (q := q) (order := order) ⟨j.val, h⟩).symm
    · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
      exact bitSource_contents _ ⟨j.val - N, by have hj := j.isLt; omega⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, load,
    ← LayerSchedule.eval_eq_contents,
    homogeneousComposeSchedule_eval hq ho O p hp,
      GaussianScaledPolynomial.homogeneousCompose_geometricOuter]


/-- The all-one outer coefficients require only literal address tests. -/
theorem gaussianGeometricPowerDirectory {q order : List Bool → ℕ}
    (hq : UnaryFn q) (ho : DirectoryNat order) :
    LayerDirectory (fun x => gaussianGeometricPowerSchedule (q x) (order x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let G := (c 2).mul (n.mul n)
  let N := G.add n
  apply (LayerDirectory.source N).routeInto (homogeneousComposeDirectory hq ho)
  intro shape layer wire hs _ hw
  let g := G.comp hs
  let w := n.comp hs
  let size := N.comp hs
  let bit := ((hw.lt (w.mul w)).and (((hw.div w).le (ho.comp hs)).and ((hw.mod w).eq (c 0)))).or
    (hw.eq g)
  exact .branch (hw.lt size) (DirectoryGate.test bit) (.copy (hw.sub size))

end RelativizedClasses
