import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.FlattenFeasibilityLine
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Polynomial
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.AtomInputs
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.LiftBank.Operands

/-! # Read a saved fiber-first coefficient into the chart test bank -/

namespace PolynomialSystems

open MvPolynomial

variable {n b : ℕ}

/-- Join the fiber and base digits in the physical order of the saved atom. -/
noncomputable def flattenFiberExponent (e : Fin n →₀ ℕ) (f : Fin b →₀ ℕ) : Fin (n + b) →₀ ℕ :=
  (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (e, f)).mapDomain finSumFinEquiv

/-- Flattening a fibre exponent appends its base exponent after its fibre exponent. -/
theorem flattenFiberExponent_apply (e : Fin n →₀ ℕ) (f : Fin b →₀ ℕ) (i : Fin (n + b)) :
    flattenFiberExponent e f i = Fin.append (e : Fin n → ℕ) (f : Fin b → ℕ) i := by
  unfold flattenFiberExponent
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    change (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (e, f)).mapDomain finSumFinEquiv
      (finSumFinEquiv (.inl j)) = e j
    rw [Finsupp.mapDomain_apply_of_injective finSumFinEquiv.injective,
      Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl]
  · intro j
    rw [Fin.append_right]
    change (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (e, f)).mapDomain finSumFinEquiv
      (finSumFinEquiv (.inr j)) = f j
    rw [Finsupp.mapDomain_apply_of_injective finSumFinEquiv.injective,
      Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr]

/-- The base-variable exponent contributes its radix address multiplied by the radix raised to the
fibre dimension. -/
theorem flattenFiberExponent_radix (B : ℕ) (e : Fin n →₀ ℕ) (f : Fin b →₀ ℕ) :
    radixExponent B (flattenFiberExponent e f) = radixExponent B e + B ^ n * radixExponent B f := by
  have h : (flattenFiberExponent e f : Fin (n + b) → ℕ) = Fin.append (⇑e) (⇑f) :=
    funext (flattenFiberExponent_apply e f)
  simp only [radixExponent, h, List.ofFn_fin_append, Nat.ofDigits_append, List.length_ofFn]

/-- The flattened coefficient at concatenated exponents is the corresponding coefficient of the
fibre coefficient polynomial. -/
theorem flattenFiber_coeff (p : MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (e : Fin n →₀ ℕ) (f : Fin b →₀ ℕ) :
    (flattenFiber n b p).coeff (flattenFiberExponent e f) = (p.coeff e).coeff f := by
  let E := sumRingEquiv ℤ (Fin n) (Fin b)
  let z := Finsupp.sumFinsuppAddEquivProdFinsupp.symm (e, f)
  change (rename finSumFinEquiv (E.symm p)).coeff (z.mapDomain finSumFinEquiv) = _
  rw [coeff_rename_mapDomain _ finSumFinEquiv.injective, ← coeff_sumRingEquiv,
    RingEquiv.apply_symm_apply]

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

/-- The stored atom prefix has one row per atom and the fiber as the low digit block. -/
def savedChartAtomGate (q base n start row fiber index bit : ℕ) : AddressedGate :=
  let N := 2 ^ q
  .copy (start + (row * (N * N) + ((fiber + base ^ n * index) * N + bit)))

/-- The gate for a saved chart atom has a polynomial-time directory on its base and fibre exponent
addresses. -/
theorem savedChartAtomGate_directory {q base n start : List Bool → ℕ}
    (hq : UnaryFn q) (hb : DirectoryNat base) (hn : UnaryFn n) (hs : DirectoryNat start) :
    SamplingChartRawDirectory (fun x => savedChartAtomGate (q x) (base x) (n x) (start x)) := by
  intro shape row fiber index bit hp hr hf hi hk
  let N := DirectoryNat.twoPow (hq.comp hp)
  let X := (hb.comp hp).powUnary (hn.comp hp)
  exact .copy ((hs.comp hp).add ((hr.mul (N.mul N)).add (((hf.add (X.mul hi)).mul N).add hk)))

/-- With fitted radix digits, the gate returns the exact modular bit of the selected base
coefficient of the fibre atom. -/
theorem savedChartAtomGate_read {q base n b start m : ℕ}
    (hb : 1 < base) (hCap : base ^ (n + b) ≤ 2 ^ q)
    (p : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (hp : ∀ j, (flattenFiber n b (p j)).totalDegree < base) (read : ℕ → Bool)
    (hRead : SamplingLiftCoefficientReader q (fun j => read (start + j))
      (fun j => radixPolynomial base (flattenFiber n b (p j))))
    (j : Fin m) (e : Fin n →₀ ℕ) (f : Fin b →₀ ℕ)
    (he : ∀ i, e i < base) (hf : ∀ i, f i < base) (bit : Fin (2 ^ q)) :
    (savedChartAtomGate q base n start j.val (radixExponent base e) (radixExponent base f)
      bit.val).eval read =
      modularBit (((p j).coeff e).coeff f : ZMod (2 ^ (2 ^ q))) bit := by
  let E := flattenFiberExponent e f
  have hE (i : Fin (n + b)) : E i < base := by
    rw [flattenFiberExponent_apply]
    refine Fin.addCases ?_ ?_ i
    · intro k
      rw [Fin.append_left]
      exact he k
    · intro k
      rw [Fin.append_right]
      exact hf k
  let ix : Fin (2 ^ q) := ⟨radixExponent base E, (radixExponent_lt hb E hE).trans_le hCap⟩
  have h := hRead j ix bit
  change _ = modularBit ((radixPolynomial base (flattenFiber n b (p j))).coeff (radixExponent
    base E) :
    ZMod (2 ^ (2 ^ q))) bit at h
  rw [coeff_radixPolynomial base hb _ (hp j) E hE, flattenFiber_coeff] at h
  simpa only [savedChartAtomGate, AddressedGate.eval, ix, E, flattenFiberExponent_radix] using h

end RelativizedClasses
