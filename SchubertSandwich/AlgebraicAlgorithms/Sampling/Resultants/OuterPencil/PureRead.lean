import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.PureReadAlgebra
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.BaseIndex
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.PurePencilWords
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.DivisionSignedReadout

/-! # Read the pure-power operand at a typed outer-pencil position -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

variable {n b : ℕ}

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The word given by the pure-power gate encodes exactly the addressed base coefficient. -/
theorem outerPurePencilValue_eq_coeff {q B degree outer inner : ℕ} (hB : 1 < B) (hDegree
    : degree < B)
    (hCap : B ^ (n + 1 + (b + 2)) ≤ 2 ^ q) (j : Fin n) (e : Fin n →₀ ℕ)
    (t : Option (Fin n) →₀ ℕ) (u : Fin b →₀ ℕ)
    (he : ∀ i, e i < B) (ht : ∀ i, t i < B) (ho : outer < B) (hi : inner < B) (hu : ∀ i, u i < B)
    (hj : e j + 1 < B) :
    outerPurePencilValue (q := q) n B degree (outerPencilEquationPosition q B j e t outer inner u) =
    ((((if inner = 0 then (negativePurePowers (K := MvPolynomial (Fin b) ℤ) degree).coeff
      (e + Finsupp.single j 1) else 0) : MvPolynomial (Fin b) ℤ).coeff u : ℤ) : Word q) := by
  let f := e + Finsupp.single j 1
  let position := outerPencilEquationPosition q B j e t outer inner u
  have hf : ∀ i, f i < B := outerPurePencil_shiftDigits j e he hj
  have ha := outerPencilAddress_of_exponents hB hCap j e t u he ht ho hi hu
  have hu' := outerPencilPosition_baseIndex hB hCap j e t u he ht ho hi hu
  have hInner : (outerPencilAddress q n B position).inner = inner :=
    congrArg OuterPencilAddress.inner ha
  have hSpatial : (outerPencilAddress q n B position).shiftedSpatial = radixExponent B f :=
    congrArg OuterPencilAddress.shiftedSpatial ha
  have hBase : position % (2 ^ q) / B ^ (n + 1) / B / B = radixExponent B u := hu'
  change outerPurePencilValue (q := q) n B degree position = _
  dsimp only [outerPurePencilValue]
  rw [hInner, hSpatial, hBase]
  change (if inner = 0 ∧ radixExponent B u = 0 then
    -(purePowerMultiplicity n B degree (radixExponent B f) : Word q) else 0) = _
  rw [outerPurePencil_baseCoeff_eq_radixCoeff hB degree inner hDegree f u hf hu,
    purePowerMultiplicity_coeff]
  split_ifs <;> simp

end RelativizedClasses
