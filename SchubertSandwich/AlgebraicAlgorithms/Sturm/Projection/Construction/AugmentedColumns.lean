import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadProjection
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Tarski
import SchubertSandwich.PolynomialSystems.Elimination.FiniteOrdinal

/-! # Polynomial columns for every bounded, guarded degree choice of a Sturm query -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- The eight degree tags and the flag used in the final remainder. -/
abbrev BoundedTarskiTags (cap : ℕ) := (Fin 8 → Fin cap) × Bool

/-- The record order agrees with the preprocessing scans. -/
def BoundedTarskiTags.tags {cap : ℕ} (a : BoundedTarskiTags cap) :
    SymbolicSturmRow.TarskiTags :=
  ⟨(a.1 0).val, (a.1 1).val, (a.1 2).val, (a.1 3).val,
    (a.1 4).val, (a.1 5).val, (a.1 6).val, (a.1 7).val, a.2⟩

/-- Bounds needed to store the specialized stages of a query. -/
def SymbolicSturmRow.TarskiTags.Fits (t : SymbolicSturmRow.TarskiTags) (cap : ℕ) : Prop :=
  t.rootDegree < cap ∧ t.derivativeDegree < cap ∧ t.repeatedDegree < cap ∧ t.squarefreeDegree
    < cap ∧
    t.testDegree < cap ∧ t.commonDegree < cap ∧ t.firstDegree < cap ∧ t.dividendDegree < cap

/-- The specialization selects a branch in the finite coefficient bank. -/
def SymbolicSturmRow.TarskiTags.bounded (t : SymbolicSturmRow.TarskiTags) {cap : ℕ}
    (h : t.Fits cap) : BoundedTarskiTags cap :=
  (fun j => ![⟨t.rootDegree, h.1⟩, ⟨t.derivativeDegree, h.2.1⟩, ⟨t.repeatedDegree, h.2.2.1⟩,
    ⟨t.squarefreeDegree, h.2.2.2.1⟩, ⟨t.testDegree, h.2.2.2.2.1⟩, ⟨t.commonDegree, h.2.2.2.2.2.1⟩,
    ⟨t.firstDegree, h.2.2.2.2.2.2.1⟩, ⟨t.dividendDegree, h.2.2.2.2.2.2.2⟩] j, t.dividendZero)

/-- Embedding fitted Tarski tags in bounded indices and decoding them recovers the original tags. -/
@[simp]
theorem SymbolicSturmRow.TarskiTags.tags_bounded (t : SymbolicSturmRow.TarskiTags)
    {cap : ℕ} (h : t.Fits cap) : (t.bounded h).tags = t := by
  cases t
  rfl

/-- The outer pair names a Sturm arm. The last three entries name a local leading test.
The extra bit is the vanishing flag of the second input to a common-factor scan. -/
abbrev SturmProjectionSite (cap : ℕ) :=
  BoundedTarskiTags cap × (Fin 2 → Fin cap) × Fin 13 × (Fin 3 → Fin cap) × Bool

/-- Use the same tuple order for projection and subsequent sign lookup. -/
def sturmProjectionSiteOrdinal (cap : ℕ) : FiniteOrdinal (SturmProjectionSite cap) :=
  let W := FiniteOrdinal.fin cap
  FiniteOrdinal.prod (FiniteOrdinal.prod (W.tuple 8) FiniteOrdinal.bit)
    (FiniteOrdinal.prod (W.tuple 2) (FiniteOrdinal.prod (FiniteOrdinal.fin 13)
      (FiniteOrdinal.prod (W.tuple 3) FiniteOrdinal.bit)))

/-- The projection-site count is the product of the preprocessing, degree, kind and position address
sizes. -/
theorem sturmProjectionSiteOrdinal_size (cap : ℕ) :
    (sturmProjectionSiteOrdinal cap).size = (cap ^ 8 * 2) * (cap ^ 2 * (13 * (cap ^ 3 * 2))) := rfl

/-- Numerator scans and fraction-free pivots at the input, preprocessing and endpoint stages. -/
noncomputable def sturmProjectionColumn {R : Type*} [CommRing R] {cap : ℕ}
    (p g : Polynomial R) (site : SturmProjectionSite cap) : R :=
  let t := site.1.tags
  let arm := site.2.1
  let kind := site.2.2.1.val
  let position := site.2.2.2.1
  let secondZero := site.2.2.2.2
  let k := (position 0).val
  let a := SymbolicSturmRow.ofPolynomial p
  let b := SymbolicSturmRow.ofPolynomial g
  let sf := a.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree
  let left := a.tarskiFirst b t
  let right := a.tarskiSecond b t
  match kind with
  | 0 => a.numerator.coeff k
  | 1 => a.derivative.numerator.coeff k
  | 2 => b.numerator.coeff k
  | 3 => a.commonFactorTest a.derivative t.rootDegree t.derivativeDegree k secondZero
  | 4 => sf.numerator.coeff k
  | 5 => sf.commonFactorTest b t.squarefreeDegree t.testDegree k secondZero
  | 6 => left.numerator.coeff k
  | 7 => (left.derivative.mul b).numerator.coeff k
  | 8 => right.numerator.coeff k
  | 9 => left.pivotTest right (arm 0).val (arm 1).val k
  | 10 => left.coefficientSign (arm 0).val
  | 11 => right.coefficientSign (arm 1).val
  | _ + 12 => RelativizedClasses.sturmLocalDegreeTest left right (arm 0).val (arm 1).val
      k (position 1).val (position 2).val

end PolynomialSystems
