import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.CoefficientPrefixRouting
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentProjectionRead
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.UnivariateChart

/-! # Projection of a resultant given by an earlier schedule -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev RawResultant (n b : ℕ) :=
  MvPolynomial (Option (Fin (n + 1))) (Polynomial (Polynomial (MvPolynomial (Fin b) ℤ)))

/-- The moment circuit receives its coefficient words from a preceding determinant or partial. -/
abbrev momentProjectionFromBank (S : LayerSchedule) (q n count base outer inner lift stride
    direction : ℕ) :
    LayerSchedule :=
  S.routeInto (momentProjectionSchedule q n base outer inner lift)
    (projectionInputRoute q count stride direction)

/-- The intermediate coefficient addresses add one compact routing layer. -/
theorem momentProjectionFromBank_directory {S : List Bool → LayerSchedule}
    {q n count base outer inner lift stride direction : List Bool → ℕ} (hS : LayerDirectory S)
    (hq : UnaryFn q) (hn : UnaryFn n) (hc : DirectoryNat count) (hb : DirectoryNat base)
    (ha : DirectoryNat outer) (hi : DirectoryNat inner) (hl : DirectoryNat lift)
    (hs : DirectoryNat stride) (hd : DirectoryNat direction) :
    LayerDirectory (fun x => momentProjectionFromBank (S x) (q x) (n x) (count x) (base x)
      (outer x) (inner x) (lift x) (stride x) (direction x)) := by
  apply hS.routeInto (momentProjectionDirectory hq hn hb ha hi hl)
  intro shape layer wire hshape _ hwire
  exact projectionInputRoute_directory (hq.comp hshape) (hc.comp hshape) (hs.comp hshape)
    (hd.comp hshape) hwire

/-- Each projected coefficient is obtained from the three indexed coefficient extractions. -/
theorem momentProjectionFromBank_coeff {q n b base outer inner lift : ℕ} (hq : 0 < q)
    (hb : 1 < base) (ho : outer < base) (hi : inner < base) (hl : lift < base)
    (hN : base ^ (n + 2 + (b + 2)) ≤ 2 ^ q)
    (P : RawResultant n b) (hp : (flattenResultant (n + 1) b P).totalDegree < base)
    (hR : (dropLiftCoefficient (nestedCoefficient P outer inner) lift).totalDegree < base)
    (direction stride : ℕ)
    (hPower : ∀ t : Fin (base ^ (n + 1)), momentProjectionExponent n base t.val < 2 ^ q)
    (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hRead : ∀ (e : Fin (n + 2 + (b + 2)) →₀ ℕ), (∀ i, e i < base) → ∀ bit : Fin (2 ^ q),
      S.contents input S.depth (radixExponent base e * stride + bit.val) =
        modularBit ((flattenResultant (n + 1) b P).coeff e : Word q) bit)
    (e : Fin (b + 1) →₀ ℕ) (he : ∀ i, e i < base) (bit : Fin (2 ^ q)) :
    let count := base ^ (n + 2 + (b + 2))
    let C := momentProjectionFromBank S q n count base outer inner lift stride direction
    let R := dropLiftCoefficient (nestedCoefficient P outer inner) lift
    C.contents input C.depth (radixExponent base e * (wordSumSchedule q).width + bit.val) =
      modularBit ((flattenUnivariate b (projectToUnivariate (momentDirection direction)
        R)).coeff e :
        Word q) bit := by
  intro count C R
  have hInputs : (fun i : Fin (polynomialEvalSource q).literalCount =>
      (projectionInputRoute q count stride direction i.val).eval (S.contents input S.depth)) =
      polynomialEvalInputs (direction : Word q) (radixWordPolynomial base (flattenResultant
        (n + 1) b P)) :=
    funext (projectionInputRoute_eval hb _ hp stride direction (S.contents input S.depth) hRead)
  change (S.routeInto (momentProjectionSchedule q n base outer inner lift)
    (projectionInputRoute q count stride direction)).contents input C.depth _ = _
  rw [LayerSchedule.routeInto_contents, hInputs]
  let f := Finsupp.tail e
  let j := e 0
  have hEq : f.cons j = e := Finsupp.cons_tail e
  have hf (i : Fin b) : f i < base := he i.succ
  rw [← hEq, flattenUnivariate_coeff]
  exact momentProjectionSchedule_coeff hq hb (he 0) ho hi hl hN P hp hR direction f hf hPower bit

end RelativizedClasses
