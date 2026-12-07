import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedPolynomialIVT
import SchubertSandwich.RealAlgebraicSets.Roadmaps.InfinitesimalBounds
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Crossing an enclosing sampling level along a segment -/

namespace RealAlgebraicSets

open MvPolynomial Polynomial Set

variable {K L σ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L]

/-- Balance a nonnegative polynomial against a small enclosing height. -/
noncomputable def samplingDeformation {A : Type*} [CommRing A]
    (p height : MvPolynomial σ A) (ζ : A) : MvPolynomial σ A :=
  MvPolynomial.C (1 - ζ) * p + MvPolynomial.C ζ * height

/-- Evaluation distributes over the two terms of the deformation. -/
theorem eval₂Hom_samplingDeformation {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (x : σ → B) (p height : MvPolynomial σ A) (ζ : A) :
    MvPolynomial.eval₂Hom g x (samplingDeformation p height ζ) =
      (1 - g ζ) * MvPolynomial.eval₂Hom g x p + g ζ * MvPolynomial.eval₂Hom g x height := by
  simp only [samplingDeformation, map_add, map_mul, eval₂Hom_C, map_sub, map_one]

private noncomputable def linePolynomial (p : MvPolynomial σ L) (x y : σ → L) : Polynomial L :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C
    (y i - x i)) p

omit [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L] in
private theorem eval_linePolynomial (p : MvPolynomial σ L) (x y : σ → L) (t : L) :
    (linePolynomial p x y).eval t = MvPolynomial.eval (fun i => x i + t * (y i - x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [linePolynomial]
  | add p q hp hq => simpa only [linePolynomial, MvPolynomial.eval₂_add, Polynomial.eval_add,
      MvPolynomial.eval_add] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    rw [linePolynomial, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C,
      MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact congrArg (· * (x i + t * (y i - x i))) hp

omit [IsRealClosed L] in
private theorem eval_promoted_polynomial (f : K →+* L) (x : σ → K) (p : MvPolynomial σ K) :
    MvPolynomial.eval (f ∘ x) (MvPolynomial.map f p) = f (MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X,
      hp, Function.comp_apply]

omit [IsRealClosed L] in
private theorem eval_samplingDeformation_map (f : K →+* L) (x : σ → K)
    (p height : MvPolynomial σ K) (ζ : L) :
    MvPolynomial.eval (f ∘ x) (samplingDeformation (MvPolynomial.map f p)
      (MvPolynomial.map f height) ζ) =
      (1 - ζ) * f (MvPolynomial.eval x p) + ζ * f (MvPolynomial.eval x height) := by
  simp only [samplingDeformation, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    eval_promoted_polynomial]

/-- With a positive infinitesimal perturbation, a segment from a zero
strictly inside the enclosing level to an old positive value intersects
the deformed zero set. -/
theorem exists_sampling_root_on_segment (hL : HasQuadraticFactors L)
    (f : K →+* L) (hf : StrictMono f) {ζ : L} (hζ : 0 < ζ) (hsmall : InfinitesimalOver f ζ)
    (p height : MvPolynomial σ K) (x y : σ → K)
    (hx : MvPolynomial.eval x p = 0) (hneg : MvPolynomial.eval x height < 0)
    (hy : 0 < MvPolynomial.eval y p) :
    ∃ t ∈ Ioo (0 : L) 1, MvPolynomial.eval (fun i => f (x i) + t * (f (y i) - f (x i)))
      (samplingDeformation (MvPolynomial.map f p) (MvPolynomial.map f height) ζ) = 0 := by
  let P := samplingDeformation (MvPolynomial.map f p) (MvPolynomial.map f height) ζ
  let Q := linePolynomial P (f ∘ x) (f ∘ y)
  have h0 : Q.eval 0 < 0 := by
    rw [eval_linePolynomial]
    simp only [zero_mul, add_zero]
    rw [show (fun i => (f ∘ x) i) = f ∘ x from rfl, eval_samplingDeformation_map, hx, map_zero,
      mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg hζ (by simpa only [map_zero] using hf hneg)
  have h1 : 0 < Q.eval 1 := by
    rw [eval_linePolynomial]
    have he : (fun i => (f ∘ x) i + (1 : L) * ((f ∘ y) i - (f ∘ x) i)) = f ∘ y := by
      funext i
      ring
    rw [he, eval_samplingDeformation_map]
    let c := MvPolynomial.eval y p
    let d := MvPolynomial.eval y height - c
    have hd := hsmall.mul_bounded hf (BoundedOver.map hf d)
    have hδ := (abs_lt.mp (hd c hy)).1
    have heq : (1 - ζ) * f c + ζ * f (MvPolynomial.eval y height) = f c + ζ * f d := by
      dsimp [d]
      rw [map_sub]
      ring
    change 0 < (1 - ζ) * f c + ζ * f (MvPolynomial.eval y height)
    rw [heq]
    linarith
  obtain ⟨t, ht, hroot⟩ := exists_poly_root_of_eval_mul_neg hL zero_le_one
    (mul_neg_of_neg_of_pos h0 h1)
  refine ⟨t, ht, ?_⟩
  rw [Polynomial.IsRoot, eval_linePolynomial] at hroot
  exact hroot

end RealAlgebraicSets
