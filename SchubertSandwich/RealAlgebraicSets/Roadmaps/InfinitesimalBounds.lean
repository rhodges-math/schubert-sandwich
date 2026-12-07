import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-! # Bounded and infinitesimal arithmetic over an ordered extension

Bounded elements form a subring and the elements smaller than every
positive element of the base field form an ideal in the bounded subring.
The estimates below are the operations needed to evaluate a relation.
-/

namespace RealAlgebraicSets

open Polynomial

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

/-- An element lies within some positive base-field bound. -/
def BoundedOver (f : K →+* L) (x : L) : Prop := ∃ b : K, 0 < b ∧ |x| ≤ f b

/-- An element lies strictly within every positive base-field bound. -/
def InfinitesimalOver (f : K →+* L) (x : L) : Prop := ∀ b : K, 0 < b → |x| < f b

variable {f : K →+* L} {x y : L}

/-- Every element of the embedded base field is bounded over that field. -/
theorem BoundedOver.map (hf : StrictMono f) (a : K) : BoundedOver f (f a) := by
  refine ⟨|a| + 1, by positivity, ?_⟩
  have h : |f a| = f |a| := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by simpa using hf.monotone h)]
    · rw [abs_of_nonpos h, abs_of_nonpos (by simpa using hf.monotone h), map_neg]
  rw [h]
  exact hf.monotone (le_add_of_nonneg_right zero_le_one)

/-- The sum of two bounded elements is bounded over the base field. -/
theorem BoundedOver.add (hx : BoundedOver f x) (hy : BoundedOver f y) : BoundedOver f (x + y) := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  refine ⟨a + b, add_pos ha hb, ?_⟩
  rw [map_add]
  exact (abs_add_le _ _).trans (add_le_add hax hby)

/-- The product of two bounded elements is bounded over the base field. -/
theorem BoundedOver.mul (hx : BoundedOver f x) (hy : BoundedOver f y) : BoundedOver f (x * y) := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  refine ⟨a * b, mul_pos ha hb, ?_⟩
  rw [map_mul, abs_mul]
  exact mul_le_mul hax hby (abs_nonneg _) ((abs_nonneg _).trans hax)

/-- Every natural power of a bounded element remains bounded. -/
theorem BoundedOver.pow (hf : StrictMono f) (hx : BoundedOver f x) (n : ℕ) : BoundedOver f
    (x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using BoundedOver.map hf 1
  | succ n ih => simpa only [pow_succ] using ih.mul hx

/-- Evaluating a base-field polynomial at a bounded element gives a bounded value. -/
theorem BoundedOver.eval₂ (hf : StrictMono f) (hx : BoundedOver f x) (p : Polynomial K) :
    BoundedOver f (p.eval₂ f x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval₂_add] using hp.add hq
  | monomial n a => simpa only [eval₂_monomial] using (BoundedOver.map hf a).mul (hx.pow hf n)

/-- Evaluating a bivariate base-field polynomial at bounded arguments gives a bounded value. -/
theorem BoundedOver.aevalAeval [Algebra K L] (hf : StrictMono (algebraMap K L))
    {x y : L} (hx : BoundedOver (algebraMap K L) x) (hy : BoundedOver (algebraMap K L) y)
    (p : Polynomial (Polynomial K)) : BoundedOver (algebraMap K L) (p.aevalAeval x y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | monomial n c =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_def]
    exact (hx.eval₂ hf c).mul (hy.pow hf n)

omit [IsStrictOrderedRing L] in
/-- Every infinitesimal is bounded over the base field. -/
theorem InfinitesimalOver.bounded (hx : InfinitesimalOver f x) : BoundedOver f x :=
  ⟨1, zero_lt_one, (hx 1 zero_lt_one).le⟩

omit [IsStrictOrderedRing K] [IsStrictOrderedRing L] in
/-- The negative of an infinitesimal is infinitesimal. -/
theorem InfinitesimalOver.neg (hx : InfinitesimalOver f x) : InfinitesimalOver f (-x) := by
  intro r hr
  simpa only [abs_neg] using hx r hr

/-- The sum of two infinitesimals is infinitesimal. -/
theorem InfinitesimalOver.add (hx : InfinitesimalOver f x) (hy : InfinitesimalOver f y) :
    InfinitesimalOver f (x + y) := by
  intro r hr
  have hf : f (r / 2) + f (r / 2) = f r := by rw [← map_add, add_halves]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (hx _ (half_pos hr))
    (hy _ (half_pos hr))).trans_eq hf)

/-- The product of an infinitesimal and a bounded element is infinitesimal. -/
theorem InfinitesimalOver.mul_bounded (hf : StrictMono f) (hx : InfinitesimalOver f x)
    (hy : BoundedOver f y) : InfinitesimalOver f (x * y) := by
  obtain ⟨b, hb, hbound⟩ := hy
  intro r hr
  have hprod : f (r / b) * f b = f r := by rw [← map_mul, div_mul_cancel₀ _ hb.ne']
  have hpb : 0 < f b := by simpa only [map_zero] using hf hb
  rw [abs_mul]
  exact ((mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right (hx _ (div_pos hr hb)) hpb)).trans_eq hprod

end RealAlgebraicSets
