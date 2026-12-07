import SchubertSandwich.DyadicEvaluation.Products
import SchubertSandwich.RationalRotations.JetLinear

/-!
# Scalar derivatives in several coordinate directions

A one-variable jet lifts along scalar direction coefficients. The linear chain rule identifies
this lift with the derivative array of a scalar function composed with a continuous linear map.
-/

namespace DyadicEvaluation

open RationalRotations

/-- A unary derivative array expressed in several scalar direction coefficients. -/
def liftUnaryJet {ι R : Type*} [Mul R] (d : ι → R) (a : SecondJet Unit R) : SecondJet ι R :=
  ⟨a.value, fun i => a.first () * d i, fun i j => a.second () () * d i * d j⟩


/-- A ring homomorphism commutes with lifting a unary derivative array. -/
theorem liftUnaryJet_map {ι R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (d : ι → R) (a : SecondJet Unit R) :
    (liftUnaryJet d a).map f = liftUnaryJet (fun i => f (d i)) (a.map f) := by
  ext <;> simp only [SecondJet.map, liftUnaryJet, map_mul]

/-- Dividing every unary numerator by a common denominator commutes with coordinate lifting. -/
theorem liftUnaryJet_quotient {ι R : Type*} [Field R]
    (d : ι → R) (a : SecondJet Unit R) (e : R) :
    (liftUnaryJet d a).map (fun x => x / e) = liftUnaryJet d (a.map fun x => x / e) := by
  ext <;> simp only [SecondJet.map, liftUnaryJet, div_mul_eq_mul_div]

/-- Scalar coefficients bounded by one preserve a uniform derivative-array bound. -/
theorem liftUnaryJet_bound {ι : Type*} {d : ι → ℝ} {a : SecondJet Unit ℝ} {M : ℝ}
    (hd : ∀ i, |d i| ≤ 1) (ha : JetBound a M) : JetBound (liftUnaryJet d a) M := by
  refine ⟨ha.1, fun i => ?_, fun i j => ?_⟩
  · change |a.first () * d i| ≤ M
    rw [abs_mul]
    exact (mul_le_mul (ha.2.1 ()) (hd i) (abs_nonneg _) (le_trans (abs_nonneg _) ha.1)).trans_eq
      (mul_one M)
  · change |a.second () () * d i * d j| ≤ M
    rw [abs_mul, abs_mul]
    have h := mul_le_mul (ha.2.2 () ()) (hd i) (abs_nonneg _)
      (le_trans (abs_nonneg _) ha.1)
    rw [mul_one] at h
    exact (mul_le_mul h (hd j) (abs_nonneg _) (le_trans (abs_nonneg _) ha.1)).trans_eq
      (mul_one M)

/-- Scalar coefficients bounded by one preserve a uniform derivative-array error. -/
theorem liftUnaryJet_close {ι : Type*} {d : ι → ℝ} {a b : SecondJet Unit ℝ} {ε : ℝ}
    (hd : ∀ i, |d i| ≤ 1) (hab : JetClose a b ε) :
    JetClose (liftUnaryJet d a) (liftUnaryJet d b) ε := by
  refine ⟨hab.1, fun i => ?_, fun i j => ?_⟩
  · change |a.first () * d i - b.first () * d i| ≤ ε
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul (hab.2.1 ()) (hd i) (abs_nonneg _)
      (le_trans (abs_nonneg _) hab.1)).trans_eq (mul_one ε)
  · change |a.second () () * d i * d j - b.second () () * d i * d j| ≤ ε
    rw [← sub_mul, ← sub_mul, abs_mul, abs_mul]
    have h := mul_le_mul (hab.2.2 () ()) (hd i) (abs_nonneg _)
      (le_trans (abs_nonneg _) hab.1)
    rw [mul_one] at h
    exact (mul_le_mul h (hd j) (abs_nonneg _)
      (le_trans (abs_nonneg _) hab.1)).trans_eq (mul_one ε)

/-- A scalar linear change of variables multiplies unary derivatives by its direction values. -/
theorem secondJet_scalar_linear {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (directions : ι → E) (L : E →L[ℝ] ℝ) {f g h : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x) (x : E) :
    secondJet directions (fun y => f (L y)) x =
      liftUnaryJet (fun i => L (directions i))
        ⟨f (L x), fun _ => g (L x), fun _ _ => h (L x)⟩ := by
  have hfirst (y : E) (i : ι) :
      fderiv ℝ (fun z => f (L z)) y (directions i) = g (L y) * L (directions i) := by
    rw [fderiv_comp_linear_apply L (hf _).differentiableAt,
      fderiv_eq_deriv_mul, (hf _).deriv]
  apply SecondJet.ext
  · rfl
  · intro i
    exact hfirst x i
  · intro i j
    have heq : (fun y => fderiv ℝ (fun z => f (L z)) y (directions i)) =
        fun y => g (L y) * L (directions i) := funext fun y => hfirst y i
    change fderiv ℝ (fun y => fderiv ℝ (fun z => f (L z)) y (directions i)) x
      (directions j) = _
    have hgL : DifferentiableAt ℝ (fun y : E => g (L y)) x :=
      (hg _).differentiableAt.comp x L.differentiableAt
    rw [heq, fderiv_mul_const (c := fun y : E => g (L y)) hgL (L (directions i)),
      smul_apply, smul_eq_mul,
      fderiv_comp_linear_apply L (hg _).differentiableAt,
      fderiv_eq_deriv_mul, (hg _).deriv]
    change _ = h (L x) * L (directions i) * L (directions j)
    ring

/-- A twice differentiable scalar function has a differentiable Fréchet derivative after
composition with a continuous linear functional. -/
theorem differentiable_fderiv_scalar_linear {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) {f g h : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x) :
    Differentiable ℝ (fderiv ℝ (fun y => f (L y))) := by
  have heq : fderiv ℝ (fun y => f (L y)) = fun y => g (L y) • L := by
    funext y
    ext v
    rw [fderiv_comp_linear_apply L (hf _).differentiableAt,
      fderiv_eq_deriv_mul, (hf _).deriv]
    rfl
  rw [heq]
  have hgL : Differentiable ℝ (fun y => g (L y)) :=
    fun y => (hg _).differentiableAt.comp y L.differentiableAt
  exact hgL.smul_const L

/-- Linear scalar substitution lifts the unary derivative array by its direction coefficients. -/
theorem secondJet_scalar_linear_unary {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (directions : ι → E) (L : E →L[ℝ] ℝ)
    {f g h : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x) (x : E) :
    secondJet directions (fun y => f (L y)) x =
      liftUnaryJet (fun i => L (directions i))
        (secondJet (fun _ : Unit => (1 : ℝ)) f (L x)) := by
  have hu := secondJet_scalar_linear (fun _ : Unit => (1 : ℝ))
    (ContinuousLinearMap.id ℝ ℝ) hf hg (L x)
  simp only [ContinuousLinearMap.id_apply, liftUnaryJet, mul_one] at hu
  rw [secondJet_scalar_linear directions L hf hg x, hu]

end DyadicEvaluation
