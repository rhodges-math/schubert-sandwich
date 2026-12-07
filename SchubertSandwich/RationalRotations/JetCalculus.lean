import SchubertSandwich.RationalRotations.Jet
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Ring.Periodic

/-!
# Derivative arrays of products

The second jet of a differentiable function records evaluations of its Fréchet derivative
and the derivatives of these evaluations. Jet multiplication computes these arrays for a
product of twice differentiable functions with noncommutative values.
-/

namespace RationalRotations

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The value and first two directional derivative arrays of a function. -/
noncomputable def secondJet (directions : ι → E) (f : E → F) (x : E) : SecondJet ι F where
  value := f x
  first i := fderiv ℝ f x (directions i)
  second i j := fderiv ℝ (fun y => fderiv ℝ f y (directions i)) x (directions j)

/-- The value component of a function's jet is its value at the specified point. -/
theorem secondJet_value (directions : ι → E) (f : E → F) (x : E) :
    (secondJet directions f x).value = f x := rfl

/-- The first array consists of directional evaluations of the Fréchet derivative. -/
theorem secondJet_first (directions : ι → E) (f : E → F) (x : E) (i : ι) :
    (secondJet directions f x).first i = fderiv ℝ f x (directions i) := rfl

/-- The second array differentiates each first directional evaluation in the second direction. -/
theorem secondJet_second (directions : ι → E) (f : E → F) (x : E) (i j : ι) :
    (secondJet directions f x).second i j =
      fderiv ℝ (fun y => fderiv ℝ f y (directions i)) x (directions j) := rfl

/-- Reindexing the direction family reindexes each selected jet component. -/
theorem jetComponent_secondJet_reindex {κ : Type*} (directions : ι → E)
    (f : E → F) (x : E) (reindex : κ → ι) (order : Fin 3) (i j : κ) :
    jetComponent (secondJet (fun k => directions (reindex k)) f x) order i j =
      jetComponent (secondJet directions f x) order (reindex i) (reindex j) := by
  unfold jetComponent
  split <;> rfl

/-- A translation period of a function is also a period of its Fréchet derivative. -/
theorem fderiv_periodic {f : E → F} {a : E} (hf : Function.Periodic f a) :
    Function.Periodic (fderiv ℝ f) a := by
  intro x
  rw [← fderiv_comp_add_right, hf.funext]

/-- Constant translation periods preserve the value and both directional derivative arrays. -/
theorem secondJet_periodic (directions : ι → E) {f : E → F} {a : E}
    (hf : Function.Periodic f a) : Function.Periodic (secondJet directions f) a := by
  intro x
  apply SecondJet.ext
  · exact hf x
  · intro i
    exact congrArg (fun d => d (directions i)) (fderiv_periodic hf x)
  · intro i j
    have hfirst : Function.Periodic (fun y => fderiv ℝ f y (directions i)) a :=
      fun y => congrArg (fun d => d (directions i)) (fderiv_periodic hf y)
    exact congrArg (fun d => d (directions j)) (fderiv_periodic hfirst x)

/-- Negating a function negates its value and both directional derivative arrays. -/
theorem secondJet_neg (directions : ι → E) (f : E → F) (x : E) :
    secondJet directions (fun y => -f y) x = (secondJet directions f x).map Neg.neg := by
  ext <;> simp only [secondJet, SecondJet.map, fderiv_fun_neg, neg_apply]

/-- A constant function has zero first and second derivative arrays. -/
theorem secondJet_const (directions : ι → E) (c : F) (x : E) :
    secondJet directions (fun _ => c) x = ⟨c, fun _ => 0, fun _ _ => 0⟩ := by
  ext <;> simp only [secondJet, fderiv_const_apply, zero_apply]

/-- Adding a constant changes only the value component of a second jet. -/
theorem secondJet_add_const (directions : ι → E) (f : E → F) (c : F) (x : E) :
    secondJet directions (fun y => f y + c) x =
      ⟨f x + c, (secondJet directions f x).first, (secondJet directions f x).second⟩ := by
  apply SecondJet.ext
  · rfl
  · intro i
    simp only [secondJet, fderiv_add_const]
  · intro i j
    simp only [secondJet, fderiv_add_const]

/-- A constant affects exactly the value component of the selected jet entry. -/
theorem jetComponent_secondJet_add_const (directions : ι → E) (f : E → F)
    (c : F) (x : E) (order : Fin 3) (i j : ι) :
    jetComponent (secondJet directions (fun y => f y + c) x) order i j =
      jetComponent (secondJet directions f x) order i j + if order.val = 0 then c else 0 := by
  rw [secondJet_add_const]
  rcases order with ⟨_ | _ | k, h⟩ <;>
    simp only [jetComponent, secondJet, ite_true, ite_false, add_zero,
      Nat.reduceEqDiff]

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The Fréchet product rule evaluated in a direction preserves the order of the factors. -/
theorem fderiv_mul_apply {f g : E → R} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  rw [fderiv_fun_mul' hf hg]
  change f x * fderiv ℝ g x v + fderiv ℝ f x v * g x = _
  exact add_comm _ _

/-- Jet multiplication computes the first two derivative arrays of a product. -/
theorem secondJet_mul (directions : ι → E) {f g : E → R}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf₂ : Differentiable ℝ (fderiv ℝ f)) (hg₂ : Differentiable ℝ (fderiv ℝ g)) (x : E) :
    secondJet directions (fun y => f y * g y) x =
      jetMul (secondJet directions f x) (secondJet directions g x) := by
  apply SecondJet.ext
  · rfl
  · intro i
    exact fderiv_mul_apply (hf x) (hg x) (directions i)
  · intro i j
    have hfirst : (fun y => fderiv ℝ (fun z => f z * g z) y (directions i)) =
        fun y => fderiv ℝ f y (directions i) * g y + f y * fderiv ℝ g y (directions i) := by
      funext y
      exact fderiv_mul_apply (hf y) (hg y) (directions i)
    have hdf : Differentiable ℝ (fun y => fderiv ℝ f y (directions i)) :=
      hf₂.clm_apply (differentiable_const _)
    have hdg : Differentiable ℝ (fun y => fderiv ℝ g y (directions i)) :=
      hg₂.clm_apply (differentiable_const _)
    change fderiv ℝ (fun y => fderiv ℝ (fun z => f z * g z) y (directions i)) x
      (directions j) = _
    rw [hfirst, fderiv_fun_add
      (f := fun y => fderiv ℝ f y (directions i) * g y)
      (g := fun y => f y * fderiv ℝ g y (directions i))
      ((hdf.mul hg) x) ((hf.mul hdg) x)]
    rw [add_apply,
      fderiv_mul_apply (hdf x) (hg x) (directions j),
      fderiv_mul_apply (hf x) (hdg x) (directions j)]
    simp only [jetMul_second, secondJet_value, secondJet_first, secondJet_second, add_assoc]

/-- The jet of an ordered finite product is the product of the individual jets. -/
theorem secondJet_prod (directions : ι → E) (factors : List (E → R))
    (h : ∀ f ∈ factors, ContDiff ℝ 2 f) (x : E) :
    secondJet directions (fun y => (factors.map (fun f => f y)).prod) x =
      jetProduct (factors.map (fun f => secondJet directions f x)) := by
  induction factors with
  | nil => simp [secondJet_const, jetProduct, jetOne]
  | cons f tail ih =>
    have hf := h f List.mem_cons_self
    have ht : ∀ g ∈ tail, ContDiff ℝ 2 g := fun g hg => h g (List.mem_cons_of_mem f hg)
    have hprod : ContDiff ℝ 2 (fun y => (tail.map (fun g => g y)).prod) := by
      clear ih h hf
      induction tail with
      | nil => simpa using (contDiff_const : ContDiff ℝ 2 (fun _ : E => (1 : R)))
      | cons g rest ihr =>
        exact (ht g List.mem_cons_self).mul
          (ihr (fun k hk => ht k (List.mem_cons_of_mem g hk)))
    simp only [List.map_cons, List.prod_cons, jetProduct_cons]
    rw [secondJet_mul directions (hf.differentiable (by norm_num))
      (hprod.differentiable (by norm_num))
      (((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.differentiable (by norm_num))
      (((contDiff_succ_iff_fderiv (n := 1)).mp hprod).2.2.differentiable (by norm_num)),
      ih ht]

end RationalRotations
