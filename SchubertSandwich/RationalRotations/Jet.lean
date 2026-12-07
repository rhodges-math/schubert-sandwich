import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Products with derivatives through order two

A second jet records a value, its first derivatives, and its second derivatives in indexed
directions. Multiplication accumulates these arrays by the product rule, preserving factor order
for matrix-valued functions.
-/

namespace RationalRotations

/-- The value and first two indexed derivative arrays of a function at a point. -/
structure SecondJet (ι R : Type*) where
  /-- The function value. -/
  value : R
  /-- The first derivative in each indexed direction. -/
  first : ι → R
  /-- The derivative in the second indexed direction of each first derivative. -/
  second : ι → ι → R

/-- Two second jets agree when their value and derivative entries agree. -/
@[ext] theorem SecondJet.ext {ι R : Type*} {a b : SecondJet ι R}
    (hv : a.value = b.value) (hf : ∀ i, a.first i = b.first i)
    (hs : ∀ i j, a.second i j = b.second i j) : a = b := by
  cases a
  cases b
  cases hv
  have hfirst := funext hf
  have hsecond := funext fun i => funext (hs i)
  cases hfirst
  cases hsecond
  rfl

/-- Apply a coefficient function to the value and both derivative arrays. -/
def SecondJet.map {ι R S : Type*} (a : SecondJet ι R) (f : R → S) : SecondJet ι S :=
  ⟨f a.value, fun i => f (a.first i), fun i j => f (a.second i j)⟩

/-- Mapping a jet maps its value component. -/
theorem SecondJet.map_value {ι R S : Type*} (a : SecondJet ι R) (f : R → S) :
    (a.map f).value = f a.value := rfl

/-- Mapping a jet maps each first derivative component. -/
theorem SecondJet.map_first {ι R S : Type*} (a : SecondJet ι R) (f : R → S) (i : ι) :
    (a.map f).first i = f (a.first i) := rfl

/-- Mapping a jet maps each second derivative component. -/
theorem SecondJet.map_second {ι R S : Type*} (a : SecondJet ι R) (f : R → S) (i j : ι) :
    (a.map f).second i j = f (a.second i j) := rfl

/-- Successive component maps compose on the derivative array. -/
theorem SecondJet.map_map {ι R S T : Type*} (a : SecondJet ι R) (f : R → S) (g : S → T) :
    (a.map f).map g = a.map (fun x => g (f x)) := rfl

/-- Select a value, first directional derivative, or mixed second directional derivative. -/
def jetComponent {ι R : Type*} (a : SecondJet ι R) (order : Fin 3) (i j : ι) : R :=
  match order.val with
  | 0 => a.value
  | 1 => a.first i
  | _ => a.second i j

/-- Component selection commutes with a map on every derivative-array coefficient. -/
theorem jetComponent_map {ι R S : Type*} (a : SecondJet ι R) (f : R → S)
    (order : Fin 3) (i j : ι) :
    jetComponent (a.map f) order i j = f (jetComponent a order i j) := by
  unfold jetComponent
  split <;> rfl

/-- Select the value, first derivative, or second derivative of a one-direction jet. -/
def unaryJetComponent {R : Type*} (a : SecondJet Unit R) (order : Fin 3) : R :=
  jetComponent a order () ()

/-- The value and derivative arrays of the constant multiplicative identity. -/
def jetOne {ι R : Type*} [Zero R] [One R] : SecondJet ι R := ⟨1, fun _ => 0, fun _ _ => 0⟩

/-- The constant identity jet has identity value. -/
@[simp] private theorem jetOne_value {ι R : Type*} [Zero R] [One R] :
    (jetOne : SecondJet ι R).value = 1 := rfl

/-- Every first derivative of the constant identity jet is zero. -/
@[simp] theorem jetOne_first {ι R : Type*} [Zero R] [One R] (i : ι) :
    (jetOne : SecondJet ι R).first i = 0 := rfl

/-- Every mixed second derivative of the constant identity jet is zero. -/
@[simp] theorem jetOne_second {ι R : Type*} [Zero R] [One R] (i j : ι) :
    (jetOne : SecondJet ι R).second i j = 0 := rfl

/-- The value and derivative arrays of an ordered product through derivative order two. -/
def jetMul {ι R : Type*} [Semiring R] (a b : SecondJet ι R) : SecondJet ι R where
  value := a.value * b.value
  first i := a.first i * b.value + a.value * b.first i
  second i j := a.second i j * b.value + a.first i * b.first j +
    a.first j * b.first i + a.value * b.second i j

/-- A jet product multiplies the two values in their original order. -/
theorem jetMul_value {ι R : Type*} [Semiring R] (a b : SecondJet ι R) :
    (jetMul a b).value = a.value * b.value := rfl

/-- The first derivative array of a product is the ordered two-term product rule. -/
theorem jetMul_first {ι R : Type*} [Semiring R] (a b : SecondJet ι R) (i : ι) :
    (jetMul a b).first i = a.first i * b.value + a.value * b.first i := rfl

/-- The second derivative array of a product is the ordered four-term product rule. -/
theorem jetMul_second {ι R : Type*} [Semiring R] (a b : SecondJet ι R) (i j : ι) :
    (jetMul a b).second i j = a.second i j * b.value + a.first i * b.first j +
      a.first j * b.first i + a.value * b.second i j := rfl

/-- Ring homomorphisms act componentwise on the derivative-array product rule. -/
theorem jetMul_map {ι R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (a b : SecondJet ι R) :
    (jetMul a b).map f = jetMul (a.map f) (b.map f) := by
  ext <;> simp only [SecondJet.map, jetMul, map_add, map_mul]

/-- The value and first two derivative arrays of an ordered finite product. -/
def jetProduct {ι R : Type*} [Semiring R] : List (SecondJet ι R) → SecondJet ι R
  | [] => jetOne
  | a :: tail => jetMul a (jetProduct tail)

/-- An empty product has constant identity jet. -/
theorem jetProduct_nil {ι R : Type*} [Semiring R] :
    jetProduct ([] : List (SecondJet ι R)) = jetOne := rfl

/-- Adding a first factor updates all derivative arrays by jet multiplication. -/
theorem jetProduct_cons {ι R : Type*} [Semiring R] (a : SecondJet ι R)
    (tail : List (SecondJet ι R)) : jetProduct (a :: tail) = jetMul a (jetProduct tail) := rfl

/-- The accumulated value is the ordered product of the factor values. -/
theorem jetProduct_value {ι R : Type*} [Semiring R] (factors : List (SecondJet ι R)) :
    (jetProduct factors).value = (factors.map SecondJet.value).prod := by
  induction factors with
  | nil => rfl
  | cons a tail ih =>
    simp only [jetProduct_cons, jetMul_value, List.map_cons, List.prod_cons, ih]

/-- A ring homomorphism commutes with the ordered product of derivative arrays. -/
theorem jetProduct_map {ι R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (factors : List (SecondJet ι R)) :
    (jetProduct factors).map f = jetProduct (factors.map fun a => a.map f) := by
  induction factors with
  | nil =>
    apply SecondJet.ext
    · exact map_one f
    · intro i
      exact map_zero f
    · intro i j
      exact map_zero f
  | cons a tail ih =>
    rw [jetProduct_cons, jetMul_map, ih, List.map_cons, jetProduct_cons]

end RationalRotations
