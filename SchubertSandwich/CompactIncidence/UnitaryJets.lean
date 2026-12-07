import SchubertSandwich.RationalRotations.Jet
import SchubertSandwich.CompactIncidence.Frobenius
import Mathlib.Tactic.Linarith

/-! # Derivative bounds for products of unitary factors

Multiplication by unitary values is isometric. First and second derivative bounds therefore
accumulate only the derivative terms, with no exponential factor from the product values.
-/

noncomputable section

namespace CompactIncidence

open RationalRotations
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} {n : ℕ}

/-- The sum of first derivative norms in one direction along a factor list. -/
def jetFirstMass (factors : List (SecondJet ι (Matrix (Fin n) (Fin n) ℂ))) (i : ι) : ℝ :=
  (factors.map fun a => ‖a.first i‖).sum

/-- An empty list contributes no first derivative norm. -/
theorem jetFirstMass_nil (i : ι) : jetFirstMass (n := n) [] i = 0 := rfl

/-- A first factor adds its first derivative norm to the remaining mass. -/
theorem jetFirstMass_cons (a : SecondJet ι (Matrix (Fin n) (Fin n) ℂ))
    (tail : List (SecondJet ι (Matrix (Fin n) (Fin n) ℂ))) (i : ι) :
    jetFirstMass (a :: tail) i = ‖a.first i‖ + jetFirstMass tail i := rfl

/-- An inactive direction contributes zero first derivative mass. -/
theorem jetFirstMass_eq_zero (factors : List (SecondJet ι (Matrix (Fin n) (Fin n) ℂ)))
    (i : ι) : (∀ a ∈ factors, a.first i = 0) → jetFirstMass factors i = 0 := by
  induction factors with
  | nil => intro _; exact jetFirstMass_nil i
  | cons a tail ih =>
    intro hz
    rw [jetFirstMass_cons, hz a List.mem_cons_self, norm_zero, zero_add]
    exact ih fun b hb => hz b (List.mem_cons_of_mem a hb)

/-- The ordered second derivative mass includes the two cross terms between distinct factors. -/
def jetSecondMass (i j : ι) : List (SecondJet ι (Matrix (Fin n) (Fin n) ℂ)) → ℝ
  | [] => 0
  | a :: tail => ‖a.second i j‖ + jetSecondMass i j tail +
      ‖a.first i‖ * jetFirstMass tail j + ‖a.first j‖ * jetFirstMass tail i

/-- An empty list contributes no second derivative norm. -/
theorem jetSecondMass_nil (i j : ι) : jetSecondMass (n := n) i j [] = 0 := rfl

/-- Adding a factor contributes its second derivative and the ordered mixed terms. -/
theorem jetSecondMass_cons (i j : ι) (a : SecondJet ι (Matrix (Fin n) (Fin n) ℂ))
    (tail : List (SecondJet ι (Matrix (Fin n) (Fin n) ℂ))) :
    jetSecondMass i j (a :: tail) = ‖a.second i j‖ + jetSecondMass i j tail +
      ‖a.first i‖ * jetFirstMass tail j + ‖a.first j‖ * jetFirstMass tail i := rfl

/-- If the first direction is inactive in every factor, its mixed mass is zero. -/
theorem jetSecondMass_eq_zero_left (factors : List (SecondJet ι (Matrix (Fin n) (Fin n) ℂ)))
    (i j : ι) : (∀ a ∈ factors, a.first i = 0 ∧ a.second i j = 0) →
    jetSecondMass i j factors = 0 := by
  induction factors with
  | nil => intro _; exact jetSecondMass_nil i j
  | cons a tail ih =>
    intro hz
    have ha := hz a List.mem_cons_self
    have ht : ∀ b ∈ tail, b.first i = 0 ∧ b.second i j = 0 :=
      fun b hb => hz b (List.mem_cons_of_mem a hb)
    rw [jetSecondMass_cons, ha.1, ha.2, norm_zero, ih ht,
      jetFirstMass_eq_zero tail i (fun b hb => (ht b hb).1)]
    simp

/-- If the second direction is inactive in every factor, its mixed mass is zero. -/
theorem jetSecondMass_eq_zero_right (factors : List (SecondJet ι (Matrix (Fin n) (Fin n) ℂ)))
    (i j : ι) : (∀ a ∈ factors, a.first j = 0 ∧ a.second i j = 0) →
    jetSecondMass i j factors = 0 := by
  induction factors with
  | nil => intro _; exact jetSecondMass_nil i j
  | cons a tail ih =>
    intro hz
    have ha := hz a List.mem_cons_self
    have ht : ∀ b ∈ tail, b.first j = 0 ∧ b.second i j = 0 :=
      fun b hb => hz b (List.mem_cons_of_mem a hb)
    rw [jetSecondMass_cons, ha.1, ha.2, norm_zero, ih ht,
      jetFirstMass_eq_zero tail j (fun b hb => (ht b hb).1)]
    simp

/-- The value of a product of unitary-valued jets is unitary. -/
theorem jetProduct_value_unitary (factors : List (SecondJet ι (Matrix (Fin n) (Fin n) ℂ)))
    (hunitary : ∀ a ∈ factors, a.value ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (jetProduct factors).value ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [jetProduct_value]
  apply Submonoid.list_prod_mem
  intro U hU
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hU
  exact hunitary a ha

/-- First derivatives of unitary products are bounded by the sum of factor derivatives. -/
theorem jetProduct_first_norm_le (factors : List (SecondJet ι (Matrix (Fin n) (Fin n) ℂ)))
    (i : ι) : (∀ a ∈ factors, a.value ∈ Matrix.unitaryGroup (Fin n) ℂ) →
    ‖(jetProduct factors).first i‖ ≤ jetFirstMass factors i := by
  induction factors with
  | nil => intro _; simp only [jetProduct_nil, jetOne_first, norm_zero, jetFirstMass_nil, le_refl]
  | cons a tail ih =>
    intro hu
    have ha : a.value ∈ Matrix.unitaryGroup (Fin n) ℂ := hu a List.mem_cons_self
    have ht : ∀ b ∈ tail, b.value ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      fun b hb => hu b (List.mem_cons_of_mem a hb)
    have hproduct : (jetProduct tail).value ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      jetProduct_value_unitary tail ht
    have htailBound : ‖(jetProduct tail).first i‖ ≤ jetFirstMass tail i := ih ht
    rw [jetProduct_cons, jetMul_first, jetFirstMass_cons]
    calc
      ‖a.first i * (jetProduct tail).value + a.value * (jetProduct tail).first i‖ ≤
          ‖a.first i * (jetProduct tail).value‖ + ‖a.value * (jetProduct tail).first i‖ :=
        norm_add_le _ _
      _ = ‖a.first i‖ + ‖(jetProduct tail).first i‖ := by
        rw [frobenius_norm_mul_unitary hproduct,
          frobenius_norm_unitary_mul ha]
      _ ≤ ‖a.first i‖ + jetFirstMass tail i := by linarith

/-- Second derivatives of unitary products are bounded by the ordered derivative mass. -/
theorem jetProduct_second_norm_le (factors : List (SecondJet ι (Matrix (Fin n) (Fin n) ℂ)))
    (i j : ι) : (∀ a ∈ factors, a.value ∈ Matrix.unitaryGroup (Fin n) ℂ) →
    ‖(jetProduct factors).second i j‖ ≤ jetSecondMass i j factors := by
  induction factors with
  | nil =>
    intro _
    simp only [jetProduct_nil, jetOne_second, norm_zero, jetSecondMass_nil, le_refl]
  | cons a tail ih =>
    intro hu
    have ha : a.value ∈ Matrix.unitaryGroup (Fin n) ℂ := hu a List.mem_cons_self
    have ht : ∀ b ∈ tail, b.value ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      fun b hb => hu b (List.mem_cons_of_mem a hb)
    have hv : (jetProduct tail).value ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      jetProduct_value_unitary tail ht
    have hi := jetProduct_first_norm_le tail i ht
    have hj := jetProduct_first_norm_le tail j ht
    have hs : ‖(jetProduct tail).second i j‖ ≤ jetSecondMass i j tail := ih ht
    have hcross₁ : ‖a.first i * (jetProduct tail).first j‖ ≤
        ‖a.first i‖ * jetFirstMass tail j := by
      refine (norm_mul_le _ _).trans ?_
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hj (norm_nonneg (a.first i))
    have hcross₂ : ‖a.first j * (jetProduct tail).first i‖ ≤
        ‖a.first j‖ * jetFirstMass tail i := by
      refine (norm_mul_le _ _).trans ?_
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hi (norm_nonneg (a.first j))
    have hleft := frobenius_norm_mul_unitary hv (a.second i j)
    have hright := frobenius_norm_unitary_mul ha ((jetProduct tail).second i j)
    have h₁ := norm_add_le (a.second i j * (jetProduct tail).value)
      (a.first i * (jetProduct tail).first j)
    have h₂ := norm_add_le (a.second i j * (jetProduct tail).value +
      a.first i * (jetProduct tail).first j) (a.first j * (jetProduct tail).first i)
    have h₃ := norm_add_le (a.second i j * (jetProduct tail).value +
      a.first i * (jetProduct tail).first j + a.first j * (jetProduct tail).first i)
      (a.value * (jetProduct tail).second i j)
    rw [jetProduct_cons, jetMul_second, jetSecondMass_cons]
    linarith

end CompactIncidence
