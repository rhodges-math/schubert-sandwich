import SchubertSandwich.CompactIncidence.UnitaryJets
import SchubertSandwich.RationalRotations.JetLinear
import Mathlib.Data.List.Pairwise
import Mathlib.Topology.Algebra.Module.Star

/-! # Disjoint coordinate support for unitary factors

Each polar factor uses its own radius and angle, and each terminal phase uses its own
angle. Disjoint support keeps coordinate derivatives bounded independently of word length.
-/

namespace CompactIncidence

open RationalRotations
open scoped Matrix.Norms.Frobenius

/-- A unitary factor with bounded derivatives supported on a finite coordinate set. -/
structure UnitaryFactor (ι : Type*) (n : ℕ) where
  /-- The exact value and first two derivative arrays. -/
  jet : SecondJet ι (Matrix (Fin n) (Fin n) ℂ)
  /-- The source coordinates used by this factor. -/
  support : Finset ι
  /-- The factor value is unitary. -/
  value_unitary : jet.value ∈ Matrix.unitaryGroup (Fin n) ℂ
  /-- First derivatives vanish outside the coordinate support. -/
  first_zero : ∀ i, i ∉ support → jet.first i = 0
  /-- Mixed derivatives vanish when either coordinate is outside the support. -/
  second_zero : ∀ i j, i ∉ support ∨ j ∉ support → jet.second i j = 0
  /-- Every first coordinate derivative has Frobenius norm at most twenty. -/
  first_norm_le : ∀ i, ‖jet.first i‖ ≤ 20
  /-- Every second coordinate derivative has Frobenius norm at most four hundred. -/
  second_norm_le : ∀ i j, ‖jet.second i j‖ ≤ 400

variable {ι : Type*} {n : ℕ}

/-- A constant unitary matrix is a supported factor with empty support. -/
def UnitaryFactor.constant (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : UnitaryFactor ι n where
  jet := ⟨U, fun _ => 0, fun _ _ => 0⟩
  support := ∅
  value_unitary := hU
  first_zero _ _ := rfl
  second_zero _ _ _ := rfl
  first_norm_le _ := by simp
  second_norm_le _ _ := by simp

/-- Taking the matrix adjoint preserves support and all derivative norm bounds. -/
def UnitaryFactor.adjoint (a : UnitaryFactor ι n) : UnitaryFactor ι n where
  jet := a.jet.map star
  support := a.support
  value_unitary := Unitary.star_mem a.value_unitary
  first_zero i hi := by simp only [SecondJet.map_first, a.first_zero i hi, star_zero]
  second_zero i j hij := by
    simp only [SecondJet.map_second, a.second_zero i j hij, star_zero]
  first_norm_le i := by
    simpa only [SecondJet.map_first, norm_star] using a.first_norm_le i
  second_norm_le i j := by
    simpa only [SecondJet.map_second, norm_star] using a.second_norm_le i j

/-- A constant factor records the constant jet. -/
theorem UnitaryFactor.constant_jet (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (UnitaryFactor.constant (ι := ι) U hU).jet = ⟨U, fun _ => 0, fun _ _ => 0⟩ := rfl

/-- A constant factor uses no source coordinates. -/
theorem UnitaryFactor.constant_support (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (UnitaryFactor.constant (ι := ι) U hU).support = ∅ := rfl

/-- The adjoint factor acts by the adjoint on every jet component. -/
theorem UnitaryFactor.adjoint_jet (a : UnitaryFactor ι n) :
    a.adjoint.jet = a.jet.map star := rfl

/-- Taking the adjoint leaves the coordinate support unchanged. -/
theorem UnitaryFactor.adjoint_support (a : UnitaryFactor ι n) :
    a.adjoint.support = a.support := rfl

/-- The derivative jet of an adjoint is the componentwise adjoint jet. -/
theorem secondJet_adjoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (directions : ι → E) {f : E → Matrix (Fin n) (Fin n) ℂ}
    (hf : Differentiable ℝ f) (hf₂ : Differentiable ℝ (fderiv ℝ f)) (x : E) :
    secondJet directions (fun y => star (f y)) x = (secondJet directions f x).map star := by
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ).toContinuousLinearMap
  convert secondJet_linear_comp directions L hf hf₂ x using 1 <;> rfl

private theorem first_mass_zero_of_avoid (factors : List (UnitaryFactor ι n)) (i : ι)
    (havoid : ∀ a ∈ factors, i ∉ a.support) :
    jetFirstMass (factors.map UnitaryFactor.jet) i = 0 := by
  apply jetFirstMass_eq_zero
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact a.first_zero i (havoid a ha)

private theorem second_mass_zero_of_avoid_left (factors : List (UnitaryFactor ι n))
    (i j : ι) (havoid : ∀ a ∈ factors, i ∉ a.support) :
    jetSecondMass i j (factors.map UnitaryFactor.jet) = 0 := by
  apply jetSecondMass_eq_zero_left
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact ⟨a.first_zero i (havoid a ha), a.second_zero i j (Or.inl (havoid a ha))⟩

private theorem second_mass_zero_of_avoid_right (factors : List (UnitaryFactor ι n))
    (i j : ι) (havoid : ∀ a ∈ factors, j ∉ a.support) :
    jetSecondMass i j (factors.map UnitaryFactor.jet) = 0 := by
  apply jetSecondMass_eq_zero_right
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact ⟨a.first_zero j (havoid a ha), a.second_zero i j (Or.inr (havoid a ha))⟩

/-- Pairwise disjoint supports bound each first derivative mass by twenty. -/
theorem jetFirstMass_supported_le [DecidableEq ι] (factors : List (UnitaryFactor ι n))
    (i : ι) : factors.Pairwise (fun a b => Disjoint a.support b.support) →
    jetFirstMass (factors.map UnitaryFactor.jet) i ≤ 20 := by
  induction factors with
  | nil => intro _; simp only [List.map_nil, jetFirstMass_nil]; norm_num
  | cons a tail ih =>
    intro hpairwise
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpairwise
    have hbound := ih htail
    rw [List.map_cons, jetFirstMass_cons]
    by_cases hi : i ∈ a.support
    · have havoid : ∀ b ∈ tail, i ∉ b.support := by
        intro b hb hbi
        exact Finset.disjoint_left.mp (hhead b hb) hi hbi
      rw [first_mass_zero_of_avoid tail i havoid, add_zero]
      exact a.first_norm_le i
    · rw [a.first_zero i hi, norm_zero, zero_add]
      exact hbound

/-- Pairwise disjoint supports bound each second derivative mass by four hundred. -/
theorem jetSecondMass_supported_le [DecidableEq ι] (factors : List (UnitaryFactor ι n))
    (i j : ι) : factors.Pairwise (fun a b => Disjoint a.support b.support) →
    jetSecondMass i j (factors.map UnitaryFactor.jet) ≤ 400 := by
  induction factors with
  | nil => intro _; simp only [List.map_nil, jetSecondMass_nil]; norm_num
  | cons a tail ih =>
    intro hpairwise
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpairwise
    have hiBound := jetFirstMass_supported_le tail i htail
    have hjBound := jetFirstMass_supported_le tail j htail
    have hsBound := ih htail
    have havoid (k : ι) (hk : k ∈ a.support) : ∀ b ∈ tail, k ∉ b.support := by
      intro b hb hbk
      exact Finset.disjoint_left.mp (hhead b hb) hk hbk
    rw [List.map_cons, jetSecondMass_cons]
    by_cases hi : i ∈ a.support
    · rw [second_mass_zero_of_avoid_left tail i j (havoid i hi),
        first_mass_zero_of_avoid tail i (havoid i hi), mul_zero, add_zero]
      by_cases hj : j ∈ a.support
      · rw [first_mass_zero_of_avoid tail j (havoid j hj), mul_zero, add_zero, add_zero]
        exact (a.second_norm_le i j).trans (by norm_num)
      · rw [a.second_zero i j (Or.inr hj), norm_zero, zero_add]
        have hscale := mul_le_mul_of_nonneg_left hjBound (norm_nonneg (a.jet.first i))
        nlinarith [a.first_norm_le i]
    · by_cases hj : j ∈ a.support
      · rw [second_mass_zero_of_avoid_right tail i j (havoid j hj),
          first_mass_zero_of_avoid tail j (havoid j hj), mul_zero,
          a.second_zero i j (Or.inl hi), norm_zero, zero_add, zero_add]
        have hscale := mul_le_mul_of_nonneg_left hiBound (norm_nonneg (a.jet.first j))
        nlinarith [a.first_norm_le j]
      · rw [a.first_zero i hi, a.first_zero j hj,
          a.second_zero i j (Or.inl hi), norm_zero, zero_mul, zero_mul,
          zero_add, add_zero, add_zero]
        exact hsBound

private theorem factor_values_unitary (factors : List (UnitaryFactor ι n)) :
    ∀ b ∈ factors.map UnitaryFactor.jet, b.value ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  intro b hb
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
  exact a.value_unitary

/-- A unitary product with disjoint coordinate supports has first derivatives bounded by twenty. -/
theorem jetProduct_supported_first_le [DecidableEq ι] (factors : List (UnitaryFactor ι n))
    (hpairwise : factors.Pairwise (fun a b => Disjoint a.support b.support)) (i : ι) :
    ‖(jetProduct (factors.map UnitaryFactor.jet)).first i‖ ≤ 20 :=
  (jetProduct_first_norm_le _ i (factor_values_unitary factors)).trans
    (jetFirstMass_supported_le factors i hpairwise)

/-- A unitary product with disjoint coordinate supports has second derivatives bounded by 400. -/
theorem jetProduct_supported_second_le [DecidableEq ι] (factors : List (UnitaryFactor ι n))
    (hpairwise : factors.Pairwise (fun a b => Disjoint a.support b.support)) (i j : ι) :
    ‖(jetProduct (factors.map UnitaryFactor.jet)).second i j‖ ≤ 400 :=
  (jetProduct_second_norm_le _ i j (factor_values_unitary factors)).trans
    (jetSecondMass_supported_le factors i j hpairwise)

/-- The coordinate support of a finite product is the union of the factor supports. -/
def factorSupportUnion [DecidableEq ι] (factors : List (UnitaryFactor ι n)) : Finset ι :=
  factors.foldr (fun a s => a.support ∪ s) ∅

/-- Membership in the support union means membership in one factor support. -/
theorem mem_factorSupportUnion [DecidableEq ι] (factors : List (UnitaryFactor ι n)) (i : ι) :
    i ∈ factorSupportUnion factors ↔ ∃ a ∈ factors, i ∈ a.support := by
  induction factors with
  | nil => simp [factorSupportUnion]
  | cons a tail ih => simp [factorSupportUnion, ← ih]

/-- Disjoint supported unitary factors are closed under ordered products. -/
def UnitaryFactor.product [DecidableEq ι] (factors : List (UnitaryFactor ι n))
    (hpairwise : factors.Pairwise (fun a b => Disjoint a.support b.support)) :
    UnitaryFactor ι n where
  jet := jetProduct (factors.map UnitaryFactor.jet)
  support := factorSupportUnion factors
  value_unitary := jetProduct_value_unitary _ (factor_values_unitary factors)
  first_zero i hi := by
    have havoid : ∀ a ∈ factors, i ∉ a.support := by
      intro a ha hia
      exact hi ((mem_factorSupportUnion factors i).mpr ⟨a, ha, hia⟩)
    apply norm_eq_zero.mp
    exact le_antisymm ((jetProduct_first_norm_le _ i (factor_values_unitary factors)).trans_eq
      (first_mass_zero_of_avoid factors i havoid)) (norm_nonneg _)
  second_zero i j hij := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    apply (jetProduct_second_norm_le _ i j (factor_values_unitary factors)).trans_eq
    rcases hij with hi | hj
    · apply second_mass_zero_of_avoid_left
      intro a ha hia
      exact hi ((mem_factorSupportUnion factors i).mpr ⟨a, ha, hia⟩)
    · apply second_mass_zero_of_avoid_right
      intro a ha hja
      exact hj ((mem_factorSupportUnion factors j).mpr ⟨a, ha, hja⟩)
  first_norm_le := jetProduct_supported_first_le factors hpairwise
  second_norm_le := jetProduct_supported_second_le factors hpairwise

end CompactIncidence
