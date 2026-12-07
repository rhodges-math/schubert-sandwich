import SchubertSandwich.CompactIncidence.WordFactors
import SchubertSandwich.CompactIncidence.PhaseFactors

/-! # Supported jets of framed incidence products

The product of a fixed unitary frame, a word, a phase diagonal and an adjoint word has
uniform coordinate derivative bounds whenever the three variable blocks are disjoint.
-/

noncomputable section

namespace CompactIncidence

open RationalRotations
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- Disjoint word and phase source blocks give pairwise disjoint framed-product factors. -/
theorem framedWordFactors_pairwise (ρ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (w₁ w₂ : List (Fin (n - 1)))
    (e₁ : (Fin w₁.length ⊕ Fin w₁.length) ↪ ι)
    (e₂ : (Fin w₂.length ⊕ Fin w₂.length) ↪ ι) (φ : Fin n ↪ ι)
    (h₁₂ : Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂))
    (h₁φ : Disjoint (Finset.univ.map e₁) (Finset.univ.map φ))
    (h₂φ : Disjoint (Finset.univ.map e₂) (Finset.univ.map φ)) (x : ι → ℝ) :
    [UnitaryFactor.constant ρ hρ, wordFactor w₁ e₁ x,
      phaseFactor φ x, (wordFactor w₂ e₂ x).adjoint].Pairwise
        (fun a b => Disjoint a.support b.support) := by
  simp [List.pairwise_cons, UnitaryFactor.constant_support, wordFactor_support,
    phaseFactor_support, UnitaryFactor.adjoint_support, h₁₂, h₁φ, h₂φ.symm]

/-- The supported jet of a framed word/phase/adjoint-word product. -/
def framedWordFactor (ρ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (w₁ w₂ : List (Fin (n - 1)))
    (e₁ : (Fin w₁.length ⊕ Fin w₁.length) ↪ ι)
    (e₂ : (Fin w₂.length ⊕ Fin w₂.length) ↪ ι) (φ : Fin n ↪ ι)
    (h₁₂ : Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂))
    (h₁φ : Disjoint (Finset.univ.map e₁) (Finset.univ.map φ))
    (h₂φ : Disjoint (Finset.univ.map e₂) (Finset.univ.map φ)) (x : ι → ℝ) :
    UnitaryFactor ι n :=
  UnitaryFactor.product
    [UnitaryFactor.constant ρ hρ, wordFactor w₁ e₁ x,
      phaseFactor φ x, (wordFactor w₂ e₂ x).adjoint]
    (framedWordFactors_pairwise ρ hρ w₁ w₂ e₁ e₂ φ h₁₂ h₁φ h₂φ x)

variable [Fintype ι]

/-- The framed factor records precisely the jet of the original ordered matrix product. -/
theorem framedWordFactor_jet_eq_secondJet (ρ : Matrix (Fin n) (Fin n) ℂ)
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (w₁ w₂ : List (Fin (n - 1)))
    (e₁ : (Fin w₁.length ⊕ Fin w₁.length) ↪ ι)
    (e₂ : (Fin w₂.length ⊕ Fin w₂.length) ↪ ι) (φ : Fin n ↪ ι)
    (h₁₂ : Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂))
    (h₁φ : Disjoint (Finset.univ.map e₁) (Finset.univ.map φ))
    (h₂φ : Disjoint (Finset.univ.map e₂) (Finset.univ.map φ)) (x : ι → ℝ) :
    (framedWordFactor ρ hρ w₁ w₂ e₁ e₂ φ h₁₂ h₁φ h₂φ x).jet =
      secondJet (fun i => Pi.single i 1) (fun y => ρ *
        polarDiskWord w₁ (fun k => y (e₁ (Sum.inl k)))
          (fun k => y (e₁ (Sum.inr k))) *
        phaseDiagonal (fun k => y (φ k)) *
        star (polarDiskWord w₂ (fun k => y (e₂ (Sum.inl k)))
          (fun k => y (e₂ (Sum.inr k))))) x := by
  let f₁ := fun y : ι → ℝ => polarDiskWord w₁
    (fun k => y (e₁ (Sum.inl k))) (fun k => y (e₁ (Sum.inr k)))
  let f₂ := fun y : ι → ℝ => polarDiskWord w₂
    (fun k => y (e₂ (Sum.inl k))) (fun k => y (e₂ (Sum.inr k)))
  let p := fun y : ι → ℝ => phaseDiagonal (fun k => y (φ k))
  have hf₁ : ContDiff ℝ 2 f₁ :=
    contDiff_polarDiskWord 2 w₁
      (contDiff_pi.mpr fun k => contDiff_apply ℝ ℝ (e₁ (Sum.inl k)))
      (contDiff_pi.mpr fun k => contDiff_apply ℝ ℝ (e₁ (Sum.inr k)))
  have hf₂ : ContDiff ℝ 2 f₂ :=
    contDiff_polarDiskWord 2 w₂
      (contDiff_pi.mpr fun k => contDiff_apply ℝ ℝ (e₂ (Sum.inl k)))
      (contDiff_pi.mpr fun k => contDiff_apply ℝ ℝ (e₂ (Sum.inr k)))
  have hp : ContDiff ℝ 2 p := contDiff_phaseDiagonal_coordinates (fun k => φ k) 2
  let functions : List ((ι → ℝ) → Matrix (Fin n) (Fin n) ℂ) :=
    [fun _ => ρ, f₁, p, fun y => star (f₂ y)]
  have hfunctions : ∀ f ∈ functions, ContDiff ℝ 2 f := by
    intro f hf
    simp only [functions, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact contDiff_const
    · exact hf₁
    · exact hp
    · exact contDiff_matrix_star hf₂
  have hjets :
      ([UnitaryFactor.constant ρ hρ, wordFactor w₁ e₁ x,
        phaseFactor φ x, (wordFactor w₂ e₂ x).adjoint].map UnitaryFactor.jet) =
      functions.map (fun f => secondJet (fun i => Pi.single i 1) f x) := by
    simp only [List.map_cons, List.map_nil, UnitaryFactor.constant_jet,
      UnitaryFactor.adjoint_jet, wordFactor_jet_eq_secondJet, phaseFactor_jet_eq_secondJet]
    have hstar := secondJet_adjoint (fun i => Pi.single i 1)
      (hf₂.differentiable (by norm_num))
      ((hf₂.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
    simpa only [functions, f₁, f₂, p, List.map_cons, List.map_nil,
      secondJet_const] using congrArg
        (fun J => [⟨ρ, fun _ => 0, fun _ _ => 0⟩,
          secondJet (fun i => Pi.single i 1) f₁ x,
          secondJet (fun i => Pi.single i 1) p x, J]) hstar.symm
  have hfun : (fun y => ρ * f₁ y * p y * star (f₂ y)) =
      fun y => (functions.map (fun f => f y)).prod := by
    funext y
    simp [functions, mul_assoc]
  change jetProduct _ = secondJet (fun i => Pi.single i 1)
    (fun y => ρ * f₁ y * p y * star (f₂ y)) x
  rw [hfun, hjets]
  exact (secondJet_prod _ functions hfunctions x).symm

end CompactIncidence
