import SchubertSandwich.RealAlgebraicSets.Milnor
import SchubertSandwich.RealAlgebraicSets.AlgebraicZeroSets
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Milnor's bound in Euclidean-coordinate notation -/

noncomputable section

namespace RealAlgebraicSets

open Set MvPolynomial

/-- Milnor’s component bound, in Euclidean coordinates, for one polynomial equation. -/
theorem algebraicZeroSet_components_le {k D : ℕ} (p : MvPolynomial (Fin k) ℝ)
    (hp : p.totalDegree ≤ D) :
    ENat.card (ConnectedComponents (algebraicZeroSet p)) ≤ ((2 * max D 1) ^ k : ℕ) := by
  let Z := algebraicZeroSet p
  let W := zeroSet (fun _ : Unit => p)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)
  have hZ (x : EuclideanSpace ℝ (Fin k)) : x ∈ Z ↔ e x ∈ W := by
    change eval x.ofLp p = 0 ↔ ∀ _ : Unit, aeval x.ofLp p = 0
    simp [aeval_eq_eval]
  let F (x : Z) : W := ⟨e x.val, (hZ x.val).mp x.property⟩
  let G (y : W) : Z := ⟨e.symm y.val, (hZ _).mpr (by
    rw [e.apply_symm_apply]
    exact y.property)⟩
  have hF : Continuous F := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hG : Continuous G := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  let f := hF.connectedComponentsMap
  have hinj : Function.Injective f := by
    apply Function.LeftInverse.injective (g := hG.connectedComponentsMap)
    intro x
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe x
    change ConnectedComponents.mk (G (F y)) = ConnectedComponents.mk y
    exact congrArg ConnectedComponents.mk (Subtype.ext (e.symm_apply_apply _))
  have hB := componentCount_le_of_degree (fun _ : Unit => p) (fun _ => hp)
  norm_num [Fintype.card_fin] at hB
  exact (ENat.card_le_card_of_injective hinj).trans hB

end RealAlgebraicSets
