import SchubertSandwich.SchubertIntersections.PencilLevelSet
import SchubertSandwich.SchubertIntersections.PolynomialLocalInverse

/-! # Scalar sections of polynomial local coordinate charts

Fixing the matrix parameters and the pencil equation in a local coordinate
map leaves a local homeomorphism to its scalar parameter.
-/

noncomputable section

namespace SchubertIntersections

open scoped Classical

/-- A local product chart restricts to a local scalar chart on every fixed first-coordinate
slice. -/
theorem pencilSection_isLocalHomeomorphOn {X F : Type*}
    [TopologicalSpace X] [TopologicalSpace F] (f : X → F × ℂ) (a : F)
    (S : Set X) (hlocal : IsLocalHomeomorphOn f S) :
    IsLocalHomeomorphOn (fun x : {x : X // (f x).1 = a} => (f x.val).2)
      {x | x.val ∈ S} := by
  intro x hx
  obtain ⟨e, he, hfe⟩ := hlocal x.val hx
  subst f
  exact ⟨pencilFixedCoordinate e a x, he, rfl⟩

/-- A regular square polynomial system gives local scalar coordinates after fixing its other
outputs. -/
theorem polynomialPencilSection_regular {σ F : Type*} [Fintype σ]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (p : σ → MvPolynomial σ ℂ) (e : (σ → ℂ) ≃L[ℂ] F × ℂ) (a : F) :
    IsLocalHomeomorphOn
      (fun x : {x : σ → ℂ // (e (PolynomialSystems.systemEval p x)).1 = a} =>
        (e (PolynomialSystems.systemEval p x.val)).2)
      {x | (PolynomialSystems.systemJacobian p x.val).det ≠ 0} := by
  have hsys := isLocalHomeomorphOn_systemEval_regular p
  have he : IsLocalHomeomorphOn e Set.univ :=
    e.toHomeomorph.isOpenEmbedding.isLocalHomeomorph.isLocalHomeomorphOn
  have h := he.comp hsys (Set.mapsTo_univ _ _)
  exact pencilSection_isLocalHomeomorphOn
    (fun x => e (PolynomialSystems.systemEval p x)) a _ h

/-- Two open coordinate embeddings transfer the same scalar projection between their images. -/
theorem pencilLocalChart_transfer {C X Y : Type*}
    [TopologicalSpace C] [TopologicalSpace X] [TopologicalSpace Y]
    (j : C → X) (i : C → Y) (hj : Topology.IsOpenEmbedding j)
    (hi : Topology.IsOpenEmbedding i) (p : X → ℂ) (q : Y → ℂ)
    (hcomm : ∀ c, p (j c) = q (i c)) (S : Set X)
    (hlocal : IsLocalHomeomorphOn p S) :
    IsLocalHomeomorphOn q (i '' (j ⁻¹' S)) := by
  have hjlocal : IsLocalHomeomorphOn j (j ⁻¹' S) :=
    hj.isLocalHomeomorph.isLocalHomeomorphOn
  have h := hlocal.comp hjlocal (fun _ hx => hx)
  have heq : p ∘ j = q ∘ i := funext hcomm
  rw [heq] at h
  exact h.of_comp_right hi.isLocalHomeomorph.isLocalHomeomorphOn

end SchubertIntersections
