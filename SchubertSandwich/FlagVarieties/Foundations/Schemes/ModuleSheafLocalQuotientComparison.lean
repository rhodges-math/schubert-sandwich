import SchubertSandwich.FlagVarieties.Foundations.Schemes.ModuleSheafGluingRestriction

/-!
# Descent of source-preserving comparisons of quotient sheaves

Two epimorphic quotients of one module sheaf are isomorphic if their
restrictions to an open cover are isomorphic compatibly with the source.
The epimorphisms force compatibility on overlaps.
-/

noncomputable section

namespace FlagVarieties.Foundations.ModuleSheafGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
variable {X : Scheme.{u}} {I : Type u} {E M N : X.Modules}

/-- Morphisms of module sheaves agree if they agree over an open cover. -/
theorem hom_ext_of_over (U : I → X.Opens) (hcover : ∀ x : X, ∃ i, x ∈ U i)
    (f g : M ⟶ N) (h : ∀ i, f.over (U i) = g.over (U i)) : f = g := by
  apply Scheme.Modules.hom_ext
  intro W
  ext s
  apply N.isSheaf.section_ext
  intro x hx
  obtain ⟨i, hi⟩ := hcover x
  refine ⟨W ⊓ U i, inf_le_left, ⟨hx, hi⟩, ?_⟩
  let a : W ⊓ U i ⟶ W := homOfLE inf_le_left
  let B : Over (U i) := Over.mk (homOfLE (inf_le_right : W ⊓ U i ≤ U i))
  have he : f.app (W ⊓ U i) (M.presheaf.map a.op s) =
      g.app (W ⊓ U i) (M.presheaf.map a.op s) :=
    congrArg (fun v => v.val.app (.op B) (M.presheaf.map a.op s)) (h i)
  have hf := congrArg (fun v => v s) (f.mapPresheaf.naturality a.op)
  have hg := congrArg (fun v => v s) (g.mapPresheaf.naturality a.op)
  exact hf.symm.trans (he.trans hg)

/-- Local quotient comparisons force the second quotient to annihilate the kernel of the first. -/
theorem kernel_comp_eq_zero_of_over (U : I → X.Opens)
    (hcover : ∀ x : X, ∃ i, x ∈ U i) (q : E ⟶ M) (r : E ⟶ N)
    (e : ∀ i, M.over (U i) ≅ N.over (U i))
    (he : ∀ i, q.over (U i) ≫ (e i).hom = r.over (U i)) :
    kernel.ι q ≫ r = 0 := by
  apply hom_ext_of_over U hcover
  intro i
  let F := SheafOfModules.overFunctor X.ringCatSheaf (U i)
  have hi : F.map q ≫ (e i).hom = F.map r := he i
  have hk : F.map (kernel.ι q) ≫ F.map q = F.map (0 : kernel q ⟶ M) :=
    (F.map_comp _ _).symm.trans
      (congrArg (fun k : kernel q ⟶ M => F.map k) (kernel.condition q))
  change F.map (kernel.ι q ≫ r) = F.map (0 : kernel q ⟶ N)
  calc
    F.map (kernel.ι q ≫ r) = F.map (kernel.ι q) ≫ F.map r := F.map_comp _ _
    _ = F.map (kernel.ι q) ≫ (F.map q ≫ (e i).hom) :=
      congrArg (fun k => F.map (kernel.ι q) ≫ k) hi.symm
    _ = (F.map (kernel.ι q) ≫ F.map q) ≫ (e i).hom := (Category.assoc _ _ _).symm
    _ = F.map (0 : kernel q ⟶ M) ≫ (e i).hom := congrArg (fun k => k ≫ (e i).hom) hk
    _ = 0 := by
      change (0 : (kernel q).over (U i) ⟶ M.over (U i)) ≫ (e i).hom = 0
      exact zero_comp
    _ = F.map (0 : kernel q ⟶ N) := rfl

/-- A comparison of quotient sheaves, descended through the first epi. -/
def quotientComparisonOfOver (U : I → X.Opens)
    (hcover : ∀ x : X, ∃ i, x ∈ U i) (q : E ⟶ M) [Epi q] (r : E ⟶ N)
    (e : ∀ i, M.over (U i) ≅ N.over (U i))
    (he : ∀ i, q.over (U i) ≫ (e i).hom = r.over (U i)) : M ⟶ N :=
  Abelian.epiDesc q r (kernel_comp_eq_zero_of_over U hcover q r e he)

/-- The descended comparison of local quotient targets preserves the quotient map. -/
@[reassoc (attr := simp)]
theorem quotientComparisonOfOver_source (U : I → X.Opens)
    (hcover : ∀ x : X, ∃ i, x ∈ U i) (q : E ⟶ M) [Epi q] (r : E ⟶ N)
    (e : ∀ i, M.over (U i) ≅ N.over (U i))
    (he : ∀ i, q.over (U i) ≫ (e i).hom = r.over (U i)) :
    q ≫ quotientComparisonOfOver U hcover q r e he = r :=
  Abelian.comp_epiDesc _ _ _

end FlagVarieties.Foundations.ModuleSheafGluing
