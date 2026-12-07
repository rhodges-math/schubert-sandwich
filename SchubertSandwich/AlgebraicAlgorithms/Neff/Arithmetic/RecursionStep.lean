import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.NodeSelection
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.ChildValidity
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.RealFactorMatching

/-! # One valid contour split preserves the recursion and matches real roots -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial Classical

/-- The deterministic rational split preserves validity, shrinks both degrees
and matches the real roots within one node's perturbation budget. -/
theorem NeffRecursionBudget.split_step {b : NeffRecursionBudget} {radius separation : ℝ}
    (hguard : b.Guard radius separation) {p : ℚ[X]} (hp : b.Valid radius separation p)
    (hdeg : 2 ≤ p.natDegree) :
    let children := b.split p
    b.Valid radius separation children.1 ∧ b.Valid radius separation children.2 ∧
    24 * children.1.natDegree ≤ 23 * p.natDegree ∧ 24 * children.2.natDegree ≤ 23 * p.natDegree ∧
    Multiset.Rel (fun x y : ℝ => |x - y| ≤ b.error) (p.map (Rat.castHom ℝ)).roots
      ((children.1.map (Rat.castHom ℝ)).roots + (children.2.map (Rat.castHom ℝ)).roots) := by
  let B := b.atDegree p.natDegree
  let pR := p.map (Rat.castHom ℝ)
  let P := pR.map Complex.ofRealHom
  let roots := complexRootEnumeration P
  have hpC : P.Monic := (hp.monic.map (Rat.castHom ℝ)).map Complex.ofRealHom
  have hPdegree : P.natDegree = p.natDegree :=
    (natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective pR).trans
      (natDegree_map_eq_of_injective (Rat.castHom ℝ).injective p)
  have hc : B.degree = Fintype.card (Fin P.natDegree) := by rw [Fintype.card_fin, hPdegree]; rfl
  have hn : 0 < B.degree := by change 0 < p.natDegree; omega
  have hfac := complexRootEnumeration_factor hpC
  have hroot (i : Fin P.natDegree) : P.IsRoot (roots i) :=
    complexRootEnumeration_isRoot hpC.ne_zero i
  have hinj : Function.Injective roots := complexRootEnumeration_injective hp.separable
  have hb (i : Fin P.natDegree) : ‖roots i‖ ≤ b.nodeRadius radius p.natDegree := hp.bounded _
    (hroot i)
  have hsep (i j : Fin P.natDegree) (hne : i ≠ j) :
      b.nodeSeparation separation p.natDegree ≤ ‖roots i - roots j‖ :=
    hp.separated _ _ (hroot i) (hroot j) (fun h => hne (hinj h))
  obtain ⟨reflect, s, hconj, hselect, hband, hgeom⟩ := b.valid_select hguard hp hdeg
  obtain ⟨_, hroom, _, hsep₂⟩ := hguard.atDegree p.natDegree
  have hclear : 0 < (B.clearance : ℝ) := by rw [NeffPanelBudget.clearance_cast]; positivity
  have hcap (i : Fin P.natDegree) : ‖roots i‖ ≤ (B.cap : ℝ) :=
    (hb i).trans (by linarith [hroom, hclear])
  let child := fun side => B.evaluateFactor p s side
  let region := fun side (i : Fin P.natDegree) =>
    splittingCone side (s.center : ℝ) (s.slope B.degree : ℝ) (roots i)
  have hmatches (side : Bool) :
      let Q := ((child side).map (Rat.castHom ℝ)).map Complex.ofRealHom
      (child side).Monic ∧ 24 * (child side).natDegree ≤ 23 * p.natDegree ∧
      ∃ f : {i // region side i} ≃ Fin Q.natDegree,
        ∀ i, ‖roots i.val - complexRootEnumeration Q (f i)‖ < b.error :=
    B.childRootMatching roots reflect hconj hn hc hfac s hband hgeom B.cap_cast.le hcap
      (fun i j hij => hsep₂.trans (hsep i j hij)) side
  have hvalid (side : Bool) : b.Valid radius separation (child side) := by
    obtain ⟨hm, hbal, f, hf⟩ := hmatches side
    have hnew : (child side).natDegree < p.natDegree := by omega
    exact b.child_valid (fun i : {i // region side i} => roots i.val) hp hm hnew
      (fun i => hb i.val) (fun i j hij => hsep i.val j.val (fun h => hij (Subtype.ext h)))
      hsep₂ f hf
  have hden : 0 < B.denominator := by unfold NeffPanelBudget.denominator; positivity
  have hγ : 0 < (s.slope B.degree : ℝ) := by
    have h := (B.slope_spec hn s hband).2.2.2.2.2
    have hd : (0 : ℝ) < B.denominator := by exact_mod_cast hden
    exact (show 0 < 8 / (B.denominator : ℝ) by positivity).trans_le h
  have hx (i : Fin P.natDegree) (hi : (roots i).im = 0) : (roots i).re ≠ (s.center : ℝ) := by
    intro he
    have heq : (↑(s.center : ℝ) : ℂ) = roots i := Complex.ext (by simpa using he.symm)
      (by simp [hi])
    have ht := hgeom.center_clear (roots i) (hroot i)
    rw [heq, sub_self, norm_zero] at ht
    exact (not_lt_of_ge (by positivity)) ht
  have hr := realSplitChildren_match roots reflect hconj hinj hfac hγ hx
    (fun i j hij => hsep₂.trans (hsep i j hij)) (fun side => (child side).map (Rat.castHom ℝ))
    (fun side => (hmatches side).1.map _) (fun side => (hmatches side).2.2)
  have hpairs : b.split p = (child false, child true) := by
    unfold NeffRecursionBudget.split NeffPanelBudget.split
    rw [hselect]
  dsimp only
  rw [hpairs]
  exact ⟨hvalid false, hvalid true, (hmatches false).2.1, (hmatches true).2.1, hr⟩

end PolynomialSystems
