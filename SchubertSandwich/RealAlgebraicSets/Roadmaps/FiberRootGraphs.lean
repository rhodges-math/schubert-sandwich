import SchubertSandwich.RealAlgebraicSets.Roadmaps.CoefficientContinuousBranches
import SchubertSandwich.RealAlgebraicSets.Roadmaps.FiberProgramFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RootOrdinalContinuity
import Mathlib.Data.Finset.Sort

/-! # Continuous definable graphs of sorted fiber roots -/

namespace RealAlgebraicSets

open Set Polynomial PolynomialSystems CoefficientProgram

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {m D r : ℕ}

omit [IsRealClosed K] in
private theorem sorted_enum_of_rootCount (P : CoefficientProgram m D) (x : Fin m → K)
    (hcount : (P.rootFormula.rootCount r).holds x) :
    ∃ a : Fin r → K, StrictMono a ∧ (∀ i, (P.polynomial x).IsRoot (a i)) ∧
      ∀ y, (P.polynomial x).IsRoot y → ∃ i, a i = y := by
  classical
  obtain ⟨b, hb, hroot, hfull⟩ := (OrderedPolynomialFormula.holds_rootCount P.rootFormula r
    x).mp hcount
  let s := Finset.univ.image b
  have hs : s.card = r := by simp [s, Finset.card_image_of_injective _ hb]
  let e : Fin r ≃o s := s.orderIsoOfFin hs
  refine ⟨fun i => (e i).val, e.strictMono, fun i => ?_, fun y hy => ?_⟩
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (e i).property
    change (P.polynomial x).IsRoot (e i).val
    rw [← hj]
    exact (P.holds_rootFormula x _).mp (hroot j)
  · obtain ⟨i, hi⟩ := hfull y ((P.holds_rootFormula x y).mpr hy)
    have hys : y ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    exact ⟨e.symm ⟨y, hys⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hys⟩)⟩

variable [TopologicalSpace K] [OrderTopology K]

/-- A coefficient branch with fixed root count and simple roots has
continuous ordered root graphs, each given by its ordinal formula. -/
theorem exists_sorted_fiber_root_graphs (hK : HasQuadraticFactors K)
    (P : CoefficientProgram m D) (j : BranchIndex P) (S : Set (Fin m → K))
    (hbranch : ∀ x ∈ S, (P.branchGuard j).holds x)
    (hcount : ∀ x ∈ S, (P.rootFormula.rootCount r).holds x)
    (hsep : ∀ x ∈ S, (P.polynomial x).Separable) :
    ∃ a : (Fin m → K) → Fin r → K,
      (∀ i, ContinuousOn (fun x => a x i) S) ∧
      (∀ x ∈ S, StrictMono (a x) ∧ (∀ i, (P.polynomial x).IsRoot (a x i)) ∧
        ∀ y, (P.polynomial x).IsRoot y → ∃ i, a x i = y) ∧
      ∀ x ∈ S, ∀ i y, (P.rootFormula.selectRootOrdinal i.val).holds (Fin.cons y x) ↔ a x i = y := by
  classical
  let a (x : Fin m → K) : Fin r → K := if h : x ∈ S then
    (sorted_enum_of_rootCount P x (hcount x h)).choose else fun _ => 0
  have ha (x : Fin m → K) (hx : x ∈ S) :
      StrictMono (a x) ∧ (∀ i, (P.polynomial x).IsRoot (a x i)) ∧
        ∀ y, (P.polynomial x).IsRoot y → ∃ i, a x i = y := by
    rw [show a x = (sorted_enum_of_rootCount P x (hcount x hx)).choose from dite_eq_left hx]
    exact (sorted_enum_of_rootCount P x (hcount x hx)).choose_spec
  have hcont (y : K) : ContinuousOn (fun x => (P.polynomial x).eval y) S :=
    P.continuousOn_polynomial_branch j id continuous_id.continuousOn hbranch y
  refine ⟨a, fun i => ?_, ha, fun x hx i y => ?_⟩
  · apply continuousOn_sorted_roots hK P.polynomial a hcont (fun x hx => (ha x hx).1)
      (fun x hx => (ha x hx).2.1) (fun x hx => (ha x hx).2.2) _ i
    intro x hx l
    simpa only [Polynomial.eval₂_id] using (hsep x hx).eval₂_derivative_ne_zero (RingHom.id K)
      ((ha x hx).2.1 l)
  · rw [OrderedPolynomialFormula.holds_selectRootOrdinal]
    simp only [P.holds_rootFormula]
    rw [← rootsBelow_eq_iff_exists_enumeration (hsep x hx).ne_zero]
    have h := rootsBelow_sorted (hsep x hx).ne_zero (a x) (ha x hx).1 (ha x hx).2.1 (ha x hx).2.2 i
    exact ⟨fun hz => (rootsBelow_strictMonoOn (hsep x hx).ne_zero).injOn ((ha x hx).2.1 i) hz.1
      (h.trans hz.2.symm), fun h' => h' ▸ ⟨(ha x hx).2.1 i, h⟩⟩

end RealAlgebraicSets
