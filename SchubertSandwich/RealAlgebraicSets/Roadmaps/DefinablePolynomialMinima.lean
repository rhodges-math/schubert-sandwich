import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableExtrema
import SchubertSandwich.RealAlgebraicSets.Roadmaps.SymbolicCoefficientBlocks
import SchubertSandwich.RealAlgebraicSets.Roadmaps.BoxTopology
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Polynomial minima over real closed extensions -/

namespace PolynomialSystems.OrderedPolynomialFormula

open Set RealAlgebraicSets MvPolynomial

variable {m n : ℕ}

private noncomputable def hasPolynomialMinimum (F : OrderedPolynomialFormula (m + n))
    (g : MvPolynomial (Fin (m + n)) ℤ) : OrderedPolynomialFormula m :=
  let x := originalIndex (m + n) n
  let y := prependVector (x ∘ originalIndex m n) n (prependedIndex (m + n) n)
  let least : OrderedPolynomialFormula (m + n + n) :=
    .quantifierFree (.test .ge (MvPolynomial.rename y g - MvPolynomial.rename x g))
  .existsBlock n (.conj F (.forallBlock n (.disj (.neg (F.rename y)) least)))

private theorem holds_hasPolynomialMinimum {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F : OrderedPolynomialFormula (m + n)) (g : MvPolynomial (Fin (m + n)) ℤ) (c : Fin m → K) :
    (hasPolynomialMinimum F g).holds c ↔
      ∃ x : Fin n → K, F.holds (prependVector c n x) ∧ ∀ y : Fin n → K,
        F.holds (prependVector c n y) →
        eval₂Hom (Int.castRingHom K) (prependVector c n x) g ≤
          eval₂Hom (Int.castRingHom K) (prependVector c n y) g := by
  let left := originalIndex (m + n) n
  let right := prependVector (left ∘ originalIndex m n) n (prependedIndex (m + n) n)
  let env (x y : Fin n → K) := prependVector (prependVector c n x) n y
  have hleft (x y : Fin n → K) : env x y ∘ left = prependVector c n x :=
    funext fun _ => prependVector_originalIndex _ _ _ _
  have hright (x y : Fin n → K) : env x y ∘ right = prependVector c n y := by
    rw [show right = prependVector (left ∘ originalIndex m n) n (prependedIndex (m + n) n)
      from rfl, ← prependVector_comp, ← Function.comp_assoc, hleft]
    congr 1
    · exact funext fun _ => prependVector_originalIndex _ _ _ _
    · exact funext fun _ => prependVector_prependedIndex _ _ _ _
  unfold hasPolynomialMinimum
  simp only [holds_existsBlock, holds, holds_forallBlock, rename_holds]
  apply exists_congr
  intro x
  apply and_congr Iff.rfl
  apply forall_congr'
  intro y
  change (¬F.holds (env x y ∘ right) ∨
    0 ≤ eval₂Hom (Int.castRingHom K) (env x y) (MvPolynomial.rename right g - MvPolynomial.rename
      left g)) ↔ _
  rw [map_sub, eval₂Hom_rename, eval₂Hom_rename, hright, hleft, sub_nonneg]
  tauto

private noncomputable def closedBoundedSetHasPolynomialMinimum
    (F : OrderedPolynomialFormula (m + n)) (g : MvPolynomial (Fin (m + n)) ℤ) :
    OrderedPolynomialFormula m :=
  ((existsBlock n F).conj (F.boxBounded.conj F.boxClosed)).neg.disj (hasPolynomialMinimum F g)

private theorem holds_closedBoundedPolynomialMinimum {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F : OrderedPolynomialFormula (m + n)) (g : MvPolynomial (Fin (m + n)) ℤ) (c : Fin m → K) :
    (closedBoundedSetHasPolynomialMinimum F g).holds c ↔
      let S := {x : Fin n → K | F.holds (prependVector c n x)}
      let G (x : Fin n → K) := eval₂Hom (Int.castRingHom K) (prependVector c n x) g
      S.Nonempty ∧ (∃ r > 0, ∀ x ∈ S, ∀ i, |x i| < r) ∧ boxClosure S ⊆ S →
        ∃ x ∈ S, ∀ y ∈ S, G x ≤ G y := by
  classical
  simp only [closedBoundedSetHasPolynomialMinimum, holds, holds_existsBlock, holds_boxBounded,
    holds_boxClosed, holds_hasPolynomialMinimum, Set.Nonempty, Set.mem_ofPred_eq]
  exact ⟨fun h hs => h.resolve_left (fun hn => hn hs),
    fun h => (Classical.em _).elim (fun hs => Or.inr (h hs)) Or.inl⟩

/-- A polynomial attains a minimum on every nonempty, bounded, closed
definable set over an ordered real closed extension of the reals. -/
theorem exists_min_polynomial_over_realClosed
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (hK : HasQuadraticFactors K) (f : ℝ →+* K) (hf : StrictMono f)
    (F : OrderedPolynomialFormula (m + n)) (g : MvPolynomial (Fin (m + n)) ℤ) (c : Fin m → K)
    (S : Set (Fin n → K)) (he : S = {x | F.holds (prependVector c n x)})
    (hne : S.Nonempty) (hb : ∃ r > 0, ∀ x ∈ S, ∀ i, |x i| < r) (hc : boxClosure S ⊆ S) :
    ∃ x ∈ S, ∀ y ∈ S, eval₂Hom (Int.castRingHom K) (prependVector c n x) g ≤
      eval₂Hom (Int.castRingHom K) (prependVector c n y) g := by
  let statement := closedBoundedSetHasPolynomialMinimum F g
  have hR (c' : Fin m → ℝ) : statement.holds c' := by
    apply (holds_closedBoundedPolynomialMinimum F g c').mpr
    let T := {x : Fin n → ℝ | F.holds (prependVector c' n x)}
    change T.Nonempty ∧ (∃ r > 0, ∀ x ∈ T, ∀ i, |x i| < r) ∧ boxClosure T ⊆ T → _
    rintro ⟨hne', ⟨r, _, hr⟩, hc'⟩
    have hclosed := closure_subset_iff_isClosed.mp ((boxClosure_eq_closure T) ▸ hc')
    have hbox : T ⊆ Icc (fun _ => -r) (fun _ => r) := by
      intro x hx
      exact ⟨fun j => (abs_lt.mp (hr x hx j)).1.le, fun j => (abs_lt.mp (hr x hx j)).2.le⟩
    have hT := isCompact_Icc.of_isClosed_subset hclosed hbox
    obtain ⟨x, hx, hxmin⟩ := hT.exists_isMinOn hne'
      (continuous_eval (specializeCoefficientBlock c' g)).continuousOn
    exact ⟨x, hx, fun y hy => by
      simpa only [eval_specializeCoefficientBlock] using (isMinOn_iff.mp hxmin y hy)⟩
  let : IsRealClosed ℝ := isRealClosed_real
  have h := statement.forall_holds_along_embedding hasQuadraticFactors_real hK f hf hR c
  rw [he] at hne hb hc ⊢
  exact (holds_closedBoundedPolynomialMinimum F g c).mp h ⟨hne, hb, hc⟩

end PolynomialSystems.OrderedPolynomialFormula
