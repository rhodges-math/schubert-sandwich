import SchubertSandwich.PolynomialSystems.Elimination.ComponentSampleFamily
import SchubertSandwich.PolynomialSystems.Elimination.AvoidExceptionalParameters
import SchubertSandwich.RealAlgebraicSets.Elimination.ActiveSetLimits

/-! # Finite resultant samples for a basic closed real feasible set -/

namespace PolynomialSystems

open MvPolynomial Set Filter Topology
open scoped Classical

variable {ι : Type*} {n : ℕ}

private theorem isCompact_momentConstraint_sublevel {d : ℕ} (hd : 0 < d) (he : Even d)
    {a : ℝ} (ha : 1 ≤ a) (b : ℝ) :
    IsCompact {x : Fin n → ℝ | aeval x (diagonalMomentConstraint d a) ≤ b} := by
  convert isCompact_momentObjective_sublevel (n := n) hd he ha (b - 1) using 1
  ext x
  simpa only [mem_ofPred_eq, diagonalMomentObjective, map_sub, map_one] using
    (sub_le_sub_iff_right (c := (1 : ℝ))).symm

/-- Every connected component of a basic closed semialgebraic set contains a
sample from the nested gradient resultants over subsets of its constraints. -/
theorem exists_feasible_resultant_samples (hn : 0 < n) {d : ℕ} (hd : 1 < d) (he : Even d)
    (g : ι → MvPolynomial (Fin n) ℝ) (S : Finset ι) (hg : ∀ i ∈ S, (g i).totalDegree ≤ d)
    (a : Option ι → ℝ) (ha : ∀ i, 0 < a i) (ha₀ : 1 ≤ a none) (haInj : Function.Injective a) :
    let f := diagonalMomentConstraint d (a none)
    let D₀ := 2 * d * (1 + n)
    let F := fun D : ActiveConstraintSet S n =>
      nestedGradientLine (deformedStationarityLine f g (a ∘ some) d D.val) (negativePurePowers D₀)
    ∃ samples : ∀ D, NestedResultantSamples (F D) (D₀ - 1),
      ∀ x ∈ polynomialFeasibleSet g S,
        ∃ (y : Fin n → ℝ) (D : ActiveConstraintSet S n) (i : Fin ((D₀ - 1) ^ n)),
          y ∈ connectedComponentIn (polynomialFeasibleSet g S) x ∧ (samples D).rows i none ≠ 0 ∧
            ∀ j, (y j : ℂ) = (samples D).rows i (some j) / (samples D).rows i none := by
  let f : MvPolynomial (Fin n) ℝ := diagonalMomentConstraint d (a none)
  let D₀ := 2 * d * (1 + n)
  have hD₀ : 1 < D₀ := by
    have h := Nat.le_mul_of_pos_right (2 * d) (by omega : 0 < 1 + n)
    change 1 < 2 * d * (1 + n)
    omega
  have hEven : Even D₀ := by
    change Even (2 * d * (1 + n))
    rw [mul_assoc]
    exact even_two_mul _
  have hSubset (D : ActiveConstraintSet S n) : D.val ⊆ S := Finset.mem_powerset.mp D.property.1
  have hBound (D : ActiveConstraintSet S n) : 2 * d * (1 + D.val.card) ≤ D₀ :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left D.property.2 _)
  choose samples bad hbad hSamples using fun D : ActiveConstraintSet S n =>
    exists_stationarity_sample_family hn hd hD₀ hEven g D.val
      (fun i hi => hg i (hSubset D hi)) a ha haInj (hBound D)
  let large := {D // D ∈ S.powerset ∧ n < D.card}
  let : Finite large :=
    Finite.of_injective (fun D : large => (⟨D.val, D.property.1⟩ : S.powerset))
      (fun _ _ h => Subtype.ext (congrArg (fun z : S.powerset => z.val) h))
  choose badLarge hBadLarge hNo using fun D : large =>
    exists_no_overdetermined_deformed_zeros (Nat.zero_lt_of_lt hd) g D.val
      (fun i hi => hg i (Finset.mem_powerset.mp D.property.1 hi)) (a ∘ some) (fun i => ha _)
      (haInj.comp (Option.some_injective ι)) D.property.2
  let badUnion := (⋃ D, bad D) ∪ (⋃ D, badLarge D)
  have hFinite : badUnion.Finite := (finite_iUnion hbad).union (finite_iUnion hBadLarge)
  obtain ⟨t, htAnti, htl, htGood⟩ := exists_decreasing_avoid_parameters badUnion hFinite
  have hActive (k : ℕ) (x : Fin n → ℝ) :
      (S.filter fun i => aeval x (deformedConstraint g (a ∘ some) d (t k) i) = 0).card ≤ n := by
    by_contra! h
    let D : large := ⟨S.filter (fun i => aeval x (deformedConstraint g (a ∘ some) d (t k) i) = 0),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), h⟩
    have htD : (t k : ℂ) ∉ badLarge D :=
      fun he => (htGood k).2.2 (Or.inr (mem_iUnion.mpr ⟨D, he⟩))
    apply hNo D (t k) htD
    exact ⟨x, fun i hi => (Finset.mem_filter.mp hi).2⟩
  refine ⟨samples, fun x hx => ?_⟩
  obtain ⟨y, hy, D, u, φ, hφ, hyl, hu⟩ :=
    exists_activeSet_limit_of_component g (a ∘ some) d he (fun i => (ha (some i)).le) S
      t (fun j => (htGood j).1.le) (fun j => (htGood j).2.1) htAnti.antitone htl hActive f
      (isCompact_momentConstraint_sublevel (Nat.zero_lt_of_lt hd) he ha₀) hx
  have hφGood (j : ℕ) : 0 < t (φ j) ∧ (t (φ j) : ℂ) ∉ bad D :=
    ⟨(htGood (φ j)).1, fun h => (htGood (φ j)).2.2 (Or.inl (mem_iUnion.mpr ⟨D, h⟩))⟩
  obtain ⟨i, hi₀, hi⟩ := hSamples D (t ∘ φ) y u hφGood (htl.comp hφ.tendsto_atTop) hyl hu
  exact ⟨y, D, i, hy, hi₀, hi⟩

end PolynomialSystems
