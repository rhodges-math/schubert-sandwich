import SchubertSandwich.PolynomialSystems.Elimination.WeakSignLift
import SchubertSandwich.PolynomialSystems.Elimination.StationarityGram
import Mathlib.Topology.Connected.Basic

/-! # Real sign components as projections of closed polynomial feasible sets -/

namespace PolynomialSystems

open MvPolynomial Set

variable {σ ι : Type*}

/-- The added coordinate is followed by the three tests for each original polynomial.
The final bit chooses whether to negate the test. -/
abbrev LiftedSignTest (ι : Type*) := Option (Fin 3 × ι) × Bool

/-- All lifted inequalities use a single finite family independent of the sign vector. -/
noncomputable def liftedSignTest {K : Type*} [CommRing K] (g : ι → MvPolynomial σ K) :
    LiftedSignTest ι → MvPolynomial (Option σ) K
  | (test, negated) =>
    let h := match test with
      | none => X none - 1
      | some (j, i) =>
        let q := rename some (g i)
        if j = 0 then q else if j = 1 then X none * q - 1 else X none * q + 1
    if negated then -h else h

/-- Casting the original polynomials commutes with the sign lift. -/
theorem map_liftedSignTest {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (g : ι → MvPolynomial σ K) (test : LiftedSignTest ι) :
    map f (liftedSignTest g test) = liftedSignTest (fun i => map f (g i)) test := by
  rcases test with ⟨_ | ⟨j, i⟩, b⟩
  · cases b <;> simp only [liftedSignTest, Bool.false_eq_true, ↓reduceIte, map_neg, map_sub,
    map_X, map_one]
  · by_cases h₀ : j = 0
    · cases b <;> simp only [liftedSignTest, h₀, Bool.false_eq_true, ↓reduceIte, map_neg,
      map_rename]
    · by_cases h₁ : j = 1
      · subst j
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        cases b <;> simp only [liftedSignTest, h10, Bool.false_eq_true, ↓reduceIte,
          map_neg, map_sub, map_mul, map_X, map_rename, map_one]
      · cases b <;> simp only [liftedSignTest, h₀, h₁, Bool.false_eq_true, ↓reduceIte,
          map_neg, map_add, map_mul, map_X, map_rename, map_one]

/-- Select the nonnegative tests for one sign vector. Equality selects both signs. -/
def selectsLiftedSignTest (s : ι → SignType) : LiftedSignTest ι → Prop
  | (none, b) => b = false
  | (some (j, i), b) =>
    match s i with
    | .neg => b = true
    | .zero => j = 0 ∨ b = decide (j = 1)
    | .pos => b = false

/-- Each sign vector selects a basic closed feasible set on the extra variable. -/
noncomputable def liftedSignConstraints [Fintype ι] (s : ι → SignType) : Finset (LiftedSignTest ι)
  :=
  open Classical in Finset.univ.filter (selectsLiftedSignTest s)

private theorem aeval_liftedSignTest_coord (g : ι → MvPolynomial σ ℝ) (i : ι)
    (j : Fin 3) (b : Bool) (t : ℝ) (x : σ → ℝ) :
    aeval (projectiveLift t x) (liftedSignTest g (some (j, i), b)) =
      let z := aeval x (g i)
      let v := if j = 0 then z else if j = 1 then t * z - 1 else t * z + 1
      if b then -v else v := by
  obtain ⟨h₀, h₁, h₂⟩ := aeval_weakSignLift_coordinates (g i) t x
  classical
  by_cases hj₀ : j = 0
  · cases b <;> simp only [liftedSignTest, hj₀, ↓reduceIte, h₀, map_neg, Bool.false_eq_true]
  by_cases hj₁ : j = 1
  · subst j
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    cases b <;> simp only [liftedSignTest, h10, ↓reduceIte, h₁, map_neg, Bool.false_eq_true]
  · cases b <;> simp only [liftedSignTest, hj₀, hj₁, ↓reduceIte, h₂, map_neg, Bool.false_eq_true]

private theorem forall_selected_coord_iff (t z : ℝ) (s : SignType) :
    (∀ (j : Fin 3) (b : Bool),
      (match s with
        | .neg => b = true
        | .zero => j = 0 ∨ b = decide (j = 1)
        | .pos => b = false) →
      0 ≤ if b then -(if j = 0 then z else if j = 1 then t * z - 1 else t * z + 1)
        else if j = 0 then z else if j = 1 then t * z - 1 else t * z + 1) ↔
    weakSignCondition t z s := by
  have hThree (P : Fin 3 → Prop) : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 := by
    refine ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h j => ?_⟩
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  rw [hThree]
  cases s <;> simp [Bool.forall_bool, weakSignCondition]
  case zero =>
    intro _ _
    exact ⟨fun h => le_antisymm h.2 h.1, by rintro rfl; simp⟩
  case neg =>
    intro _ _
    constructor <;> intro h <;> linarith

/-- The selected constraints evaluate to the weak signs and the lower bound on
the extra coordinate. -/
theorem mem_liftedSignFeasible_iff [Fintype ι] (g : ι → MvPolynomial σ ℝ)
    (s : ι → SignType) (t : ℝ) (x : σ → ℝ) :
    projectiveLift t x ∈ polynomialFeasibleSet (liftedSignTest g) (liftedSignConstraints s) ↔
      1 ≤ t ∧ ∀ i, weakSignCondition t (aeval x (g i)) (s i) := by
  classical
  have hmem (j : LiftedSignTest ι) :
      j ∈ liftedSignConstraints s ↔ selectsLiftedSignTest s j := by simp [liftedSignConstraints]
  have hn : aeval (projectiveLift t x) (liftedSignTest g (none, false)) = t - 1 := by
    simp only [liftedSignTest, Bool.false_eq_true, ↓reduceIte, map_sub, map_one, aeval_X,
      projectiveLift_none]
  constructor
  · intro h
    refine ⟨sub_nonneg.mp (hn ▸ h _ ((hmem _).mpr rfl)), fun i => ?_⟩
    apply (forall_selected_coord_iff _ _ _).mp
    intro j b hb
    have h' := h (some (j, i), b) ((hmem _).mpr hb)
    rwa [aeval_liftedSignTest_coord] at h'
  · rintro ⟨ht, hx⟩ ⟨j, b⟩ hj
    have hs := (hmem _).mp hj
    cases j with
    | none =>
      change b = false at hs
      subst b
      rw [hn]
      exact sub_nonneg.mpr ht
    | some ji =>
      rcases ji with ⟨j, i⟩
      rw [aeval_liftedSignTest_coord]
      exact (forall_selected_coord_iff _ _ _).mpr (hx i) j b hs

/-- Projecting the lifted feasible set recovers the entire original sign region. -/
theorem image_liftedSignFeasible_eq [Fintype ι] (g : ι → MvPolynomial σ ℝ) (s : ι → SignType) :
    (fun z : Option σ → ℝ => fun i => z (some i)) ''
        polynomialFeasibleSet (liftedSignTest g) (liftedSignConstraints s) =
      {x : σ → ℝ | ∀ i, SignType.sign (aeval x (g i)) = s i} := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩ i
    have he : projectiveLift (w none) (fun j => w (some j)) = w :=
      funext fun j => by cases j <;> rfl
    rw [← he, mem_liftedSignFeasible_iff] at hw
    exact sign_of_weakCondition hw.1 (hw.2 i)
  · intro hx
    obtain ⟨t, ht, h⟩ := exists_weakConditions_of_signs (fun i => aeval x (g i))
    refine ⟨projectiveLift t x, (mem_liftedSignFeasible_iff g s t x).mpr ⟨ht, fun i => ?_⟩, rfl⟩
    simpa only [hx i] using h i

end PolynomialSystems
