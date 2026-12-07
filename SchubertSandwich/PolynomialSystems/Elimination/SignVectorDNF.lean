import SchubertSandwich.PolynomialSystems.Renegar
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Fintype.EquivFin

/-! # A disjunctive normal form from the accepted univariate sign vectors -/

namespace PolynomialSystems

variable {ι : Type*} [Fintype ι]

/-- The relation to zero expressing exactly one ternary sign. -/
def signTypeTest : SignType → SignTest
  | .neg => .lt
  | .zero => .eq
  | .pos => .gt

/-- The sign test holds exactly at real values with that sign. -/
theorem signTypeTest_holds_iff (s : SignType) (x : ℝ) :
    (signTypeTest s).holds x ↔ SignType.sign x = s := by
  cases s with
  | neg => exact (sign_eq_neg_one_iff (a := x)).symm
  | zero => exact (sign_eq_zero_iff (a := x)).symm
  | pos => exact (sign_eq_one_iff (a := x)).symm

/-- The conjunction describing one specified sign vector. -/
noncomputable def signVectorClause (p : ι → Polynomial ℤ) (s : ι → SignType) :
    List UnivariateSignAtom :=
  List.ofFn (fun i : Fin (Fintype.card ι) =>
    let j := (Fintype.equivFin ι).symm i
    ⟨p j, signTypeTest (s j)⟩)

/-- A clause holds exactly at points with the prescribed vector of signs. -/
theorem signVectorClause_holds_iff (p : ι → Polynomial ℤ) (s : ι → SignType) (x : ℝ) :
    (∀ a ∈ signVectorClause p s, a.holds x) ↔
      ∀ j, SignType.sign ((p j).eval₂ (Int.castRingHom ℝ) x) = s j := by
  constructor
  · intro h j
    let j' := Fintype.equivFin ι j
    let a : UnivariateSignAtom := ⟨p j, signTypeTest (s j)⟩
    have ha : a ∈ signVectorClause p s := by
      apply List.mem_ofFn.mpr
      exact ⟨j', by simp only [j', Equiv.symm_apply_apply, a]⟩
    exact (signTypeTest_holds_iff _ _).mp (h a ha)
  · intro h a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (signTypeTest_holds_iff _ _).mpr (h _)

/-- Join the conjunctions for all accepted vectors. -/
noncomputable def signVectorDNF (p : ι → Polynomial ℤ) (vectors : List (ι → SignType)) :
    RealQEOutput :=
  vectors.map (signVectorClause p)

/-- This output accepts exactly the listed sign vectors. -/
theorem signVectorDNF_holds_iff (p : ι → Polynomial ℤ) (vectors : List (ι → SignType)) (x : ℝ) :
    (signVectorDNF p vectors).holds x ↔
      (fun j => SignType.sign ((p j).eval₂ (Int.castRingHom ℝ) x)) ∈ vectors := by
  change (∃ clause ∈ vectors.map (signVectorClause p), ∀ a ∈ clause, a.holds x) ↔ _
  constructor
  · rintro ⟨clause, hc, hx⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
    have h := funext ((signVectorClause_holds_iff p s x).mp hx)
    exact h.symm ▸ hs
  · intro h
    refine ⟨_, List.mem_map.mpr ⟨_, h, rfl⟩, (signVectorClause_holds_iff p _ x).mpr (fun _ => rfl)⟩

/-- The number of conjunctions is the number of accepted vectors, and each
conjunction uses one copy of each base polynomial. -/
theorem signVectorDNF_size (p : ι → Polynomial ℤ) (vectors : List (ι → SignType)) :
    (signVectorDNF p vectors).length = vectors.length ∧
      (signVectorDNF p vectors).flatten.length = vectors.length * Fintype.card ι := by
  refine ⟨by simp only [signVectorDNF, List.length_map], ?_⟩
  induction vectors with
  | nil => simp [signVectorDNF]
  | cons s vectors ih =>
    change (signVectorClause p s ++ (signVectorDNF p vectors).flatten).length = _
    rw [List.length_append, ih, signVectorClause, List.length_ofFn, List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

end PolynomialSystems
