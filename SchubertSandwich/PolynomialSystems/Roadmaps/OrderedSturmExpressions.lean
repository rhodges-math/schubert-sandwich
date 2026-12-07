import SchubertSandwich.PolynomialSystems.Roadmaps.GermPolynomialSigns
import Mathlib.Algebra.Order.Field.Basic

/-! # Polynomial sign descriptions of finite field computations -/
namespace PolynomialSystems

open MvPolynomial

/-- Decide a sign comparison using the ordered field's comparison operations. -/
local instance decideOrderedSignTest {K : Type*} [Zero K] [LinearOrder K]
    (test : SignTest) (x : K) : Decidable (signTestInField test x) := by
  cases test <;> unfold signTestInField <;> infer_instance

/-- A Boolean expression whose atoms directly contain the tested polynomials. -/
inductive PolynomialSignTree (n : ℕ)
  | truth (value : Bool)
  | test (comparison : SignTest) (polynomial : MvPolynomial (Fin n) ℤ)
  | neg (body : PolynomialSignTree n)
  | conj (left right : PolynomialSignTree n)
  | disj (left right : PolynomialSignTree n)

/-- Interpret the tree over an ordered field. -/
def PolynomialSignTree.holds {K : Type*} [Field K] [LinearOrder K] {n : ℕ}
    (x : Fin n → K) : PolynomialSignTree n → Prop
  | .truth b => b = true
  | .test sign p => signTestInField sign (eval₂ (Int.castRingHom K) x p)
  | .neg f => ¬f.holds x
  | .conj f g => f.holds x ∧ g.holds x
  | .disj f g => f.holds x ∨ g.holds x

/-- The arithmetic operations and sign-controlled branches in a finite field computation. -/
inductive OrderedFieldExpr (n : ℕ)
  | coordinate (i : Fin n)
  | constant (a : ℤ)
  | add (left right : OrderedFieldExpr n)
  | neg (value : OrderedFieldExpr n)
  | mul (left right : OrderedFieldExpr n)
  | inv (value : OrderedFieldExpr n)
  | select (test : SignTest) (value yes no : OrderedFieldExpr n)

/-- Interpret a finite field computation on its coefficient parameters. -/
def OrderedFieldExpr.eval {K : Type*} [Field K] [LinearOrder K] {n : ℕ}
    (x : Fin n → K) : OrderedFieldExpr n → K
  | .coordinate i => x i
  | .constant a => a
  | .add e f => e.eval x + f.eval x
  | .neg e => -e.eval x
  | .mul e f => e.eval x * f.eval x
  | .inv e => (e.eval x)⁻¹
  | .select test e a b =>
    if signTestInField test (e.eval x) then a.eval x else b.eval x

/-- One rational branch of a field expression. -/
structure OrderedRationalBranch (n : ℕ) where
  /-- Guard for the branch's domain. -/
  guard : PolynomialSignTree n
  /-- Numerator on the branch. -/
  numerator : MvPolynomial (Fin n) ℤ
  /-- Denominator, which is nonzero on the branch. -/
  denominator : MvPolynomial (Fin n) ℤ

private def orderedBranchPair {n : ℕ} (f : OrderedRationalBranch n → OrderedRationalBranch n →
    OrderedRationalBranch n) (a b : List (OrderedRationalBranch n)) : List (OrderedRationalBranch n)
      :=
  a.flatMap fun r => b.map (f r)

private theorem mem_orderedBranchPair {n : ℕ} {f : OrderedRationalBranch n →
    OrderedRationalBranch n →
    OrderedRationalBranch n} {a b : List (OrderedRationalBranch n)} {r : OrderedRationalBranch n} :
    r ∈ orderedBranchPair f a b ↔ ∃ u ∈ a, ∃ v ∈ b, f u v = r := by
  simp only [orderedBranchPair, List.mem_flatMap, List.mem_map]

/-- Select a branch by the sign of its numerator times its denominator. -/
noncomputable def OrderedRationalBranch.signGuard {n : ℕ} (r : OrderedRationalBranch n)
    (test : SignTest) :
    PolynomialSignTree n :=
  .test test (r.numerator * r.denominator)

/-- Expand a finite expression into rational branches guarded by polynomial signs. -/
noncomputable def OrderedFieldExpr.branches {n : ℕ} : OrderedFieldExpr n → List
    (OrderedRationalBranch n)
  | .coordinate i => [⟨.truth true, X i, 1⟩]
  | .constant a => [⟨.truth true, C a, 1⟩]
  | .add e f => orderedBranchPair (fun u v => ⟨.conj u.guard v.guard,
      u.numerator * v.denominator + u.denominator * v.numerator,
      u.denominator * v.denominator⟩) e.branches f.branches
  | .neg e => e.branches.map fun r => ⟨r.guard, -r.numerator, r.denominator⟩
  | .mul e f => orderedBranchPair (fun u v => ⟨.conj u.guard v.guard,
      u.numerator * v.numerator, u.denominator * v.denominator⟩) e.branches f.branches
  | .inv e => e.branches.flatMap fun r =>
    [⟨.conj r.guard (.test .eq r.numerator), 0, 1⟩,
      ⟨.conj r.guard (.test .ne r.numerator), r.denominator, r.numerator⟩]
  | .select test e a b =>
    orderedBranchPair (fun u r => ⟨.conj u.guard (.conj (u.signGuard test) r.guard),
      r.numerator, r.denominator⟩) e.branches a.branches ++
    orderedBranchPair (fun u r => ⟨.conj u.guard (.conj (.neg (u.signGuard test)) r.guard),
      r.numerator, r.denominator⟩) e.branches b.branches

private theorem signTestInField_mul_pos {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]
    (test : SignTest) (x : K) {a : K} (ha : 0 < a) :
    signTestInField test (x * a) ↔ signTestInField test x := by
  cases test
  case lt => simpa only [signTestInField, zero_mul] using (mul_lt_mul_iff_left₀ (b := x)
    (c := 0) ha)
  case le => simpa only [signTestInField, zero_mul] using (mul_le_mul_iff_left₀ (b := x)
    (c := 0) ha)
  all_goals simp [signTestInField, ha, ha.ne']

private theorem signTestInField_div_iff_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]
    (test : SignTest) (num : K) {den : K} (hd : den ≠ 0) :
    signTestInField test (num / den) ↔ signTestInField test (num * den) := by
  have heq : (num / den) * den ^ 2 = num * den := by
    rw [pow_two, ← mul_assoc, div_mul_cancel₀ num hd]
  have hs := signTestInField_mul_pos test (num / den) (sq_pos_of_ne_zero hd)
  rw [heq] at hs
  exact hs.symm

private theorem signGuard_holds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (r : OrderedRationalBranch n) (test : SignTest) (x : Fin n → K)
    (hd : eval₂ (Int.castRingHom K) x r.denominator ≠ 0) :
    (r.signGuard test).holds x ↔ signTestInField test
      (eval₂ (Int.castRingHom K) x r.numerator / eval₂ (Int.castRingHom K) x r.denominator) := by
  simpa only [OrderedRationalBranch.signGuard, PolynomialSignTree.holds, eval₂_mul] using
    (signTestInField_div_iff_mul test _ hd).symm

private abbrev evalIntPolynomial {K : Type*} [Field K] {n : ℕ} (x : Fin n → K) :
    MvPolynomial (Fin n) ℤ →+* K := eval₂Hom (Int.castRingHom K) x

/-- Every branch with a satisfied guard has a nonzero denominator and agrees
with the value of the original expression. -/
theorem OrderedFieldExpr.branch_correct {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (x : Fin n → K) (e : OrderedFieldExpr n)
    {r : OrderedRationalBranch n} (hr : r ∈ e.branches) (hg : r.guard.holds x) :
    evalIntPolynomial x r.denominator ≠ 0 ∧
      e.eval x = evalIntPolynomial x r.numerator / evalIntPolynomial x r.denominator := by
  let E := evalIntPolynomial x
  induction e generalizing r with
  | coordinate i =>
    have : r = ⟨.truth true, X i, 1⟩ := List.mem_singleton.mp hr
    subst r
    simp [OrderedFieldExpr.eval]
  | constant a =>
    have : r = ⟨.truth true, C a, 1⟩ := List.mem_singleton.mp hr
    subst r
    simp [OrderedFieldExpr.eval]
  | add e f he hf =>
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_orderedBranchPair.mp hr
    obtain ⟨huD, huE⟩ := he hu hg.1
    obtain ⟨hvD, hvE⟩ := hf hv hg.2
    change E (u.denominator * v.denominator) ≠ 0 ∧
      e.eval x + f.eval x = E (u.numerator * v.denominator + u.denominator * v.numerator) /
        E (u.denominator * v.denominator)
    simp only [map_mul, map_add, huE, hvE]
    exact ⟨mul_ne_zero huD hvD, div_add_div _ _ huD hvD⟩
  | neg e he =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨huD, huE⟩ := he hu hg
    refine ⟨huD, ?_⟩
    change -e.eval x = E (-u.numerator) / E u.denominator
    rw [map_neg, huE, neg_div]
  | mul e f he hf =>
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_orderedBranchPair.mp hr
    obtain ⟨huD, huE⟩ := he hu hg.1
    obtain ⟨hvD, hvE⟩ := hf hv hg.2
    change E (u.denominator * v.denominator) ≠ 0 ∧
      e.eval x * f.eval x = E (u.numerator * v.numerator) / E (u.denominator * v.denominator)
    simp only [map_mul, huE, hvE]
    exact ⟨mul_ne_zero huD hvD, div_mul_div_comm _ _ _ _⟩
  | inv e he =>
    obtain ⟨u, hu, hr⟩ := List.mem_flatMap.mp hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl
    · obtain ⟨_, huE⟩ := he hu hg.1
      have hz : evalIntPolynomial x u.numerator = 0 := hg.2
      change E 1 ≠ 0 ∧ (e.eval x)⁻¹ = E 0 / E 1
      exact ⟨by rw [map_one]; exact one_ne_zero, by rw [huE, hz, zero_div, inv_zero, map_zero,
        zero_div]⟩
    · obtain ⟨_, huE⟩ := he hu hg.1
      refine ⟨hg.2, ?_⟩
      change (e.eval x)⁻¹ = E u.denominator / E u.numerator
      rw [huE, inv_div]
  | select test e a b he ha hb =>
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨u, hu, v, hv, heq⟩ := mem_orderedBranchPair.mp hr
      subst r
      obtain ⟨huD, huE⟩ := he hu hg.1
      have ht : signTestInField test (e.eval x) := by
        rw [huE]
        exact (signGuard_holds u test x huD).mp hg.2.1
      simpa only [OrderedFieldExpr.eval, ite_eq_left ht] using ha hv hg.2.2
    · obtain ⟨u, hu, v, hv, heq⟩ := mem_orderedBranchPair.mp hr
      subst r
      obtain ⟨huD, huE⟩ := he hu hg.1
      have ht : ¬signTestInField test (e.eval x) := by
        rw [huE]
        exact fun h => hg.2.1 ((signGuard_holds u test x huD).mpr h)
      simpa only [OrderedFieldExpr.eval, ite_eq_right ht] using hb hv hg.2.2

/-- At every coefficient assignment, at least one expanded branch applies. -/
theorem OrderedFieldExpr.branch_exists {K : Type*} [Field K] [LinearOrder K]
    {n : ℕ} (x : Fin n → K) (e : OrderedFieldExpr n) :
    ∃ r ∈ e.branches, r.guard.holds x := by
  induction e with
  | coordinate i => exact ⟨_, List.mem_singleton_self _, rfl⟩
  | constant a => exact ⟨_, List.mem_singleton_self _, rfl⟩
  | add e f he hf =>
    obtain ⟨u, hu, huG⟩ := he
    obtain ⟨v, hv, hvG⟩ := hf
    exact ⟨_, mem_orderedBranchPair.mpr ⟨u, hu, v, hv, rfl⟩, huG, hvG⟩
  | neg e he =>
    obtain ⟨u, hu, huG⟩ := he
    exact ⟨_, List.mem_map.mpr ⟨u, hu, rfl⟩, huG⟩
  | mul e f he hf =>
    obtain ⟨u, hu, huG⟩ := he
    obtain ⟨v, hv, hvG⟩ := hf
    exact ⟨_, mem_orderedBranchPair.mpr ⟨u, hu, v, hv, rfl⟩, huG, hvG⟩
  | inv e he =>
    obtain ⟨u, hu, huG⟩ := he
    by_cases h : evalIntPolynomial x u.numerator = 0
    · exact ⟨_, List.mem_flatMap.mpr ⟨u, hu, List.mem_cons_self⟩, huG, h⟩
    · exact ⟨_, List.mem_flatMap.mpr ⟨u, hu, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩,
        huG, h⟩
  | select test e a b he ha hb =>
    obtain ⟨u, hu, huG⟩ := he
    by_cases h : (u.signGuard test).holds x
    · obtain ⟨v, hv, hvG⟩ := ha
      exact ⟨_, List.mem_append.mpr (Or.inl (mem_orderedBranchPair.mpr ⟨u, hu, v, hv, rfl⟩)),
        huG, h, hvG⟩
    · obtain ⟨v, hv, hvG⟩ := hb
      exact ⟨_, List.mem_append.mpr (Or.inr (mem_orderedBranchPair.mpr ⟨u, hu, v, hv, rfl⟩)),
        huG, h, hvG⟩

/-- Join finitely many sign formulas by disjunction. -/
def PolynomialSignTree.disjoin {n : ℕ} : List (PolynomialSignTree n) → PolynomialSignTree n
  | [] => .truth false
  | f :: fs => .disj f (disjoin fs)

/-- The disjunction holds when one member holds. -/
theorem PolynomialSignTree.holds_disjoin {K : Type*} [Field K] [LinearOrder K]
    {n : ℕ} (x : Fin n → K) (fs : List (PolynomialSignTree n)) :
    (disjoin fs).holds x ↔ ∃ f ∈ fs, f.holds x := by
  induction fs with
  | nil => simp [disjoin, holds]
  | cons f fs ih => simp [disjoin, holds, ih]

/-- A sign test on the output of a field expression becomes a
quantifier-free polynomial sign formula in its parameters. -/
noncomputable def OrderedFieldExpr.signFormula {n : ℕ} (e : OrderedFieldExpr n) (test : SignTest) :
    PolynomialSignTree n :=
  .disjoin (e.branches.map fun r => .conj r.guard (r.signGuard test))

/-- The polynomial sign formula agrees with the original expression test. -/
theorem OrderedFieldExpr.signFormula_holds {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (x : Fin n → K) (e : OrderedFieldExpr n) (test : SignTest) :
    (e.signFormula test).holds x ↔ signTestInField test (e.eval x) := by
  simp only [OrderedFieldExpr.signFormula, PolynomialSignTree.holds_disjoin, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hg, hs⟩
    obtain ⟨hden, heval⟩ := e.branch_correct x hr hg
    rw [heval]
    exact (signGuard_holds r test x hden).mp hs
  · intro ht
    obtain ⟨r, hr, hg⟩ := e.branch_exists x
    obtain ⟨hden, heval⟩ := e.branch_correct x hr hg
    rw [heval] at ht
    exact ⟨_, ⟨r, hr, rfl⟩, hg, (signGuard_holds r test x hden).mpr ht⟩

end PolynomialSystems
