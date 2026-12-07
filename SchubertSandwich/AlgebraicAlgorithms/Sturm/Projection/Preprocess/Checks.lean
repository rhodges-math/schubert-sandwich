import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.AugmentedColumns
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Scans

/-! # Verify proposed degrees against the signs used by the mathematical scans -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- The highest live coefficient is the proposed degree, or the zero row has degree zero. -/
def SturmHighestAccept {cap : ℕ} (present : Fin cap → Bool) (degree : Fin cap) (zero : Bool)
    : Prop :=
  if zero then degree.val = 0 ∧ ∀ j, present j = false
  else present degree = true ∧ ∀ j, degree.val < j.val → present j = false

/-- The common factor degree is the first live pivot in its bounded interval. -/
def SturmFirstAccept {cap : ℕ} (present : Fin cap → Bool) (limit degree : Fin cap) : Prop :=
  degree.val ≤ limit.val ∧ present degree = true ∧ ∀ j, j.val < degree.val → present j = false

private theorem scanDegree_none {R : Type*} [CommRing R] (sign : R → Option Bool)
    (a : SymbolicSturmRow R)
    (bound : ℕ) :
    a.scanDegree sign bound = none ↔ ∀ j ≤ bound, (sign (a.numerator.coeff j)).isSome = false := by
  induction bound with
  | zero =>
    rw [SymbolicSturmRow.scanDegree]
    cases h : (sign (a.numerator.coeff 0)).isSome
    · simp only [Bool.false_eq_true, ite_false, true_iff]
      intro j hj
      simpa only [Nat.eq_zero_of_le_zero hj] using h
    · simp only [ite_true, reduceCtorEq, false_iff]
      exact fun he => Bool.false_ne_true ((h.symm.trans (he 0 le_rfl)).symm)
  | succ n ih =>
    rw [SymbolicSturmRow.scanDegree]
    cases h : (sign (a.numerator.coeff (n + 1))).isSome
    · simp only [Bool.false_eq_true, ite_false, ih]
      constructor
      · intro he j hj
        by_cases hi : j = n + 1
        · simpa only [hi] using h
        · exact he j (by omega)
      · intro he j hj
        exact he j (hj.trans (Nat.le_succ _))
    · simp only [ite_true, reduceCtorEq, false_iff]
      exact fun he => Bool.false_ne_true ((h.symm.trans (he (n + 1) le_rfl)).symm)

private theorem scanDegree_some {R : Type*} [CommRing R] (sign : R → Option Bool)
    (a : SymbolicSturmRow R)
    (bound degree : ℕ) :
    a.scanDegree sign bound = some degree ↔
      degree ≤ bound ∧ (sign (a.numerator.coeff degree)).isSome = true ∧
        ∀ j ≤ bound, degree < j → (sign (a.numerator.coeff j)).isSome = false := by
  induction bound with
  | zero =>
    rw [SymbolicSturmRow.scanDegree]
    cases h : (sign (a.numerator.coeff 0)).isSome
    · simp only [Bool.false_eq_true, ite_false, reduceCtorEq, false_iff]
      rintro ⟨hb, hp, -⟩
      rw [Nat.eq_zero_of_le_zero hb] at hp
      exact Bool.false_ne_true (h.symm.trans hp)
    · simp only [ite_true, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, h, fun j hj hlt => (not_lt_of_ge hj hlt).elim⟩
      · exact fun ⟨hb, _, _⟩ => (Nat.eq_zero_of_le_zero hb).symm
  | succ n ih =>
    rw [SymbolicSturmRow.scanDegree]
    cases h : (sign (a.numerator.coeff (n + 1))).isSome
    · simp only [Bool.false_eq_true, ite_false, ih]
      constructor
      · rintro ⟨hd, hp, hRest⟩
        refine ⟨hd.trans (Nat.le_succ _), hp, fun j hj hlt => ?_⟩
        by_cases he : j = n + 1
        · simpa only [he] using h
        · exact hRest j (by omega) hlt
      · rintro ⟨hd, hp, hRest⟩
        have hn : degree ≤ n := by
          by_contra! hlt
          have he : degree = n + 1 := by omega
          rw [he] at hp
          exact Bool.false_ne_true (h.symm.trans hp)
        exact ⟨hn, hp, fun j hj hlt => hRest j (hj.trans (Nat.le_succ _)) hlt⟩
    · simp only [ite_true, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, h, fun j hj hlt => (not_lt_of_ge hj hlt).elim⟩
      · rintro ⟨hd, _, hRest⟩
        by_contra! he
        exact Bool.false_ne_true ((h.symm.trans (hRest (n + 1) le_rfl
          (lt_of_le_of_ne hd (Ne.symm he)))).symm)

/-- The highest-degree check accepts precisely the true specialized degree and zero flag. -/
theorem sturmHighestAccept_spec {R : Type*} [CommRing R] (f : R →+* ℝ) (a : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) {cap : ℕ} (hCap : (a.specialize f).natDegree < cap)
    (read : Fin cap → Bool) (degree : Fin cap) (zero : Bool)
    (hRead : ∀ j, read j = (evaluationSign (f (a.numerator.coeff j.val))).isSome) :
    SturmHighestAccept read degree zero ↔
      degree.val = (a.specialize f).natDegree ∧ zero = decide (a.specialize f = 0) := by
  let sign := evaluationSign ∘ f
  have hScan := SymbolicSturmRow.scanDegree_spec f a ha (cap - 1) (by omega)
  cases zero with
  | false =>
    have h : SturmHighestAccept read degree false ↔ a.scanDegree sign (cap - 1) = some
      degree.val := by
      rw [scanDegree_some]
      unfold SturmHighestAccept
      constructor
      · rintro ⟨hp, hh⟩
        exact ⟨by have := degree.isLt; omega, (hRead degree).symm.trans hp,
          fun j hj hlt => (hRead ⟨j, by omega⟩).symm.trans (hh ⟨j, by omega⟩ hlt)⟩
      · rintro ⟨_, hp, hRest⟩
        exact ⟨(hRead degree).trans hp, fun j hj => (hRead j).trans (hRest j.val (by
          have := j.isLt
          omega) hj)⟩
    rw [h, hScan]
    by_cases hz : a.specialize f = 0 <;> simp [hz, eq_comm]
  | true =>
    have h : SturmHighestAccept read degree true ↔
        degree.val = 0 ∧ a.scanDegree sign (cap - 1) = none := by
      rw [scanDegree_none]
      unfold SturmHighestAccept
      constructor
      · rintro ⟨hp, hh⟩
        exact ⟨hp, fun j hj => (hRead ⟨j, by omega⟩).symm.trans (hh ⟨j, by omega⟩)⟩
      · rintro ⟨hp, hRest⟩
        exact ⟨hp, fun j => (hRead j).trans (hRest j.val (by have := j.isLt; omega))⟩
    rw [h, hScan]
    by_cases hz : a.specialize f = 0 <;> simp [hz]

/-- The first passing common-factor check identifies the degree of the specialized gcd. -/
theorem sturmFirstAccept_spec {R : Type*} [CommRing R] (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hnz : a.specialize f ≠ 0)
    {cap : ℕ} (read : Fin cap → Bool) (m n degree : Fin cap) (zero : Bool)
    (hm : m.val = (a.specialize f).natDegree) (hn : n.val = (b.specialize f).natDegree)
    (hz : zero = decide (b.specialize f = 0))
    (hRead : ∀ j, read j = (evaluationSign (f (a.commonFactorTest b m.val n.val j.val
      zero))).isSome) :
    SturmFirstAccept read m degree ↔
      degree.val = (EuclideanDomain.gcd (a.specialize f) (b.specialize f)).natDegree := by
  let flag := fun j => (evaluationSign (f (a.commonFactorTest b m.val n.val j zero))).isSome
  have hScan : (List.range' 0 (m.val + 1)).find? flag =
      some (EuclideanDomain.gcd (a.specialize f) (b.specialize f)).natDegree := by
    unfold flag
    rw [hm, hn, hz]
    exact SymbolicSturmRow.scanCommonFactor_spec f a b ha hb hnz
  have hFind : (List.range' 0 (m.val + 1)).find? flag = some degree.val ↔ SturmFirstAccept
    read m degree := by
    rw [List.find?_range'_eq_some]
    simp only [List.mem_range'_1, Nat.zero_le, Nat.zero_add, true_and]
    constructor
    · rintro ⟨hd, hAt, hSmall⟩
      refine ⟨Nat.le_of_lt_succ hAt, (hRead degree).trans hd, fun j hj => ?_⟩
      exact (hRead j).trans (by
        simpa only [Bool.not_eq_true_eq_eq_false] using hSmall j.val trivial hj)
    · rintro ⟨hd, hAt, hSmall⟩
      refine ⟨(hRead degree).symm.trans hAt, Nat.lt_succ_of_le hd, fun j _ hj => ?_⟩
      let i : Fin cap := ⟨j, hj.trans degree.isLt⟩
      rw [Bool.not_eq_true_eq_eq_false]
      exact (hRead i).symm.trans (hSmall i hj)
  rw [← hFind, hScan, Option.some.injEq, eq_comm]

end RelativizedClasses
