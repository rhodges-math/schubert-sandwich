import SchubertSandwich.SchubertPolynomials.Basis.Global
import SchubertSandwich.SchubertPolynomials.Stability.Divided

/-! # Block sums of Schubert polynomials

Macdonald's block-sum formula multiplies Schubert polynomials when the moved
positions of the factors lie on opposite sides of a cut. Adjacent divided
differences respect the two blocks, and their iterates extract Schubert
coordinates.
-/

namespace SchubertPolynomial

open FinitaryPerm

variable {R : Type*} [CommRing R]

private theorem fixed_prefix_apply_gt {m : ℕ} {v : FinitaryPerm ℕ+}
    (hv : ∀ j : ℕ+, (j : ℕ) ≤ m → v j = j) {i : ℕ+} (hi : m < (i : ℕ)) :
    m < (v i : ℕ) := by
  by_contra! hc
  have he : v i = i := v.injective (hv (v i) hc)
  rw [he] at hc
  exact (not_le_of_gt hi) hc

private theorem block_mul_left {m : ℕ} {u v : FinitaryPerm ℕ+}
    (hv : ∀ j : ℕ+, (j : ℕ) ≤ m → v j = j) {i : ℕ+} (hi : (i : ℕ) ≤ m) :
    (u * v) i = u i := by
  rw [FinitaryPerm.mul_apply, hv i hi]

private theorem block_mul_right {m : ℕ} {u v : FinitaryPerm ℕ+}
    (hu : IsSupported m u) (hv : ∀ j : ℕ+, (j : ℕ) ≤ m → v j = j)
    {i : ℕ+} (hi : m < (i : ℕ)) : (u * v) i = v i := by
  rw [FinitaryPerm.mul_apply, hu (v i) (fixed_prefix_apply_gt hv hi)]

private theorem block_commute {m : ℕ} {u v : FinitaryPerm ℕ+} (hu : IsSupported m u)
    (hv : ∀ j : ℕ+, (j : ℕ) ≤ m → v j = j) : Commute u v := by
  change u * v = v * u
  apply FinitaryPerm.ext
  intro i
  by_cases hi : (i : ℕ) ≤ m
  · rw [block_mul_left hv hi, FinitaryPerm.mul_apply, hv (u i) ((hu.apply_le_iff i).mpr hi)]
  · have hgt := lt_of_not_ge hi
    rw [block_mul_right hu hv hgt, FinitaryPerm.mul_apply, hu i hgt]

private theorem simple_supported {m : ℕ} {i : ℕ+} (hi : (i : ℕ) < m) :
    IsSupported m (simpleTransposition i) := by
  intro j hj
  apply swap_apply_of_ne
  · intro he
    subst j
    omega
  · intro he
    subst j
    change m < (i : ℕ) + 1 at hj
    omega

private theorem mul_simple_fixes_prefix {m : ℕ} {v : FinitaryPerm ℕ+} {i : ℕ+}
    (hv : ∀ j : ℕ+, (j : ℕ) ≤ m → v j = j) (hi : m < (i : ℕ))
    (j : ℕ+) (hj : (j : ℕ) ≤ m) : (v * simpleTransposition i) j = j := by
  rw [FinitaryPerm.mul_apply, simpleTransposition, swap_apply_of_ne, hv j hj]
  · intro he
    subst j
    omega
  · intro he
    subst j
    change (i : ℕ) + 1 ≤ m at hj
    omega

private theorem eq_of_divided_and_constant {p q : MvPolynomial ℕ+ R}
    (hd : ∀ i, dividedDifference R i p = dividedDifference R i q)
    (hc : MvPolynomial.constantCoeff p = MvPolynomial.constantCoeff q) : p = q := by
  have hw (word : List ℕ+) (hne : word ≠ []) :
      wordDividedDifference R word p = wordDividedDifference R word q := by
    induction word with
    | nil => exact (hne rfl).elim
    | cons i word ih =>
      simp only [wordDividedDifference_cons, LinearMap.comp_apply]
      cases word with
      | nil => simpa only [wordDividedDifference_nil, LinearMap.id_apply] using hd i
      | cons j word => rw [ih (List.cons_ne_nil j word)]
  apply (schubertBasis R).repr.injective
  apply Finsupp.ext
  intro w
  simp only [schubertBasis_repr, schubertFunctional_apply]
  change (wordDividedDifference R w.lexFirstReducedWord p).coeff 0 =
    (wordDividedDifference R w.lexFirstReducedWord q).coeff 0
  by_cases hnil : w.lexFirstReducedWord = []
  · simpa only [hnil, wordDividedDifference_nil, LinearMap.id_apply,
      MvPolynomial.constantCoeff_eq] using hc
  · rw [hw _ hnil]

private theorem schubert_constant (w : FinitaryPerm ℕ+) [Decidable (w = 1)] :
    MvPolynomial.constantCoeff (schubert R w) = if w = 1 then 1 else 0 := by
  rw [MvPolynomial.constantCoeff_eq]
  by_cases hw : w = 1
  · rw [ite_eq_left hw, hw, schubert_one, MvPolynomial.coeff_one, ite_eq_left rfl]
  · rw [ite_eq_right hw]
    apply (schubert_isHomogeneous (R := R) w).coeff_eq_zero
    rw [map_zero]
    exact fun hz => hw ((length_eq_zero_iff w).mp hz.symm)

private theorem block_const {m : ℕ} {u v : FinitaryPerm ℕ+} (hu : IsSupported m u)
    (hv : ∀ j : ℕ+, (j : ℕ) ≤ m → v j = j) :
    MvPolynomial.constantCoeff (schubert R (u * v)) =
      MvPolynomial.constantCoeff (schubert R u * schubert R v) := by
  classical
  simp only [map_mul, schubert_constant]
  by_cases he : u = 1
  · simp only [he, one_mul, ite_true]
  · have hne : u * v ≠ 1 := by
      intro hprod
      apply he
      apply FinitaryPerm.ext
      intro j
      by_cases hj : (j : ℕ) ≤ m
      · rw [← block_mul_left hv hj, hprod]
      · exact hu j (lt_of_not_ge hj)
    simp only [ite_eq_right he, ite_eq_right hne, zero_mul]

/-- Macdonald's block-sum formula for two increasing disjoint intervals of positions. -/
theorem schubert_mul_of_disjoint_intervals (R : Type*) [CommRing R] (m : ℕ)
    (u v : FinitaryPerm ℕ+) (hu : FinitaryPerm.IsSupported m u)
    (hv : ∀ j : ℕ+, (j : ℕ) ≤ m → v j = j) :
    schubert R (u * v) = schubert R u * schubert R v := by
  classical
  have step (L : ℕ) : ∀ a b : FinitaryPerm ℕ+, IsSupported m a →
      (∀ j : ℕ+, (j : ℕ) ≤ m → b j = j) → a.length + b.length = L →
      schubert R (a * b) = schubert R a * schubert R b := by
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro a b ha hb hL
      apply eq_of_divided_and_constant _ (block_const ha hb)
      intro i
      rw [dividedDifference_mul]
      rcases lt_trichotomy (i : ℕ) m with hi | hi | hi
      · have hnext : ((i + 1 : ℕ+) : ℕ) ≤ m := Nat.succ_le_of_lt hi
        have hasc : b i < b (i + 1) := by
          rw [hb i hi.le, hb (i + 1) hnext]
          exact Nat.lt_succ_self (i : ℕ)
        have hdes : HasDescent (a * b) i ↔ HasDescent a i := by
          unfold HasDescent
          rw [block_mul_left hb hi.le, block_mul_left hb hnext]
        rw [divided_schubert_of_ascent _ _ hasc, mul_zero, add_zero]
        rw [divided_schubert, divided_schubert, hdes]
        split
        · rename_i hd
          have hs := simple_supported hi
          have hlen := length_mul_simple_of_descent a i hd
          have hlt : (a * simpleTransposition i).length + b.length < L := by omega
          rw [mul_assoc a b, ← (block_commute hs hb).eq, ← mul_assoc]
          exact ih _ hlt (a * simpleTransposition i) b (ha.mul hs) hb rfl
        · rw [zero_mul]
      · have hj : m < ((i + 1 : ℕ+) : ℕ) := by
          change m < (i : ℕ) + 1
          omega
        have hal := (ha.apply_le_iff i).mpr hi.le
        have hbr := fixed_prefix_apply_gt hb hj
        have ha' : a i < a (i + 1) := by
          rw [ha (i + 1) hj]
          exact Nat.lt_of_le_of_lt hal hj
        have hb' : b i < b (i + 1) := by
          rw [hb i hi.le]
          exact Nat.lt_of_le_of_lt hi.le hbr
        have hab' : (a * b) i < (a * b) (i + 1) := by
          rw [block_mul_left hb hi.le, block_mul_right ha hb hj]
          exact Nat.lt_of_le_of_lt hal hbr
        rw [divided_schubert_of_ascent _ _ ha', divided_schubert_of_ascent _ _ hb',
          divided_schubert_of_ascent _ _ hab', zero_mul, mul_zero, add_zero]
      · have hnext : m < ((i + 1 : ℕ+) : ℕ) := lt_trans hi (Nat.lt_succ_self _)
        have ha' : a i < a (i + 1) := by
          rw [ha i hi, ha (i + 1) hnext]
          exact Nat.lt_succ_self (i : ℕ)
        have hzero := divided_schubert_of_ascent (R := R) a i ha'
        have hswap := (variableDividedDifference_eq_zero
          (show i ≠ i + 1 from (show i < i + 1 from Nat.lt_succ_self _).ne)
          (schubert R a)).mp hzero
        have hdes : HasDescent (a * b) i ↔ HasDescent b i := by
          unfold HasDescent
          rw [block_mul_right ha hb hi, block_mul_right ha hb hnext]
        rw [hzero, hswap, zero_mul, zero_add, divided_schubert, divided_schubert, hdes]
        split
        · rename_i hd
          have hlen := length_mul_simple_of_descent b i hd
          have hlt : a.length + (b * simpleTransposition i).length < L := by omega
          rw [mul_assoc]
          exact ih _ hlt a (b * simpleTransposition i) ha (mul_simple_fixes_prefix hb hi) rfl
        · rw [mul_zero]
  exact step _ u v hu hv rfl

end SchubertPolynomial
