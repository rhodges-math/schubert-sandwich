import SchubertSandwich.PolynomialSystems.Roadmaps.OrderedSturmCoefficientPrograms
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-! # Polynomial division by bounded coefficient programs -/
namespace PolynomialSystems

open Polynomial

namespace CoefficientProgram

variable {n D : ℕ}

private def divideStep (q : CoefficientProgram n D) (d : Fin (D + 1)) (j : ℕ)
    (state : CoefficientProgram n D × CoefficientProgram n D) :
    CoefficientProgram n D × CoefficientProgram n D :=
  let scale : OrderedFieldExpr n := .mul (state.2.coefficientAt j) (.inv (q d))
  let shift := j - d.val
  (fun i => if i.val = shift then .add (state.1 i) scale else state.1 i,
    fun i => if shift ≤ i.val then
      .add (state.2 i) (.neg (.mul scale (q.coefficientAt (i.val - shift))))
      else state.2 i)

private def divideAtDegree (q : CoefficientProgram n D) (d : Fin (D + 1)) :
    ℕ → (CoefficientProgram n D × CoefficientProgram n D) →
      CoefficientProgram n D × CoefficientProgram n D
  | 0, state => state
  | j + 1, state =>
    if d.val ≤ j then divideAtDegree q d j (divideStep q d j state) else state

private theorem divideStep_eval {K : Type*} [Field K] [LinearOrder K]
    (x : Fin n → K) (q : CoefficientProgram n D) (d : Fin (D + 1))
    (j : ℕ) (hj : j ≤ D) (hjd : d.val ≤ j)
    (state : CoefficientProgram n D × CoefficientProgram n D)
    (hr : (state.2.polynomial x).degree < (j + 1 : ℕ))
    (hq : (q.polynomial x).natDegree = d.val) (hq₀ : q.polynomial x ≠ 0) :
    let state' := divideStep q d j state
    (q.polynomial x) * (state'.1.polynomial x) + state'.2.polynomial x =
      (q.polynomial x) * (state.1.polynomial x) + state.2.polynomial x ∧
      (state'.2.polynomial x).degree < (j : ℕ) := by
  let qP := q.polynomial x
  let rP := state.2.polynomial x
  let uP := state.1.polynomial x
  let a := rP.coeff j / qP.coeff d.val
  let s := j - d.val
  let term := C a * X ^ s
  let scale : OrderedFieldExpr n := .mul (state.2.coefficientAt j) (.inv (q d))
  let state' := divideStep q d j state
  have hsn : s + d.val = j := Nat.sub_add_cancel hjd
  have hterm : term.natDegree ≤ s := by
    rw [show term = monomial s a from C_mul_X_pow_eq_monomial]
    exact natDegree_monomial_le _
  have htermq : (term * qP).natDegree ≤ j := by
    exact (natDegree_mul_le_of_le hterm hq.le).trans_eq hsn
  have hscale : scale.eval x = a := by
    change (state.2.coefficientAt j).eval x * ((q d).eval x)⁻¹ = rP.coeff j / qP.coeff d.val
    rw [coefficientAt_eval, ← q.coeff_polynomial x d, div_eq_mul_inv]
  have hadded : state'.1.polynomial x = uP + term := by
    apply polynomial_eq_of_coeff_eq _ _
      (natDegree_add_le_of_degree_le (state.1.natDegree_polynomial_le x)
        (hterm.trans ((Nat.sub_le j d.val).trans hj)))
    intro i
    change (if i.val = s then OrderedFieldExpr.add (state.1 i) scale else state.1 i).eval x =
      (uP + C a * X ^ s).coeff i.val
    rw [coeff_add, coeff_C_mul_X_pow]
    change _ = (state.1.polynomial x).coeff i.val + _
    rw [coeff_polynomial]
    by_cases hi : i.val = s
    · simp only [ite_eq_left hi, OrderedFieldExpr.eval, hscale]
    · simp only [ite_eq_right hi, add_zero]
  have hsub : state'.2.polynomial x = rP - term * qP := by
    apply polynomial_eq_of_coeff_eq _ _
      ((natDegree_sub_le _ _).trans
        (max_le (state.2.natDegree_polynomial_le x) (htermq.trans hj)))
    intro i
    change (if s ≤ i.val then OrderedFieldExpr.add (state.2 i)
        (.neg (.mul scale (q.coefficientAt (i.val - s)))) else state.2 i).eval x =
      (rP - (C a * X ^ s) * qP).coeff i.val
    rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    change _ = (state.2.polynomial x).coeff i.val - _
    rw [coeff_polynomial]
    by_cases hi : s ≤ i.val
    · rw [ite_eq_left hi, ite_eq_left hi]
      change (state.2 i).eval x + -(scale.eval x * (q.coefficientAt (i.val - s)).eval x) = _
      rw [hscale, coefficientAt_eval, sub_eq_add_neg]
    · simp only [ite_eq_right hi, mul_zero, sub_zero]
  have hcancel : (rP - term * qP).coeff j = 0 := by
    have hD : qP.coeff d.val ≠ 0 := by
      rw [← hq, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hq₀
    have hjs : s ≤ j := Nat.sub_le _ _
    have hd' : j - s = d.val := by omega
    rw [coeff_sub, show term = C a * X ^ s from rfl, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
      ite_eq_left hjs, hd']
    dsimp only [a]
    rw [div_mul_cancel₀ _ hD, sub_self]
  change qP * (state'.1.polynomial x) + state'.2.polynomial x = qP * uP + rP ∧
    (state'.2.polynomial x).degree < (j : ℕ)
  rw [hadded, hsub]
  refine ⟨by ring, (degree_lt_iff_coeff_zero _ _).mpr ?_⟩
  intro i hi
  rcases hi.eq_or_lt with rfl | hi
  · exact hcancel
  · rw [coeff_sub, (degree_lt_iff_coeff_zero _ _).mp hr i (Nat.succ_le_of_lt hi),
      coeff_eq_zero_of_natDegree_lt (htermq.trans_lt hi), sub_zero]

private theorem divideAtDegree_eval {K : Type*} [Field K] [LinearOrder K]
    (x : Fin n → K) (q : CoefficientProgram n D) (d : Fin (D + 1))
    (hq : (q.polynomial x).natDegree = d.val) (hq₀ : q.polynomial x ≠ 0)
    (rounds : ℕ) (hcap : rounds ≤ D + 1)
    (state : CoefficientProgram n D × CoefficientProgram n D)
    (hr : (state.2.polynomial x).degree < (rounds : ℕ)) :
    let state' := divideAtDegree q d rounds state
    (q.polynomial x) * (state'.1.polynomial x) + state'.2.polynomial x =
      (q.polynomial x) * (state.1.polynomial x) + state.2.polynomial x ∧
      (state'.2.polynomial x).degree < (q.polynomial x).degree := by
  have hqdeg : (q.polynomial x).degree = (d.val : WithBot ℕ) := by rw [degree_eq_natDegree hq₀, hq]
  induction rounds generalizing state with
  | zero =>
    exact ⟨rfl, hr.trans_le (hqdeg.symm ▸ WithBot.coe_le_coe.mpr (Nat.zero_le d.val))⟩
  | succ j ih =>
    by_cases h : d.val ≤ j
    · obtain ⟨heq, hdeg⟩ := divideStep_eval x q d j (by omega) h state hr hq hq₀
      obtain ⟨heq', hdeg'⟩ := ih (by omega) (divideStep q d j state) hdeg
      simpa only [divideAtDegree, ite_eq_left h] using And.intro (heq'.trans heq) hdeg'
    · have h' : (j + 1 : WithBot ℕ) ≤ (d.val : WithBot ℕ) := by
        exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge h)
      rw [divideAtDegree, ite_eq_right h]
      exact ⟨rfl, hr.trans_le (hqdeg.symm ▸ h')⟩

private def zeroProgram : CoefficientProgram n D := fun _ => .constant 0

private theorem polynomial_zeroProgram {K : Type*} [Field K] [LinearOrder K]
    (x : Fin n → K) : (zeroProgram (n := n) (D := D)).polynomial x = 0 := by
  simp [zeroProgram, polynomial, OrderedFieldExpr.eval]

private def divisionAt (p q : CoefficientProgram n D) (d : Fin (D + 1)) :
    CoefficientProgram n D × CoefficientProgram n D :=
  divideAtDegree q d (D + 1) (zeroProgram, p)

private theorem divisionAt_eval {K : Type*} [Field K] [LinearOrder K]
    (x : Fin n → K) (p q : CoefficientProgram n D) (d : Fin (D + 1))
    (hd : (q.polynomial x).natDegree = d.val) (hq : q.polynomial x ≠ 0) :
    ((divisionAt p q d).1.polynomial x, (divisionAt p q d).2.polynomial x) =
      (p.polynomial x / q.polynomial x, p.polynomial x % q.polynomial x) := by
  have hpdeg : (p.polynomial x).degree < (D + 1 : ℕ) :=
    (degree_lt_iff_coeff_zero _ _).mpr fun i hi =>
      coeff_eq_zero_of_natDegree_lt ((p.natDegree_polynomial_le x).trans_lt hi)
  obtain ⟨heq, hdeg⟩ := divideAtDegree_eval x q d hd hq (D + 1) le_rfl (zeroProgram, p) hpdeg
  change _ * (divisionAt p q d).1.polynomial x + (divisionAt p q d).2.polynomial x = _ at heq
  rw [polynomial_zeroProgram, mul_zero, zero_add] at heq
  let qP := q.polynomial x
  let pP := p.polynomial x
  let u := (divisionAt p q d).1.polynomial x
  let r := (divisionAt p q d).2.polynomial x
  change qP * u + r = pP at heq
  have hsub : qP ∣ pP - r := ⟨u, by rw [← heq, add_sub_cancel_right]⟩
  have hr : pP % qP = r :=
    (mod_eq_of_dvd_sub hsub).trans ((mod_eq_self_iff hq).mpr hdeg)
  have hu : pP / qP = u := by
    apply mul_left_cancel₀ hq
    apply add_right_cancel (b := r)
    calc
      qP * (pP / qP) + r = pP := by rw [← hr, add_comm]; exact EuclideanDomain.mod_add_div _ _
      _ = qP * u + r := heq.symm
  exact Prod.ext hu.symm hr.symm

/-- Long division is a finite field computation on its coefficient inputs. -/
def divide (p q : CoefficientProgram n D) : CoefficientProgram n D × CoefficientProgram n D :=
  (fun i => q.selectDegree (fun d => (divisionAt p q d).1 i) (.constant 0),
    fun i => q.selectDegree (fun d => (divisionAt p q d).2 i) (p i))

/-- The evaluated bounded program gives the Euclidean quotient and remainder. -/
theorem divide_eval {K : Type*} [Field K] [LinearOrder K]
    (p q : CoefficientProgram n D) (x : Fin n → K) :
    ((p.divide q).1.polynomial x, (p.divide q).2.polynomial x) =
      (p.polynomial x / q.polynomial x, p.polynomial x % q.polynomial x) := by
  by_cases hq : q.polynomial x = 0
  · rw [hq, EuclideanDomain.div_zero, EuclideanDomain.mod_zero]
    apply Prod.ext
    · apply polynomial_eq_of_coeff_eq _ _ (by simp)
      intro i
      exact (selectDegree_eval_zero _ _ _ _ hq).trans (by simp [OrderedFieldExpr.eval])
    · apply polynomial_eq_of_coeff_eq _ _ (p.natDegree_polynomial_le x)
      intro i
      exact (selectDegree_eval_zero _ _ _ _ hq).trans (p.coeff_polynomial x i).symm
  · let d : Fin (D + 1) :=
      ⟨(q.polynomial x).natDegree, Nat.lt_succ_of_le (q.natDegree_polynomial_le x)⟩
    rw [← divisionAt_eval x p q d rfl hq]
    apply Prod.ext
    · apply polynomial_eq_of_coeff_eq _ _ (natDegree_polynomial_le _ _)
      intro i
      exact (selectDegree_eval_ne_zero _ _ _ _ hq).trans (coeff_polynomial _ _ _).symm
    · apply polynomial_eq_of_coeff_eq _ _ (natDegree_polynomial_le _ _)
      intro i
      exact (selectDegree_eval_ne_zero _ _ _ _ hq).trans (coeff_polynomial _ _ _).symm

end CoefficientProgram

end PolynomialSystems
