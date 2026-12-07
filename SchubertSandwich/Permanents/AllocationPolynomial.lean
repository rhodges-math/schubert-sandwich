import SchubertSandwich.Permanents.AllocationSlots
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Allocation counts as coefficients

Each labelled job contributes the sum of the variables of its allowed sites. Multiplying these
factors records assignments, and the coefficient of a capacity monomial counts allocations.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

variable {J S : Type*} [Fintype J] [Fintype S]

/-- The generating polynomial with one allowed-site sum for each labelled job. -/
def allocationPolynomial (allowed : J → S → Prop) : MvPolynomial S ℤ :=
  ∏ job, ∑ site, if allowed job site then MvPolynomial.X site else 0

/-- The monomial exponent vector records the number of jobs assigned to each site. -/
def assignmentExponent (assignment : J → S) : S →₀ ℕ :=
  ∑ job, Finsupp.single (assignment job) 1

/-- The finite exponent vector of the prescribed capacities. -/
def capacityExponent (capacity : S → ℕ) : S →₀ ℕ := Finsupp.equivFunOnFinite.symm capacity

omit [Fintype S] in
/-- Evaluating an assignment's exponent gives the cardinality of that site's job fibre. -/
theorem assignmentExponent_apply (assignment : J → S) (site : S) :
    assignmentExponent assignment site = Nat.card {job // assignment job = site} := by
  rw [assignmentExponent, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  rfl

/-- Matching the capacity monomial means exactly filling every site. -/
theorem assignmentExponent_eq_capacity (assignment : J → S) (capacity : S → ℕ) :
    assignmentExponent assignment = capacityExponent capacity ↔
      ∀ site, Nat.card {job // assignment job = site} = capacity site := by
  constructor
  · intro h site
    have hsite := congrArg (fun exponent => exponent site) h
    simpa only [assignmentExponent_apply, capacityExponent,
      Finsupp.coe_equivFunOnFinite_symm] using hsite
  · intro h
    ext site
    rw [assignmentExponent_apply, h site]
    rfl

omit [Fintype S] in
private theorem allocationProduct (allowed : J → S → Prop) (assignment : J → S) :
    (∏ job, if allowed job (assignment job) then
      (MvPolynomial.X (assignment job) : MvPolynomial S ℤ) else 0) =
        if ∀ job, allowed job (assignment job) then
          MvPolynomial.monomial (assignmentExponent assignment) 1 else 0 := by
  by_cases h : ∀ job, allowed job (assignment job)
  · rw [ite_eq_left h]
    simp only [h, ↓reduceIte]
    simp only [assignmentExponent, MvPolynomial.monomial_sum_one, MvPolynomial.X]
  · simp only [h, ↓reduceIte]
    obtain ⟨job, hjob⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ job) (by simp only [hjob, ↓reduceIte])

/-- Expanding the job factors enumerates precisely the allowed assignments and their monomials. -/
theorem allocationPolynomial_eq_sum (allowed : J → S → Prop) :
    allocationPolynomial allowed = ∑ assignment : J → S,
      if ∀ job, allowed job (assignment job) then
        MvPolynomial.monomial (assignmentExponent assignment) 1 else 0 := by
  unfold allocationPolynomial
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  exact allocationProduct allowed assignment

/-- The coefficient of the prescribed capacity monomial is the exact allocation count. -/
theorem allocationPolynomial_coeff (allowed : J → S → Prop) (capacity : S → ℕ) :
    (allocationPolynomial allowed).coeff (capacityExponent capacity) =
      (Nat.card (CapacityAllocation allowed capacity) : ℤ) := by
  rw [allocationPolynomial_eq_sum, MvPolynomial.coeff_sum]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro assignment _
  by_cases h : ∀ job, allowed job (assignment job)
  · rw [ite_eq_left h]
    have hfilled := assignmentExponent_eq_capacity assignment capacity
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hfilled
    rw [MvPolynomial.coeff_monomial]
    exact if_congr (hfilled.trans ⟨fun hsite => ⟨h, hsite⟩, fun hboth => hboth.2⟩) rfl rfl
  · rw [ite_eq_right h]
    have hfalse : ¬((∀ job, allowed job (assignment job)) ∧
        ∀ site, (Finset.univ.filter fun job => assignment job = site).card = capacity site) :=
      fun hboth => h hboth.1
    rw [ite_eq_right hfalse]
    rfl

end Permanents
