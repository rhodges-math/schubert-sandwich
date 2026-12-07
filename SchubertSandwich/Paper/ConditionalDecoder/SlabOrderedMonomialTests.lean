import SchubertSandwich.PolynomialSystems.DecoderEncoding.RadixThreeMonomials
import SchubertSandwich.Paper.ConditionalDecoder.OrderedSlabInputPlan

/-! # Identify only the linear and quadratic slots in the compact literal reader -/

namespace Sandwich

open PolynomialSystems

variable {ι : Type*} [Fintype ι] {d free : ℕ} (p : TargetRationalProgram ι)

local notation "K" => Fintype.card (TargetSlabWires (d := d) p)

private theorem single_small {k : ℕ} (i : Fin k) (j : Fin k) :
    (Finsupp.single i 1 : Fin k →₀ ℕ) j ≤ 1 := by
  by_cases h : i = j
  · simp [h]
  · have hn : j ≠ i := fun he => h he.symm
    rw [Finsupp.single_eq_of_ne hn]
    exact Nat.zero_le _

/-- The ordered exponent vector is constant exactly at binary address zero. -/
theorem slabOrderedMonomial_eq_zero (wire : ι ≃ Fin free) {slot : ℕ} (h : slot < 3 ^ (K + 1)) :
    slabOrderedMonomial (d := d) p wire slot = 0 ↔ slot = 0 := by
  rw [slabOrderedMonomial, Equiv.symm_apply_eq]
  have hzero : Finsupp.equivCongrLeft (slabReindexWires (d := d) p wire) (0 : Fin (K + 1) →₀ ℕ)
    = 0 := by
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain]
  rw [hzero, qeDenseMonomial_zero_iff _ _ h]

/-- Inspect a linear slot by comparing its address to one ternary power. -/
theorem slabOrderedMonomial_eq_linear (wire : ι ≃ Fin free) {slot : ℕ} (h : slot < 3 ^ (K + 1))
    (i : Fin (K + 1)) :
    slabOrderedMonomial p wire slot = Finsupp.single i 1 ↔
      slot = 3 ^ (slabReindexWires (d := d) p wire i).val := by
  rw [slabOrderedMonomial, Equiv.symm_apply_eq, Finsupp.equivCongrLeft_apply,
    Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_single,
    qeDenseMonomial_eq_iff h _ (fun j => (single_small _ j).trans_lt (by decide)),
    ternaryMonomialIndex_linear]

/-- Inspect a quadratic slot by comparing its address to the sum of two ternary powers. -/
theorem slabOrderedMonomial_eq_quadratic (wire : ι ≃ Fin free) {slot : ℕ}
    (h : slot < 3 ^ (K + 1)) (i j : Fin (K + 1)) :
    slabOrderedMonomial p wire slot = Finsupp.single i 1 + Finsupp.single j 1 ↔
      slot = 3 ^ (slabReindexWires (d := d) p wire i).val + 3 ^ (slabReindexWires (d :=
        d) p wire j).val := by
  rw [slabOrderedMonomial, Equiv.symm_apply_eq, Finsupp.equivCongrLeft_apply,
    Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, qeDenseMonomial_eq_iff h, ternaryMonomialIndex_quadratic]
  intro n
  have hi := single_small (slabReindexWires (d := d) p wire i) n
  have hj := single_small (slabReindexWires (d := d) p wire j) n
  rw [Finsupp.add_apply]
  omega

/-- A linear coefficient can be read from its radix-three address. -/
theorem linearWireCoefficient_address (free : ι ≃ Fin f) {slot : ℕ}
    (h : slot < 3 ^ (K + 1)) (w : Fin (K + 1)) :
    linearWireCoefficient (slabOrderedMonomial p free slot) w =
      ((decide (slot = 3 ^ (slabReindexWires (d := d) p free w).val)).toNat : ℤ) := by
  unfold linearWireCoefficient
  simp only [eq_comm (a := (Finsupp.single w 1 : Fin (K + 1) →₀ ℕ)),
    slabOrderedMonomial_eq_linear p free h]
  split <;> rename_i he <;> simp [he]

/-- A quadratic coefficient can be read from its radix-three address. -/
theorem quadraticWireCoefficient_address (free : ι ≃ Fin f) {slot : ℕ}
    (h : slot < 3 ^ (K + 1)) (w z : Fin (K + 1)) :
    quadraticWireCoefficient (slabOrderedMonomial p free slot) w z =
      ((decide (slot = 3 ^ (slabReindexWires (d := d) p free w).val +
        3 ^ (slabReindexWires (d := d) p free z).val)).toNat : ℤ) := by
  unfold quadraticWireCoefficient
  simp only [eq_comm (a := (Finsupp.single w 1 + Finsupp.single z 1 : Fin (K + 1) →₀ ℕ)),
    slabOrderedMonomial_eq_quadratic p free h]
  split <;> rename_i he <;> simp [he]

end Sandwich
