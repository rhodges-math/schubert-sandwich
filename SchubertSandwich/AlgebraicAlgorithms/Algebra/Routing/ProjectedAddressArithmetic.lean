import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.LiftCoefficientAddresses
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentProjectionSchedule

/-! # Radix arithmetic for the three nested coefficient selections -/

namespace PolynomialSystems

variable {n : ℕ}

/-- Weights in the order used by the linear-form address bank. -/
def linearRadixWeight (base : ℕ) (e : Option (Fin n) →₀ ℕ) : ℕ :=
  ∑ i : Fin (n + 1), e ((liftCoordinateEquiv n).symm i) * base ^ i.val

private theorem linearRadixWeight_eq (base : ℕ) (e : Option (Fin n) →₀ ℕ) :
    linearRadixWeight base e = e none + base * ∑ i : Fin n, e (some i) * base ^ i.val := by
  unfold linearRadixWeight
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  have h0 : (liftCoordinateEquiv n).symm 0 = none := rfl
  rw [h0, Fin.val_zero, pow_zero, Nat.mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi : (liftCoordinateEquiv n).symm i.succ = some i := rfl
  rw [hi, Fin.val_succ, pow_succ']
  ac_rfl

/-- Inserting the extra coordinate preserves the lowest digit and shifts
only the retained tail. -/
theorem insertLiftExponent_radixWeight {base : ℕ} (hb : 0 < base) (ell : ℕ)
    (e : Option (Fin n) →₀ ℕ) (h0 : e none < base) :
    linearRadixWeight base (insertLiftExponent ell e) =
      linearRadixWeight base e % base + base * (ell + base * (linearRadixWeight base e /
        base)) := by
  let T := ∑ i : Fin n, e (some i) * base ^ i.val
  have hm : linearRadixWeight base e % base = e none := by
    rw [linearRadixWeight_eq, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
  have hd : linearRadixWeight base e / base = T := by
    rw [linearRadixWeight_eq, Nat.add_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt h0, Nat.add_zero]
  rw [hm, hd, linearRadixWeight_eq]
  have hHead : insertLiftExponent ell e none = e none :=
    insertLiftExponent_retained ell e none
  rw [hHead]
  congr 1
  apply congrArg (fun a => base * a)
  rw [Fin.sum_univ_succ]
  simp only [insertLiftExponent_extra, Fin.val_zero, pow_zero, Nat.mul_one]
  congr 1
  dsimp only [T]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hTail : insertLiftExponent ell e (some i.succ) = e (some i) :=
    insertLiftExponent_retained ell e (some i)
  rw [hTail, Fin.val_succ, pow_succ']
  ac_rfl

/-- The output register index splits into its distinguished coordinate and
the unchanged base-coordinate address. -/
theorem radixExponent_cons_div {b base j : ℕ} (hb : 0 < base) (hj : j < base)
    (u : Fin b →₀ ℕ) :
    radixExponent base (u.cons j) / base = radixExponent base u := by
  rw [radixExponent_cons, Nat.add_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hj, Nat.add_zero]

/-- Reducing a radix address modulo its base recovers the prepended digit. -/
theorem radixExponent_cons_mod {b base j : ℕ} (hj : j < base) (u : Fin b →₀ ℕ) :
    radixExponent base (u.cons j) % base = j := by
  rw [radixExponent_cons, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems

/-- The routed word selects exactly the inserted lift digit and the two
deformation digits of the nested coefficient. -/
theorem projectedResultantCoefficientAddress_eq {n b base k : ℕ} (hb : 0 < base) (hk : k < base)
    (outer inner lift : ℕ) (e : Option (Fin n) →₀ ℕ) (he : e none < base) (u : Fin b →₀ ℕ) :
    projectedResultantCoefficientAddress n base outer inner lift
      (radixExponent base (u.cons k)) (linearRadixWeight base e) =
      radixExponent base (resultantFlatExponent (insertLiftExponent lift e) outer inner u) := by
  rw [projectedResultantCoefficientAddress, radixExponent_cons_div hb hk,
    resultantFlatExponent_address]
  change _ = linearRadixWeight base (insertLiftExponent lift e) +
    base ^ (n + 1 + 1) * (outer + base * (inner + base * radixExponent base u))
  rw [insertLiftExponent_radixWeight hb lift e he]

end RelativizedClasses
