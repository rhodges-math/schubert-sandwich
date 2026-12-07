import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatSum
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentProjectionBank

/-! # The moment direction is computed from the digits of a monomial address -/

namespace PolynomialSystems

/-- The low digit is the fixed univariate degree. The later ones weight the
moment-curve coordinate powers. -/
def momentProjectionExponent (n base address : ℕ) : ℕ :=
  ∑ i : Fin n, i.val * (address / base ^ (i.val + 1) % base)

/-- Inverting the linear exponent address extracts the corresponding radix digit. -/
theorem linearExponentAddresses_symm_apply {n base : ℕ} (hb : 1 < base)
    (address : Fin (base ^ (n + 1))) (i : Option (Fin n)) :
    ((linearExponentAddresses hb).symm address).val i =
      exponentAtAddress (n := n + 1) base address.val (liftCoordinateEquiv n i) := by
  change Finsupp.equivMapDomain (liftCoordinateEquiv n).symm
    (exponentAtAddress (n := n + 1) base address.val) i = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_symm]

/-- The moment projection exponent is the index-weighted sum of the decoded spatial exponents. -/
theorem momentProjectionExponent_eq {n base : ℕ} (hb : 1 < base)
    (address : Fin (base ^ (n + 1))) :
    let e := ((linearExponentAddresses hb).symm address).val
    (∑ i : Fin n, i.val * e (some i)) = momentProjectionExponent n base address.val := by
  intro e
  unfold momentProjectionExponent
  apply Finset.sum_congr rfl
  intro i _
  rw [show e (some i) = exponentAtAddress base address.val i.succ from
    linearExponentAddresses_symm_apply hb address (some i)]
  rfl

end PolynomialSystems

namespace RelativizedClasses.DirectoryNat

open Complexity Encodings PolynomialSystems

/-- Computing the exponent for the moment direction is polynomial time in
the compact address and the short dimension. -/
theorem momentProjectionExponent {n base address : List Bool → ℕ}
    (hn : UnaryFn n) (hb : DirectoryNat base) (ha : DirectoryNat address) :
    DirectoryNat (fun x => PolynomialSystems.momentProjectionExponent (n x) (base x)
      (address x)) := by
  let f (x : List Bool) (i : ℕ) :=
    if i < n x then i * (address x / base x ^ (i + 1) % base x) else 0
  let W := fun x => (address x).size + n x + 1
  let j := UnaryFn.index
  let id := ofUnary j
  have hW : UnaryFn W := (ha.size_unary.add hn).add (.const 1)
  have hF : DirectoryNat (fun x => f (pairFst x) (pairSnd x).length) :=
    .branch (id.lt ((ofUnary hn).comp pairFst_mem_FP))
      (id.mul (exponentDigit (hb.comp pairFst_mem_FP) (ha.comp pairFst_mem_FP) (j.add (.const 1))))
      (constant 0)
  have hFit (x : List Bool) (i : ℕ) : f x i < 2 ^ W x := by
    unfold f
    by_cases hi : i < n x
    · rw [ite_eq_left hi]
      have ha' : address x / base x ^ (i + 1) % base x ≤ 2 ^ (address x).size :=
        (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.size_le.mp le_rfl).le)
      have hi' : i ≤ 2 ^ n x := hi.le.trans Nat.lt_two_pow_self.le
      have hp := Nat.mul_le_mul hi' ha'
      rw [← pow_add, Nat.add_comm (n x)] at hp
      exact hp.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    · rw [ite_eq_right hi]
      exact Nat.two_pow_pos _
  refine (sumUnary hn hW hF hFit).congr fun x => ?_
  rw [PolynomialSystems.momentProjectionExponent, Fin.sum_univ_eq_sum_range
    (fun i : ℕ => i * (address x / base x ^ (i + 1) % base x)) (n x)]
  apply Finset.sum_congr rfl
  intro i hi
  exact ite_eq_left (Finset.mem_range.mp hi)

end RelativizedClasses.DirectoryNat
