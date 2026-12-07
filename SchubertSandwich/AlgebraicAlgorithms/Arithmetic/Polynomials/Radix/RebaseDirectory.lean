import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatSum
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Shift

/-! # Readdressing coefficient arrays with a different monomial radix -/

namespace PolynomialSystems

/-- Interpret the same bounded exponent digits in another radix. -/
def rebaseExponentAddress (n origin destination address : ℕ) : ℕ :=
  ∑ i : Fin n, (address / origin ^ i.val % origin) * destination ^ i.val

/-- Rebasing decodes the original digit vector and re-encodes it in the destination radix. -/
theorem rebaseExponentAddress_eq (n origin destination address : ℕ) :
    rebaseExponentAddress n origin destination address =
      radixExponent destination (exponentAtAddress (n := n) origin address) := by
  rw [radixExponent_eq_sum]
  exact (Finsupp.sum_fintype (exponentAtAddress (n := n) origin address)
    (fun (i : Fin n) k => k * destination ^ i.val) (fun _ => Nat.zero_mul _)).symm

end PolynomialSystems

namespace RelativizedClasses.DirectoryNat

open Complexity Encodings PolynomialSystems

/-- Short coordinate indices suffice to translate an entire monomial address. -/
theorem rebaseExponentAddress {n origin destination address : List Bool → ℕ}
    (hn : UnaryFn n) (ho : DirectoryNat origin) (hd : DirectoryNat destination)
    (ha : DirectoryNat address) :
    DirectoryNat (fun z => PolynomialSystems.rebaseExponentAddress
      (n z) (origin z) (destination z) (address z)) := by
  let term (z : List Bool) (i : ℕ) :=
    if i < n z then (address z / origin z ^ i % origin z) * destination z ^ i else 0
  let W := fun z => (address z).size + (destination z).size * n z + 1
  have hW : UnaryFn W := (ha.size_unary.add (hd.size_unary.mul hn)).add (.const 1)
  let i := UnaryFn.index
  let idx := DirectoryNat.ofUnary i
  have hTerm : DirectoryNat (fun z => term (pairFst z) (pairSnd z).length) :=
    .branch (idx.lt ((ofUnary hn).comp pairFst_mem_FP))
      ((exponentDigit (ho.comp pairFst_mem_FP) (ha.comp pairFst_mem_FP) i).mul
        ((hd.comp pairFst_mem_FP).powUnary i)) (constant 0)
  have hFit (z : List Bool) (i : ℕ) : term z i < 2 ^ W z := by
    unfold term
    by_cases hi : i < n z
    · rw [ite_eq_left hi]
      have hD : destination z ^ i ≤ 2 ^ ((destination z).size * n z) := by
        calc
          _ ≤ (2 ^ (destination z).size) ^ i :=
            Nat.pow_le_pow_left (Nat.size_le.mp le_rfl).le _
          _ = 2 ^ ((destination z).size * i) := by rw [pow_mul]
          _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hi.le)
      have ha' : address z / origin z ^ i % origin z ≤ 2 ^ (address z).size :=
        (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.size_le.mp le_rfl).le)
      have h := Nat.mul_le_mul ha' hD
      rw [← pow_add] at h
      exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    · rw [ite_eq_right hi]
      exact Nat.two_pow_pos _
  refine (sumUnary hn hW hTerm hFit).congr fun z => ?_
  rw [PolynomialSystems.rebaseExponentAddress, Fin.sum_univ_eq_sum_range
    (fun i : ℕ => (address z / origin z ^ i % origin z) * destination z ^ i) (n z)]
  apply Finset.sum_congr rfl
  intro i hi
  exact ite_eq_left (Finset.mem_range.mp hi)

end RelativizedClasses.DirectoryNat
