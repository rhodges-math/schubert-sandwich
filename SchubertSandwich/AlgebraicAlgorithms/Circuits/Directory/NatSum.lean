import SchubertSandwich.AlgebraicAlgorithms.Algebra.ExponentAddressDirectory

/-! # Summing short-indexed compact directory quantities -/

namespace RelativizedClasses.DirectoryNat

open Complexity Encodings LinearProgramming

/-- An indexed sum stays polynomial time when its term count and all
binary widths have polynomial unary bounds. -/
theorem sumUnary {n B : List Bool → ℕ} {f : List Bool → ℕ → ℕ}
    (hn : UnaryFn n) (hB : UnaryFn B)
    (hf : DirectoryNat (fun z => f (pairFst z) (pairSnd z).length))
    (hfit : ∀ z i, f z i < 2 ^ B z) :
    DirectoryNat (fun z => ∑ i ∈ Finset.range (n z), f z i) := by
  let W := fun z => B z + n z + 2
  have hW : UnaryFn W := (hB.add hn).add (.const 2)
  have hIn : WordFn (fun z => W (pairFst z))
      (fun z => (f (pairFst z) (pairSnd z).length : ℤ)) := by
    have h := binaryValue_wordFn (hW.comp pairFst_mem_FP) hf (fun z => by
      rw [Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr (hfit (pairFst z) (pairSnd z).length)).trans (by
        unfold W
        omega))
    simpa only [Nat.fromBitsLE_bits] using h
  have hs := WordFn.sum hW hn (f := fun z i => (f z i : ℤ)) hIn
  have hRun : WordFn W (fun z => ((∑ i ∈ Finset.range (n z), f z i : ℕ) : ℤ)) :=
    hs.of_eq (fun _ => Nat.cast_sum .. |>.symm)
  have hWide (z : List Bool) :
      ∑ i ∈ Finset.range (n z), f z i ≤ 2 ^ (B z + n z) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range (n z), 2 ^ B z := Finset.sum_le_sum (fun i _ => (hfit z i).le)
      _ = n z * 2 ^ B z := by simp
      _ ≤ 2 ^ n z * 2 ^ B z := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = _ := by rw [← pow_add, Nat.add_comm]
  have hFits (z : List Bool) : Fits (W z) ((∑ i ∈ Finset.range (n z), f z i : ℕ) : ℤ) := by
    have hh : B z + n z < W z - 1 := by dsimp [W]; omega
    unfold Fits
    simp only [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (hWide z).trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hh)
  change (fun z => (∑ i ∈ Finset.range (n z), f z i).bits) ∈ FP
  simpa only [Int.toNat_natCast] using wordFn_toNat_bits_mem_FP hRun hFits

end RelativizedClasses.DirectoryNat
