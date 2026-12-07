import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Product.Reduction

/-! # Exact parallel rewiring for each multiplication round -/

namespace RelativizedClasses

/-- Layer at which the current balanced partial products occupy their prefixes. -/
def productRoundBoundary (q round : ℕ) : ℕ := 1 + round * ((carryAdderSchedule q).depth + 1)

/-- Append a complete balanced word sum to a bank of initialized registers. -/
abbrev balancedSumTail (q : ℕ) (seed : LayerSchedule)
    (hwidth : seed.width = 2 ^ q * (carryAdderSchedule q).width) : LayerSchedule :=
  seed.append (q * ((carryAdderSchedule q).depth + 1)) (2 ^ q)
    (by rw [hwidth]; exact Nat.le_mul_of_pos_right _ (by
      have h := (carryAdderSchedule q).literalCount_le
      change 2 * 2 ^ q ≤ (carryAdderSchedule q).width at h
      have hp := Nat.two_pow_pos q
      omega))
    (productReductionGate q)

/-- A reduction round starts after initialization and the preceding rounds. -/
def balancedSumBoundary (q depth round : ℕ) : ℕ :=
  depth + round * ((carryAdderSchedule q).depth + 1)

/-- Rewiring presents the left and right words of every block to its local adder. -/
theorem balancedSumTail_rewire {q r : ℕ} (hr : r < q) (seed : LayerSchedule)
    (hwidth : seed.width = 2 ^ q * (carryAdderSchedule q).width)
    (input : Fin seed.literalCount → Bool)
    (values : Fin (2 ^ q) → ZMod (2 ^ (2 ^ q)))
    (hvalues : ∀ (b i : Fin (2 ^ q)), (balancedSumTail q seed hwidth).contents input
      (balancedSumBoundary q seed.depth r)
      (b.val * (carryAdderSchedule q).width + i.val) = modularBit (values b) i) :
    let A := carryAdderSchedule q
    let args := fun b => carryInputs (modularBit (values (productLeftBlock b)))
      (modularBit (values (productRightBlock b)))
    (balancedSumTail q seed hwidth).contents input (balancedSumBoundary q seed.depth r + 1) =
      (A.replicate (2 ^ q)).contents (A.packBlocks args) 0 := by
  let S := balancedSumTail q seed hwidth
  let A := carryAdderSchedule q
  let n := 2 ^ q
  let period := A.depth + 1
  let args := fun (b : Fin n) => carryInputs (modularBit (values (productLeftBlock b)))
    (modularBit (values (productRightBlock b)))
  change S.contents input (balancedSumBoundary q seed.depth r + 1) = (A.replicate n).contents
    (A.packBlocks args) 0
  have hperiod : 0 < period := Nat.zero_lt_succ _
  have hround : r * period < q * period := Nat.mul_lt_mul_of_pos_right hr hperiod
  funext wire
  by_cases hw : wire < n * A.width
  · have hw' : wire < seed.width := by rwa [hwidth]
    have hnext := seed.contents_append_next (q * period) n S.resultCount_le
      (productReductionGate q) input hround hw'
    change S.contents input (balancedSumBoundary q seed.depth r + 1) wire = _ at hnext
    rw [hnext]
    have hgate : productReductionGate q (r * period) wire = productRewireGate q wire := by
      simp [productReductionGate, period, A]
    rw [hgate, LayerSchedule.contents, dite_eq_left hw]
    have hwidth : 0 < A.width := ((Nat.pow_pos (by decide : 0 < 2) : 0 < n).trans_le
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans_le A.literalCount_le
    let b : Fin n := ⟨wire / A.width, (Nat.div_lt_iff_lt_mul hwidth).mpr hw⟩
    let k := wire % A.width
    change (if k < n then AddressedGate.copy ((2 * b.val) % n * A.width + k)
        else if k < 2 * n then .copy ((2 * b.val + 1) % n * A.width + (k - n)) else .constant
          false).eval
      (S.contents input (balancedSumBoundary q seed.depth r)) = _
    change _ = if h : k < A.literalCount then args b ⟨k, h⟩ else false
    by_cases hk : k < n
    · have hk₂ : k < A.literalCount := by change k < 2 * n; omega
      rw [ite_eq_left hk, dite_eq_left hk₂, AddressedGate.eval]
      have he : args b ⟨k, hk₂⟩ = modularBit (values (productLeftBlock b)) ⟨k, hk⟩ := by
        simp only [args, carryInputs, dite_eq_left (show k < 2 ^ q from hk)]
      rw [he]
      exact hvalues (productLeftBlock b) ⟨k, hk⟩
    · rw [ite_eq_right hk]
      by_cases hk₂ : k < 2 * n
      · have hkk : k - n < n := by omega
        rw [ite_eq_left hk₂, dite_eq_left (show k < A.literalCount from hk₂), AddressedGate.eval]
        have he : args b ⟨k, hk₂⟩ = modularBit (values (productRightBlock b)) ⟨k - n, hkk⟩ := by
          simp only [args, carryInputs, dite_eq_right (show ¬ k < 2 ^ q from hk), n]
        rw [he]
        exact hvalues (productRightBlock b) ⟨k - n, hkk⟩
      · rw [ite_eq_right hk₂, dite_eq_right (show ¬ k < A.literalCount from hk₂)]
        rfl
  · have hs : ¬ wire < S.width := by change ¬ wire < seed.width; rwa [hwidth]
    simp [LayerSchedule.contents, hs, hw]

end RelativizedClasses
