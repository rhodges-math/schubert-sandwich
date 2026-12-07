import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Product.RoundWiring
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Product.RoundValue

/-! # Correctness of the layered fixed-width multiplier -/

namespace RelativizedClasses

/-- Each round adds the two words selected for every block. -/
theorem balancedSumTail_round {q r : ℕ} (hr : r < q) (seed : LayerSchedule)
    (hwidth : seed.width = 2 ^ q * (carryAdderSchedule q).width)
    (input : Fin seed.literalCount → Bool)
    (values : Fin (2 ^ q) → ZMod (2 ^ (2 ^ q)))
    (hvalues : ∀ (b i : Fin (2 ^ q)), (balancedSumTail q seed hwidth).contents input
      (balancedSumBoundary q seed.depth r)
      (b.val * (carryAdderSchedule q).width + i.val) = modularBit (values b) i)
    (b i : Fin (2 ^ q)) :
    (balancedSumTail q seed hwidth).contents input (balancedSumBoundary q seed.depth (r + 1))
      (b.val * (carryAdderSchedule q).width + i.val) =
        modularBit (values (productLeftBlock b) + values (productRightBlock b)) i := by
  let A := carryAdderSchedule q
  let n := 2 ^ q
  let P := A.depth + 1
  let B := A.replicate n
  let S := balancedSumTail q seed hwidth
  let u := fun b => modularBit (values (productLeftBlock b))
  let v := fun b => modularBit (values (productRightBlock b))
  let args := fun b => carryInputs (u b) (v b)
  let start := balancedSumBoundary q seed.depth r + 1
  have hstep : start + B.depth = balancedSumBoundary q seed.depth (r + 1) := by
    change seed.depth + r * P + 1 + A.depth = seed.depth + (r + 1) * P
    rw [Nat.add_mul, Nat.one_mul]
    dsimp only [P]
    omega
  have hdepth : start + B.depth ≤ S.depth := by
    rw [hstep]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr)) _
  have hgates (step : ℕ) (hs : step < B.depth) (wire : ℕ) :
      S.gate (start + step) wire = B.gate step wire := by
    have hst : start + step = seed.depth + (r * P + (1 + step)) := by
      change seed.depth + r * P + 1 + step = _
      omega
    have hs' : 1 + step < P := by
      change step < A.depth at hs
      change 1 + step < A.depth + 1
      omega
    have hmod : (r * P + (1 + step)) % P = 1 + step := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs']
    rw [hst]
    change (if seed.depth + (r * P + (1 + step)) < seed.depth then _
      else productReductionGate q (seed.depth + (r * P + (1 + step)) - seed.depth) wire) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    change (if (r * P + (1 + step)) % P = 0 then productRewireGate q wire
      else B.gate ((r * P + (1 + step)) % P - 1) wire) = _
    rw [hmod, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have hrepack : S.contents input start = B.contents (A.packBlocks args) 0 :=
    balancedSumTail_rewire hr seed hwidth input values hvalues
  have hrun := S.contents_subschedule B input (A.packBlocks args) start hwidth hdepth hgates hrepack
    B.depth le_rfl
  change S.contents input (balancedSumBoundary q seed.depth (r + 1)) (b.val * A.width + i.val) = _
  rw [← hstep, hrun]
  have hi : i.val < A.width := i.isLt.trans_le ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    A.literalCount_le)
  have hb := A.replicate_contents args A.depth b ⟨i.val, hi⟩
  rw [hb, ← LayerSchedule.eval_eq_contents A (args b) i]
  exact carryAdder_modularBit _ _ i

private theorem product_boundary_correct {q : ℕ} (x y : ZMod (2 ^ (2 ^ q))) (r : ℕ) (hr : r ≤ q)
    (b i : Fin (2 ^ q)) :
    (productSchedule q).contents (carryInputs (modularBit x) (modularBit y))
      (productRoundBoundary q r)
      (b.val * (carryAdderSchedule q).width + i.val) = modularBit (wordProductLevel x y r b) i := by
  induction r generalizing b i with
  | zero =>
    simp only [productRoundBoundary, Nat.zero_mul, Nat.add_zero, wordProductLevel]
    rw [LayerSchedule.contents_append_initial _ _ _ _ _ _ 1 le_rfl]
    exact productSeedSchedule_bit x y b i
  | succ r ih =>
    exact balancedSumTail_round (Nat.lt_of_succ_le hr) (productSeedSchedule q) rfl _
      (wordProductLevel x y r)
      (ih (Nat.le_of_succ_le hr)) b i

/-- The layered multiplier returns the exact product modulo the word base. -/
theorem productSchedule_eval {q : ℕ} (x y : ZMod (2 ^ (2 ^ q))) (i : Fin (2 ^ q)) :
    (productSchedule q).circuit.eval (carryInputs (modularBit x) (modularBit y)) i =
      modularBit (x * y) i := by
  rw [LayerSchedule.eval_eq_contents]
  have h := product_boundary_correct x y q le_rfl (0 : Fin (2 ^ q)) i
  rw [wordProductLevel_final] at h
  change (productSchedule q).contents _ (productRoundBoundary q q) i.val = _
  simpa only [Fin.val_zero, zero_mul, zero_add] using h

end RelativizedClasses
