import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.WordOperations

/-! # Execution of a balanced bank of binary operations -/

namespace RelativizedClasses

/-- Each round combines the two selected words independently in each block. -/
theorem balancedBitTail_round {A : Type*} {bits t r : ℕ} (hr : r < t) (hbits : 0 < bits)
    (s seed : LayerSchedule) (hlit : s.literalCount = 2 * bits) (hresult : s.resultCount = bits)
    (hwidth : seed.width = 2 ^ t * s.width) (input : Fin seed.literalCount → Bool)
    (encode : A → Fin bits → Bool) (operation : A → A → A)
    (heval : ∀ x y (i : Fin (bits)),
      s.circuit.eval (binaryBitInputs hlit (encode x) (encode y)) (Fin.cast hresult.symm i) =
        encode (operation x y) i)
    (values : Fin (2 ^ t) → A)
    (hvalues : ∀ (b : Fin (2 ^ t)) (i : Fin (bits)),
      (balancedBitTail bits t s seed hresult hwidth).contents input
        (seed.depth + r * (s.depth + 1)) (b.val * s.width + i.val) = encode (values b) i)
    (b : Fin (2 ^ t)) (i : Fin (bits)) :
    (balancedBitTail bits t s seed hresult hwidth).contents input
      (seed.depth + (r + 1) * (s.depth + 1)) (b.val * s.width + i.val) =
      encode (operation (values (productLeftBlock b)) (values (productRightBlock b))) i := by
  let n := 2 ^ t
  let P := s.depth + 1
  let B := s.replicate n
  let S := balancedBitTail bits t s seed hresult hwidth
  let args := fun b => binaryBitInputs hlit (encode (values (productLeftBlock b)))
    (encode (values (productRightBlock b)))
  let start := seed.depth + r * P + 1
  have hstep : start + B.depth = seed.depth + (r + 1) * P := by
    change seed.depth + r * P + 1 + s.depth = seed.depth + (r + 1) * P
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
      change step < s.depth at hs
      change 1 + step < s.depth + 1
      omega
    have hmod : (r * P + (1 + step)) % P = 1 + step := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs']
    rw [hst]
    change (if seed.depth + (r * P + (1 + step)) < seed.depth then _
      else balancedWordGate (bits) n s (seed.depth + (r * P + (1 + step)) - seed.depth) wire) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    change (if (r * P + (1 + step)) % P = 0 then balancedWordRewireGate (bits) n s.width wire
      else B.gate ((r * P + (1 + step)) % P - 1) wire) = _
    rw [hmod, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have hrepack : S.contents input start = B.contents (s.packBlocks args) 0 :=
    balancedBitTail_rewire hr hbits s seed hlit hresult hwidth input (fun b => encode
      (values b)) hvalues
  have hrun := S.contents_subschedule B input (s.packBlocks args) start hwidth hdepth hgates hrepack
    B.depth le_rfl
  change S.contents input (seed.depth + (r + 1) * P) (b.val * s.width + i.val) = _
  rw [← hstep, hrun]
  have hi : i.val < s.width := i.isLt.trans_le (hresult ▸ s.resultCount_le)
  rw [s.replicate_contents args s.depth b ⟨i.val, hi⟩]
  have he := s.eval_eq_contents (args b) (Fin.cast hresult.symm i)
  exact he.symm.trans (heval _ _ i)

/-- The round theorem for binary representations of modular words. -/
theorem balancedWordTail_round {q t r : ℕ} (hr : r < t)
    (s seed : LayerSchedule) (hlit : s.literalCount = 2 * 2 ^ q) (hresult : s.resultCount = 2 ^ q)
    (hwidth : seed.width = 2 ^ t * s.width) (input : Fin seed.literalCount → Bool)
    (operation : ZMod (2 ^ (2 ^ q)) → ZMod (2 ^ (2 ^ q)) → ZMod (2 ^ (2 ^ q)))
    (heval : ∀ x y (i : Fin (2 ^ q)),
      s.circuit.eval (binaryWordInputs hlit x y) (Fin.cast hresult.symm i) =
        modularBit (operation x y) i)
    (values : Fin (2 ^ t) → ZMod (2 ^ (2 ^ q)))
    (hvalues : ∀ (b : Fin (2 ^ t)) (i : Fin (2 ^ q)),
      (balancedWordTail q t s seed hresult hwidth).contents input
        (seed.depth + r * (s.depth + 1)) (b.val * s.width + i.val) = modularBit (values b) i)
    (b : Fin (2 ^ t)) (i : Fin (2 ^ q)) :
    (balancedWordTail q t s seed hresult hwidth).contents input
      (seed.depth + (r + 1) * (s.depth + 1)) (b.val * s.width + i.val) =
      modularBit (operation (values (productLeftBlock b)) (values (productRightBlock b))) i :=
  balancedBitTail_round hr (Nat.two_pow_pos q) s seed hlit hresult hwidth input modularBit operation
    heval values hvalues b i

end RelativizedClasses
