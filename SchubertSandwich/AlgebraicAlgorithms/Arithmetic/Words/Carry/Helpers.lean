import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.BitSourcePair

/-! # Small reading lemmas for concatenated bit sources -/

namespace RelativizedClasses

/-- At depth zero the bit source returns the addressed input bit. -/
theorem bitSource_read {w : ℕ} (input : Fin w → Bool) (k : ℕ) (hk : k < w) :
    (bitSource w).contents input 0 k = input ⟨k, hk⟩ :=
  bitSource_contents input ⟨k, hk⟩

/-- The initial part of the carried input keeps the source bits. -/
theorem bitSource_carryInputs_lt {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool)
    (i : Fin ((bitSource a).width + b)) (h : i.val < a) :
    (bitSource a).carryInputs x y i = x ⟨i.val, h⟩ := by
  unfold LayerSchedule.carryInputs
  rw [dite_eq_left (show i.val < (bitSource a).width from h)]
  exact bitSource_read x i.val h

/-- The carried bits follow the source bits in the input word. -/
theorem bitSource_carryInputs_ge {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool)
    (i : Fin ((bitSource a).width + b)) (h : ¬ i.val < a) :
    (bitSource a).carryInputs x y i = y ⟨i.val - a, by
      have hi := i.isLt
      change i.val < a + b at hi
      omega⟩ := by
  unfold LayerSchedule.carryInputs
  rw [dite_eq_right (show ¬ i.val < (bitSource a).width from h)]

/-- Re-associate two concatenations of bit sources. -/
theorem carryInputs_assoc {a b c : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) (z : Fin c → Bool)
    (yz : Fin (b + c) → Bool) (hyz : ∀ k : Fin (b + c), yz k = (bitSource b).carryInputs y z k)
    (i : Fin (a + (b + c))) (i' : Fin (a + b + c)) (hi : i.val = i'.val) :
    (bitSource a).carryInputs x yz i =
      (bitSource (a + b)).carryInputs ((bitSource a).carryInputs x y) z i' := by
  have h1 := i.isLt
  by_cases ha : i.val < a
  · rw [bitSource_carryInputs_lt x yz i ha, bitSource_carryInputs_lt _ z i' (by omega),
      bitSource_carryInputs_lt x y ⟨i'.val, by change i'.val < a + b; omega⟩
        (by change i'.val < a; omega)]
    congr 1
    exact Fin.ext hi
  · rw [bitSource_carryInputs_ge x yz i ha, hyz]
    by_cases hb : i.val - a < b
    · rw [bitSource_carryInputs_lt y z _ hb, bitSource_carryInputs_lt _ z i' (by omega),
        bitSource_carryInputs_ge x y ⟨i'.val, by change i'.val < a + b; omega⟩
          (by change ¬ i'.val < a; omega)]
      congr 1
      exact Fin.ext (by change i.val - a = i'.val - a; omega)
    · rw [bitSource_carryInputs_ge y z _ hb, bitSource_carryInputs_ge _ z i' (by omega)]
      congr 1
      exact Fin.ext (by change i.val - a - b = i'.val - (a + b); omega)

end RelativizedClasses
