import SchubertSandwich.Paper.SignedCoefficientTraceLocal

/-! # Canonical rows of a divided-difference witness -/

namespace Sandwich

open Encodings

/-- The natural value in a trace row, with a zero choice after the final step. -/
def dividedRowEntry {n len : ℕ} (choices : Fin len → Fin (2 * n + 1))
    (trace : Fin (len + 1) → DividedPathState n) (row : Fin (len + 1))
    (col : Fin (n + 2)) : ℕ :=
  if h₀ : col.val = 0 then if hr : row.val < len then (choices ⟨row.val, hr⟩).val else 0
  else if h₁ : col.val = 1 then (trace row).1.toNat
  else (trace row).2 ⟨col.val - 2, by have := col.isLt; omega⟩

/-- Canonically serialize all branch choices and checkpoints in one phase. -/
def encodeDividedPhase {n len : ℕ} (choices : Fin len → Fin (2 * n + 1))
    (trace : Fin (len + 1) → DividedPathState n) : List Bool :=
  fixedFieldsBits (sortingWidth n) (dividedPhaseFields n len) fun i =>
    let rc := finProdFinEquiv.symm i
    ⟨dividedRowEntry choices trace rc.1 rc.2 % 2 ^ sortingWidth n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- A serialized trace has its prescribed phase size. -/
theorem encodeDividedPhase_length {n len : ℕ} (choices : Fin len → Fin (2 * n + 1))
    (trace : Fin (len + 1) → DividedPathState n) :
    (encodeDividedPhase choices trace).length = dividedPhaseBits n len :=
  length_fixedFieldsBits _ _ _

private theorem dividedRowEntry_lt {n len : ℕ} (choices : Fin len → Fin (2 * n + 1))
    (trace : Fin (len + 1) → DividedPathState n)
    (h : ∀ row i, (trace row).2 i < dividedFieldLimit n) (r : Fin (len + 1))
    (c : Fin (n + 2)) : dividedRowEntry choices trace r c < dividedFieldLimit n := by
  unfold dividedRowEntry
  by_cases hc₀ : c.val = 0
  · rw [dite_eq_left hc₀]
    split
    · exact (choices _).isLt.trans_le (by unfold dividedFieldLimit; omega)
    · unfold dividedFieldLimit
      omega
  · rw [dite_eq_right hc₀]
    split
    · cases (trace r).1 <;> simp [dividedFieldLimit]
    · exact h r _

/-- Reading an encoded phase recovers its row exactly. -/
theorem dividedPhaseCell_encode {n len : ℕ} (choices : Fin len → Fin (2 * n + 1))
    (trace : Fin (len + 1) → DividedPathState n)
    (h : ∀ row i, (trace row).2 i < dividedFieldLimit n)
    (r : Fin (len + 1)) (c : Fin (n + 2)) :
    dividedPhaseCell n (encodeDividedPhase choices trace) r.val c.val =
      dividedRowEntry choices trace r c := by
  let i : Fin (dividedPhaseFields n len) := finProdFinEquiv (r, c)
  have hi : i.val = r.val * (n + 2) + c.val := by
    change c.val + (n + 2) * r.val = _
    rw [Nat.mul_comm (n + 2), Nat.add_comm]
  let base : Fin (dividedPhaseFields n len) → Fin (2 ^ sortingWidth n) := fun x =>
    let rc := finProdFinEquiv.symm x
    ⟨dividedRowEntry choices trace rc.1 rc.2 % 2 ^ sortingWidth n, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  have he := congrArg (fun value => (value i).val)
    (fixedFields_fixedFieldsBits (sortingWidth n) (dividedPhaseFields n len) base)
  change fixedFieldValue (sortingWidth n) (encodeDividedPhase choices trace) i.val =
    (base i).val at he
  have hlt := dividedRowEntry_lt choices trace h r c
  rw [show (base i).val = dividedRowEntry choices trace r c % 2 ^ sortingWidth n by
    simp only [base, i, Equiv.symm_apply_apply],
    Nat.mod_eq_of_lt (hlt.trans (dividedFieldLimit_lt n))] at he
  rw [dividedPhaseCell, ← hi, he, min_eq_left hlt.le]

/-- Decoding a state row recovers exactly its finite sign and exponent vector. -/
theorem dividedPhaseState_encode {n len : ℕ} (choices : Fin len → Fin (2 * n + 1))
    (trace : Fin (len + 1) → DividedPathState n)
    (h : ∀ row i, (trace row).2 i < dividedFieldLimit n) (r : Fin (len + 1)) :
    dividedPhaseState n (encodeDividedPhase choices trace) r.val = trace r := by
  apply Prod.ext
  · change decide (dividedPhaseCell n (encodeDividedPhase choices trace) r.val 1 = 1) = _
    have hr := dividedPhaseCell_encode choices trace h r (1 : Fin (n + 2))
    change dividedPhaseCell n (encodeDividedPhase choices trace) r.val 1 =
      (trace r).1.toNat at hr
    rw [hr]
    cases (trace r).1 <;> rfl
  · funext i
    let c : Fin (n + 2) := ⟨i.val + 2, by have := i.isLt; omega⟩
    change dividedPhaseCell n (encodeDividedPhase choices trace) r.val c.val = _
    rw [dividedPhaseCell_encode choices trace h r c]
    have hc₀ : c.val ≠ 0 := by dsimp [c]; omega
    have hc₁ : c.val ≠ 1 := by dsimp [c]; omega
    simp only [dividedRowEntry, dite_eq_right hc₀, dite_eq_right hc₁]
    exact congrArg (trace r).2 (Fin.ext (by dsimp [c]; omega))

/-- The branch column stores the canonical finite branch number. -/
theorem dividedPhaseChoice_encode {n len : ℕ} (choices : Fin len → Fin (2 * n + 1))
    (trace : Fin (len + 1) → DividedPathState n)
    (h : ∀ row i, (trace row).2 i < dividedFieldLimit n) (j : Fin len) :
    dividedPhaseCell n (encodeDividedPhase choices trace) j.val 0 = (choices j).val := by
  have he := dividedPhaseCell_encode choices trace h j.castSucc 0
  simpa only [dividedRowEntry, Fin.val_zero, dite_true, Fin.val_castSucc, dite_eq_left j.isLt]
    using he

/-- The final row has no outgoing branch and its unused field is canonical zero. -/
theorem dividedPhaseLastChoice_encode {n len : ℕ} (choices : Fin len → Fin (2 * n + 1))
    (trace : Fin (len + 1) → DividedPathState n)
    (h : ∀ row i, (trace row).2 i < dividedFieldLimit n) :
    dividedPhaseCell n (encodeDividedPhase choices trace) len 0 = 0 := by
  have he := dividedPhaseCell_encode choices trace h (Fin.last len) 0
  simpa only [dividedRowEntry, Fin.val_zero, dite_true, Fin.val_last, lt_irrefl, dite_false]
    using he

private theorem phaseCell_unclamp {n : ℕ} {bits : List Bool} {j col : ℕ}
    (h : dividedPhaseCell n bits j col < dividedFieldLimit n) :
    fixedFieldValue (sortingWidth n) bits (j * (n + 2) + col) =
      dividedPhaseCell n bits j col := by
  unfold dividedPhaseCell at h ⊢
  by_cases hb : fixedFieldValue (sortingWidth n) bits (j * (n + 2) + col) ≤ dividedFieldLimit n
  · rw [min_eq_left hb]
  · rw [min_eq_right (Nat.le_of_not_ge hb)] at h
    exact False.elim (lt_irrefl _ h)

/-- A bounded phase with zero unused choice is uniquely recovered from its rows. -/
theorem encodeDividedPhase_recover {n len : ℕ} (bits : List Bool)
    (hsize : bits.length = dividedPhaseBits n len)
    (hsign : ∀ j < len + 1, dividedPhaseCell n bits j 1 ≤ 1)
    (hvalues : ∀ j < len + 1, ∀ i < n, dividedPhaseCell n bits j (i + 2) < dividedFieldLimit n)
    (hfinal : dividedPhaseCell n bits len 0 = 0) (choices : Fin len → Fin (2 * n + 1))
    (hchoices : ∀ j, (choices j).val = dividedPhaseCell n bits j.val 0) :
    encodeDividedPhase choices (fun j => dividedPhaseState n bits j.val) = bits := by
  let trace : Fin (len + 1) → DividedPathState n := fun j => dividedPhaseState n bits j.val
  let encoded := encodeDividedPhase choices trace
  let N := dividedPhaseFields n len
  let W := sortingWidth n
  have he : encoded.length = N * W := encodeDividedPhase_length choices trace
  have hb : bits.length = N * W := hsize
  suffices h : fixedFields W N encoded = fixedFields W N bits by
    have hh : (⟨encoded, he⟩ : {x : List Bool // x.length = N * W}) = ⟨bits, hb⟩ :=
      fixedFields_injective W N h
    exact congrArg Subtype.val hh
  funext i
  apply Fin.ext
  let rc : Fin (len + 1) × Fin (n + 2) := finProdFinEquiv.symm i
  let r := rc.1
  let c := rc.2
  have hi : i.val = r.val * (n + 2) + c.val := by
    calc
      i.val = (finProdFinEquiv (r, c)).val := congrArg Fin.val (Equiv.apply_symm_apply _ _).symm
      _ = r.val * (n + 2) + c.val := by
        change c.val + (n + 2) * r.val = _
        rw [Nat.mul_comm (n + 2), Nat.add_comm]
  change fixedFieldValue W encoded i.val = fixedFieldValue W bits i.val
  have htrace (j : Fin (len + 1)) (q : Fin n) : (trace j).2 q < dividedFieldLimit n :=
    hvalues j.val j.isLt q.val q.isLt
  have henc := dividedPhaseCell_encode choices trace htrace r c
  have hrow : dividedRowEntry choices trace r c = dividedPhaseCell n bits r.val c.val := by
    unfold dividedRowEntry
    by_cases h₀ : c.val = 0
    · rw [dite_eq_left h₀, h₀]
      split
      next hr => exact hchoices ⟨r.val, hr⟩
      next hr =>
        have hr' : r.val = len := by have := r.isLt; omega
        rw [hr', hfinal]
    · rw [dite_eq_right h₀]
      by_cases h₁ : c.val = 1
      · rw [dite_eq_left h₁, h₁]
        exact dividedPhaseState_sign n bits r.val (hsign r.val r.isLt)
      · rw [dite_eq_right h₁]
        change dividedPhaseCell n bits r.val (c.val - 2 + 2) = _
        rw [show c.val - 2 + 2 = c.val by omega]
  have hlt := dividedRowEntry_lt choices trace htrace r c
  rw [hi, phaseCell_unclamp (henc.trans_lt hlt), phaseCell_unclamp (hrow.symm.trans_lt hlt)]
  exact henc.trans hrow

end Sandwich
