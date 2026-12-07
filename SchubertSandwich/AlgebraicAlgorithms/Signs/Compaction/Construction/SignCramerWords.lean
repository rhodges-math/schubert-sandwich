import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.DeterminantCircuit

/-! # Parallel Cramer numerators for a sign-query system -/

namespace RelativizedClasses

open Matrix

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The candidate entries precede the moment words. -/
abbrev signCramerSource (q : ℕ) : LayerSchedule :=
  bitSource (matrixBitWidth q + 2 ^ q * 2 ^ q)

/-- Store each word of the right hand side at its row address. -/
def signMomentBits {q : ℕ} (rhs : Fin (2 ^ q) → Word q) (i : Fin (2 ^ q * 2 ^ q)) : Bool :=
  let h := Nat.two_pow_pos q
  modularBit (rhs ⟨i.val / 2 ^ q, (Nat.div_lt_iff_lt_mul h).mpr i.isLt⟩)
    ⟨i.val % 2 ^ q, Nat.mod_lt _ h⟩

/-- Bit `bit` of moment row `row` occupies address `row * 2^q + bit`. -/
theorem signMomentBits_at {q : ℕ} (rhs : Fin (2 ^ q) → Word q) (row bit : Fin (2 ^ q)) :
    signMomentBits rhs ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩ =
      modularBit (rhs row) bit := by
  simp only [signMomentBits, block_address_div row bit, block_address_mod row bit]

/-- Pack the given matrix and vector in successive contiguous banks. -/
def signCramerInputs {q : ℕ} (A : MatrixWord q) (b : Fin (2 ^ q) → Word q)
    (i : Fin (signCramerSource q).literalCount) : Bool :=
  if hi : i.val < matrixBitWidth q then matrixWordBits A ⟨i.val, hi⟩
  else signMomentBits b ⟨i.val - matrixBitWidth q, by
    have h := i.isLt
    change i.val < matrixBitWidth q + 2 ^ q * 2 ^ q at h
    omega⟩

private theorem signCramerInputs_matrix {q : ℕ} (A : MatrixWord q) (b : Fin (2 ^ q) → Word q)
    (row col bit : Fin (2 ^ q)) :
    (signCramerSource q).contents (signCramerInputs A b) 0 (matrixTerm row col bit).val =
      modularBit (A row col) bit := by
  let i := matrixTerm row col bit
  have hi : i.val < (signCramerSource q).literalCount :=
    i.isLt.trans_le (Nat.le_add_right _ _)
  rw [bitSource_contents (i := ⟨i.val, hi⟩)]
  exact (dite_eq_left i.isLt).trans (matrixWordBits_term A row col bit)

private theorem signCramerInputs_moment {q : ℕ} (A : MatrixWord q) (b : Fin (2 ^ q) → Word q)
    (row bit : Fin (2 ^ q)) :
    (signCramerSource q).contents (signCramerInputs A b) 0
      (matrixBitWidth q + (row.val * 2 ^ q + bit.val)) = modularBit (b row) bit := by
  have h := block_address_lt row bit
  have hi : matrixBitWidth q + (row.val * 2 ^ q + bit.val) < (signCramerSource q).literalCount :=
    Nat.add_lt_add_left h _
  rw [bitSource_contents (i := ⟨_, hi⟩)]
  simp only [signCramerInputs, dite_eq_right (by omega :
    ¬ matrixBitWidth q + (row.val * 2 ^ q + bit.val) < matrixBitWidth q), Nat.add_sub_cancel_left]
  exact signMomentBits_at b row bit

/-- A block reads the original entries except for its one substituted column. -/
def signCramerWordRoute (q m wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let width := (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q m).width
  let slot := wire / width
  let localBit := wire % width
  if localBit < matrixBitWidth q then
    let cell := localBit / n
    if slot < m ∧ cell % n = slot then
      .copy (matrixBitWidth q + (cell / n * n + localBit % n))
    else .copy localBit
  else .constant false

/-- All numerator determinants use the same arithmetic circuit in parallel. -/
abbrev signCramerWords (q m : ℕ) : LayerSchedule :=
  (signCramerSource q).routeInto ((PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q
    m).replicate (2 ^ q))
    (signCramerWordRoute q m)

private def signCramerMatrix {q : ℕ} (m : ℕ) (A : MatrixWord q) (b : Fin (2 ^ q) → Word q)
    (slot : Fin (2 ^ q)) : MatrixWord q :=
  if slot.val < m then A.updateCol slot b else A

private theorem signCramerWordRoute_at {q m : ℕ} (A : MatrixWord q) (b : Fin (2 ^ q) → Word q)
    (slot row col bit : Fin (2 ^ q)) :
    let D := PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q m
    (signCramerWordRoute q m (slot.val * D.width + (matrixTerm row col bit).val)).eval
      ((signCramerSource q).contents (signCramerInputs A b) 0) =
    matrixWordBits (signCramerMatrix m A b slot) (matrixTerm row col bit) := by
  intro D
  let i := matrixTerm row col bit
  have h : i.val < D.width := i.isLt.trans_le D.literalCount_le
  let j : Fin D.width := ⟨i.val, h⟩
  have hd₀ : (slot.val * D.width + i.val) /
      (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q m).width = slot.val :=
        block_address_div slot j
  have hm₀ : (slot.val * D.width + i.val) %
      (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q m).width = i.val :=
        block_address_mod slot j
  have hd₁ : i.val / 2 ^ q = (matrixCell row col).val := block_address_div (matrixCell row col) bit
  have hm₁ : i.val % 2 ^ q = bit.val := block_address_mod (matrixCell row col) bit
  have hd₂ : (matrixCell row col).val / 2 ^ q = row.val := block_address_div row col
  have hm₂ : (matrixCell row col).val % 2 ^ q = col.val := block_address_mod row col
  change (signCramerWordRoute q m (slot.val * D.width + i.val)).eval _ = _
  rw [signCramerWordRoute, hd₀, hm₀, ite_eq_left i.isLt, hd₁, hm₁]
  dsimp only
  rw [hd₂, hm₂, matrixWordBits_term, signCramerMatrix]
  by_cases hs : slot.val < m
  · rw [ite_eq_left hs, Matrix.updateCol_apply]
    by_cases hcs : col = slot
    · rw [ite_eq_left hcs, ite_eq_left ⟨hs, congrArg Fin.val hcs⟩, AddressedGate.eval]
      exact signCramerInputs_moment A b row bit
    · have hn : ¬(slot.val < m ∧ col.val = slot.val) := fun h => hcs (Fin.ext h.2)
      rw [ite_eq_right hcs, ite_eq_right hn, AddressedGate.eval]
      exact signCramerInputs_matrix A b row col bit
  · rw [ite_eq_right hs, ite_eq_right (fun h => hs h.1), AddressedGate.eval]
    exact signCramerInputs_matrix A b row col bit

private theorem signCramerWordRoute_pack {q m : ℕ} (A : MatrixWord q) (b : Fin (2 ^ q) → Word q) :
    let D := PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q m
    (fun i : Fin (D.replicate (2 ^ q)).literalCount => (signCramerWordRoute q m i.val).eval
      ((signCramerSource q).contents (signCramerInputs A b) 0)) =
      D.packBlocks (fun j => matrixWordBits (signCramerMatrix m A b j)) := by
  intro D
  funext wire
  obtain ⟨slot, k, hw⟩ := exists_block_address wire
  simp only [LayerSchedule.packBlocks, hw, block_address_div slot k, block_address_mod slot k]
  by_cases hk : k.val < matrixBitWidth q
  · rw [dite_eq_left (show k.val < D.literalCount from hk)]
    let z : Fin (matrixBitWidth q) := ⟨k.val, hk⟩
    obtain ⟨row, col, bit, hz⟩ := exists_matrixTerm z
    change (signCramerWordRoute q m (slot.val * D.width + z.val)).eval _ =
      matrixWordBits (signCramerMatrix m A b slot) z
    rw [hz]
    exact signCramerWordRoute_at (m := m) A b slot row col bit
  · rw [dite_eq_right (show ¬ k.val < D.literalCount from hk)]
    have hm : (slot.val * D.width + k.val) %
        (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q m).width = k.val :=
          block_address_mod slot k
    rw [signCramerWordRoute, hm, ite_eq_right hk, AddressedGate.eval]

private theorem restrict_signCramerMatrix {q m : ℕ} (h : m + 1 ≤ 2 ^ q)
    (A : MatrixWord q) (b : Fin (2 ^ q) → Word q) (slot : Fin m) :
    let hm := (Nat.le_succ m).trans h
    PolynomialSystems.Berkowitz.restrictMatrixWord (signCramerMatrix m A b (slot.castLE hm)) hm =
      (PolynomialSystems.Berkowitz.restrictMatrixWord A hm).updateCol slot (fun i => b
        (i.castLE hm)) := by
  intro hm
  ext row col
  have he : (Fin.castLE hm col = Fin.castLE hm slot) ↔ col = slot :=
    ⟨fun h => Fin.ext (congrArg (fun x : Fin (2 ^ q) => x.val) h), congrArg (Fin.castLE hm)⟩
  simp only [signCramerMatrix, Fin.val_castLE, slot.isLt, ite_true,
    PolynomialSystems.Berkowitz.restrictMatrixWord,
    Matrix.submatrix_apply, Matrix.updateCol_apply, he]

/-- The requested word gives the numerator for the substitution in that column. -/
theorem signCramerWords_bit {q m : ℕ} (h : m + 1 ≤ 2 ^ q)
    (A : MatrixWord q) (b : Fin (2 ^ q) → Word q) (slot : Fin m) (bit : Fin (2 ^ q)) :
    let hm := (Nat.le_succ m).trans h
    (signCramerWords q m).contents (signCramerInputs A b) (signCramerWords q m).depth
      (slot.val * (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q m).width + bit.val) =
    modularBit ((PolynomialSystems.Berkowitz.restrictMatrixWord A hm).cramer (fun i => b
      (i.castLE hm)) slot) bit := by
  intro hm
  let D := PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q m
  have hD : 2 ^ q ≤ D.resultCount := by
    change 2 ^ q ≤ (if Even m then bitSource (2 ^ q) else wordSubtractSchedule q).resultCount
    split <;> rfl
  let j : Fin D.width := bit.castLE (hD.trans D.resultCount_le)
  let k : Fin (2 ^ q) := slot.castLE hm
  let args := fun i : Fin (2 ^ q) => matrixWordBits (signCramerMatrix m A b i)
  rw [LayerSchedule.routeInto_contents, signCramerWordRoute_pack]
  change (D.replicate (2 ^ q)).contents (D.packBlocks args) D.depth (k.val * D.width + j.val) = _
  rw [D.replicate_contents args D.depth k j]
  change D.contents (args k) D.depth bit.val = _
  rw [PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule_contents _ h,
    restrict_signCramerMatrix h,
    Matrix.cramer_apply]

end RelativizedClasses
