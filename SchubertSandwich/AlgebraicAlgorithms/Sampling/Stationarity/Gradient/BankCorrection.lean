import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.GramBankPacked
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.GramBankResources
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Convolution

/-! # Exact row-major Gram coefficients with the inactive identity -/

namespace RelativizedClasses

open PolynomialSystems
open scoped Polynomial Matrix

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The Gram entry contains a unit correction precisely on an inactive diagonal. -/
noncomputable def gradientGramEntry {K : Type*} [CommRing K] {rows cols : ℕ}
    (active : ℕ → Bool) (G : Matrix (Fin rows) (Fin cols) K) (i j : Fin rows) : K :=
  (∑ x : Fin cols, G i x * G j x) + if i = j ∧ active i.val = false then 1 else 0

/-- Adjusted Gram entries commute with coefficient maps, including the inactive rows. -/
theorem map_gradientGramEntry {K L : Type*} [CommRing K] [CommRing L] {rows cols : ℕ}
    (F : K →+* L) (active : ℕ → Bool) (G : Matrix (Fin rows) (Fin cols) K) (i j : Fin rows) :
    F (gradientGramEntry active G i j) =
      gradientGramEntry active (G.map F) i j := by
  unfold gradientGramEntry
  simp only [map_add, map_sum, map_mul, Matrix.map_apply]
  split <;> simp_all

private theorem gramRows_pos {rows : ℕ} (b : Fin (rows * rows)) : 0 < rows :=
  Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt b.isLt)

private def gramEntryRow {rows : ℕ} (b : Fin (rows * rows)) : Fin rows :=
  ⟨b.val / rows, (Nat.div_lt_iff_lt_mul (gramRows_pos b)).mpr b.isLt⟩

private def gramEntryColumn {rows : ℕ} (b : Fin (rows * rows)) : Fin rows :=
  ⟨b.val % rows, Nat.mod_lt _ (gramRows_pos b)⟩

private noncomputable def gramCorrectionArguments {rows : ℕ} (q : ℕ) (active : ℕ → Bool)
    (P : Matrix (Fin rows) (Fin rows) ℤ[X]) (b : Fin (rows * rows)) :
    Fin (densePolynomialLinearOp q false).literalCount → Bool :=
  carryInputs (polynomialPrefixBits ((P (gramEntryRow b) (gramEntryColumn b)).map (Int.castRingHom
    (Word q))))
    (polynomialPrefixBits (if gradientGramInactive rows active b.val then 1 else 0))

private theorem gradientGramCorrectionLoad_pack {q rows : ℕ} (active : ℕ → Bool)
    (P : Matrix (Fin rows) (Fin rows) ℤ[X]) (read : ℕ → Bool)
    (hRead : ∀ (i j : Fin rows) (pos : Fin (stationarityGradientPrefix q)),
      read ((i.val * rows + j.val) * (densePolynomialSumBank q q).width + pos.val) =
        polynomialPrefixBits ((P i j).map (Int.castRingHom (Word q))) pos) :
    let A := densePolynomialLinearOp q false
    (fun wire : Fin (A.replicate (rows * rows)).literalCount =>
      (gradientGramCorrectionLoad q rows active wire.val).eval read) =
      A.packBlocks (gramCorrectionArguments q active P) := by
  intro A
  let p := stationarityGradientPrefix q
  have hp : 0 < p := Nat.mul_pos (Nat.two_pow_pos q) (Nat.two_pow_pos q)
  funext wire
  obtain ⟨b, j, hwire⟩ := exists_block_address wire
  have hEntry : (gramEntryRow b).val * rows + (gramEntryColumn b).val = b.val := by
    change b.val / rows * rows + b.val % rows = b.val
    rw [Nat.mul_comm (b.val / rows), Nat.add_comm, Nat.mod_add_div]
  let addr := b.val * A.width + j.val
  have hd : addr / A.width = b.val := block_address_div b j
  have hm : addr % A.width = j.val := block_address_mod b j
  have hload : gradientGramCorrectionLoad q rows active wire.val =
      if j.val < p then AddressedGate.copy (b.val * (densePolynomialSumBank q q).width + j.val)
      else .constant (decide (j.val = p ∧ gradientGramInactive rows active b.val)) := by
    rw [hwire]
    change (if addr % A.width < p then
      AddressedGate.copy (addr / A.width * (densePolynomialSumBank q q).width + addr % A.width)
      else .constant (decide (addr % A.width = p ∧
        gradientGramInactive rows active (addr / A.width)))) = _
    rw [hd, hm]
  rw [hload]
  simp only [LayerSchedule.packBlocks, hwire, block_address_div b j, block_address_mod b j]
  by_cases hlit : j.val < 2 * p
  · rw [dite_eq_left hlit]
    unfold gramCorrectionArguments carryInputs
    by_cases hfirst : j.val < p
    · rw [ite_eq_left hfirst, dite_eq_left hfirst, AddressedGate.eval]
      have he := hRead (gramEntryRow b) (gramEntryColumn b) ⟨j.val, hfirst⟩
      rwa [hEntry] at he
    · rw [ite_eq_right hfirst, dite_eq_right hfirst, AddressedGate.eval]
      by_cases h : gradientGramInactive rows active b.val
      · rw [ite_eq_left h, polynomialPrefixBits_one]
        have he : j.val = p ∧ gradientGramInactive rows active b.val ↔ j.val - p = 0 := by
          constructor
          · rintro ⟨he, _⟩
            omega
          · intro he
            exact ⟨by omega, h⟩
        apply Bool.eq_iff_iff.mpr
        simpa only [decide_eq_true_eq] using he
      · rw [ite_eq_right h, polynomialPrefixBits_zero]
        exact decide_eq_false (fun he => h he.2)
  · have hf : ¬ j.val < p := by omega
    rw [ite_eq_right hf, dite_eq_right hlit, AddressedGate.eval]
    exact decide_eq_false (fun he => by have hh : j.val = p := he.1; omega)

private theorem densePolynomialAddition_prefix {q : ℕ} (u v : (Word q)[X])
    (pos : Fin (stationarityGradientPrefix q)) :
    let A := densePolynomialLinearOp q false
    A.contents (carryInputs (polynomialPrefixBits u) (polynomialPrefixBits v)) A.depth pos.val =
      polynomialPrefixBits (u + v) pos := by
  intro A
  obtain ⟨j, bit, he⟩ := exists_block_address pos
  rw [show pos = polynomialPrefixAddress j bit from Fin.ext he, ← A.eval_eq_contents,
    densePolynomialLinearOp_eval, polynomialPrefixBits_at]
  all_goals rfl

/-- The packed output has the exact integer Gram coefficients, reduced modulo the word size. -/
theorem gradientGramBank_intPrefix {source : LayerSchedule} {q rows cols : ℕ}
    (active : ℕ → Bool) (input : Fin source.literalCount → Bool)
    (G : Matrix (Fin rows) (Fin cols) ℤ[X])
    (hRead : ∀ (i : Fin rows) (j : Fin cols) (pos : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth ((i.val * cols + j.val) * stationarityGradientPrefix q +
        pos.val) = polynomialPrefixBits ((G i j).map (Int.castRingHom (Word q))) pos)
    (hq : 0 < q) (hshape : rows * rows ≤ 2 ^ q) (hcols : cols ≤ 2 ^ q)
    (i j : Fin rows) (pos : Fin (stationarityGradientPrefix q)) :
    let bank := gradientGramBank source q rows cols active
    bank.contents input bank.depth
      ((i.val * rows + j.val) * stationarityGradientPrefix q + pos.val) =
      polynomialPrefixBits ((gradientGramEntry active G i j).map (Int.castRingHom
        (Word q))) pos := by
  intro bank
  let C := densePolynomialLinearOp q false
  let B := C.replicate (rows * rows)
  let raw := gradientGramProduct source q rows cols
  let load := gradientGramCorrectionLoad q rows active
  let add := raw.routeInto B load
  let store := stationarityGradientStore q C.width
  let dst := bitSource (rows * rows * stationarityGradientPrefix q)
  let b : Fin (rows * rows) := ⟨i.val * rows + j.val, block_address_lt i j⟩
  let pos' := pos.castLE C.resultCount_le
  let wire := b.val * stationarityGradientPrefix q + pos.val
  let P := G * G.transpose
  let args := gramCorrectionArguments q active P
  have hbound : wire < dst.literalCount := block_address_lt b pos
  have hraw := gradientGramProduct_prefix input G hRead hq hshape hcols
  have hLoad : (fun k : Fin B.literalCount => (load k.val).eval
      (raw.contents input raw.depth)) = C.packBlocks args :=
    gradientGramCorrectionLoad_pack active P (raw.contents input raw.depth) hraw
  have hframe : add.contents input add.depth = B.contents (C.packBlocks args) B.depth :=
    (raw.routeInto_contents B load input).trans (congrArg (fun z => B.contents z B.depth) hLoad)
  change (add.routeInto dst store).contents input (add.routeInto dst store).depth wire = _
  have hout := congrFun (add.routeInto_contents dst store input) wire
  rw [hout, bitSource_contents _ ⟨wire, hbound⟩]
  change (stationarityGradientStore q C.width (b.val * stationarityGradientPrefix q + pos.val)).eval
    (add.contents input add.depth) = _
  rw [stationarityGradientStore, block_address_div b pos, block_address_mod b pos,
    AddressedGate.eval, hframe]
  change (C.replicate (rows * rows)).contents (C.packBlocks args) C.depth
    (b.val * C.width + pos'.val) = _
  rw [C.replicate_contents args C.depth b pos']
  change C.contents (args b) C.depth pos.val = _
  have hi : gramEntryRow b = i := Fin.ext (block_address_div i j)
  have hj : gramEntryColumn b = j := Fin.ext (block_address_mod i j)
  have hdiag : gradientGramInactive rows active b.val ↔ i = j ∧ active i.val = false := by
    change b.val / rows = b.val % rows ∧ active (b.val / rows) = false ↔ _
    rw [show b.val / rows = i.val from block_address_div i j,
      show b.val % rows = j.val from block_address_mod i j]
    exact and_congr ⟨Fin.ext, congrArg Fin.val⟩ Iff.rfl
  dsimp only [args, gramCorrectionArguments]
  rw [hi, hj, densePolynomialAddition_prefix, gradientGramEntry, Polynomial.map_add]
  have hP : P i j = ∑ x : Fin cols, G i x * G j x := by
    dsimp only [P]
    rw [Matrix.mul_apply]
    all_goals rfl
  rw [hP]
  by_cases h : i = j ∧ active i.val = false
  · rw [ite_eq_left (hdiag.mpr h), ite_eq_left h, Polynomial.map_one]
  · rw [ite_eq_right (fun hl => h (hdiag.mp hl)), ite_eq_right h, Polynomial.map_zero]

/-- The physical Gram bank agrees with the multivariate Gram product in the same radix. -/
theorem gradientGramBank_contents {source : LayerSchedule} {q rows cols vars base : ℕ}
    (active : ℕ → Bool) (input : Fin source.literalCount → Bool)
    (G : Matrix (Fin rows) (Fin cols) (MvPolynomial (Fin vars) ℤ))
    (hRead : ∀ (i : Fin rows) (j : Fin cols) (pos : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth ((i.val * cols + j.val) * stationarityGradientPrefix q +
        pos.val) = polynomialPrefixBits (radixWordPolynomial base (G i j)) pos)
    (hq : 0 < q) (hshape : rows * rows ≤ 2 ^ q) (hcols : cols ≤ 2 ^ q)
    (i j : Fin rows) (pos : Fin (stationarityGradientPrefix q)) :
    let bank := gradientGramBank source q rows cols active
    bank.contents input bank.depth
      ((i.val * rows + j.val) * stationarityGradientPrefix q + pos.val) =
      polynomialPrefixBits (radixWordPolynomial base (gradientGramEntry active G i j)) pos := by
  intro bank
  have h := gradientGramBank_intPrefix active input (G.map (radixPolynomial base)) hRead
    hq hshape hcols i j pos
  change bank.contents input bank.depth _ = polynomialPrefixBits
    ((radixPolynomial base (gradientGramEntry active G i j)).map (Int.castRingHom (Word q))) pos
  rw [map_gradientGramEntry]
  exact h

end RelativizedClasses
