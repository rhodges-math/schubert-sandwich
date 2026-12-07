import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Shapes
import SchubertSandwich.AlgebraicAlgorithms.Algebra.PairDegreeMasks
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.MaskedBankGather
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.DegreeMask

/-! # Tests layer: dispatch of the Sturm arms over the degree of the second operand

`sturmDispatch q S m` runs the arms `sturmArm q S (m + b) b` for every `b < 2 ^ q` on a loaded
pair `remainderPairBits p r`, computes the one-hot degree mask of `r`, and returns the two output
words of the arm `b = deg r`; all zero for `r = 0`.
-/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Arm `b`: head degree `m + b`, second degree `b`. -/
abbrev sturmDispatchArm (q S m b : ℕ) : LayerSchedule := sturmArm q S (m + b) b

/-- All arms on the common input. -/
abbrev sturmDispatchBank (q S m : ℕ) : LayerSchedule :=
  broadcastFamily (sturmDispatchArm q S m) (2 ^ q)

/-- The arms, with the input kept behind them. -/
abbrev sturmDispatchFrameA (q S m : ℕ) : LayerSchedule :=
  (bitSource (sturmPairLiterals q)).extendWith (sturmDispatchBank q S m) AddressedGate.copy

/-- The degree masks in front, the arms and the input behind them. -/
abbrev sturmDispatchFrameB (q S m : ℕ) : LayerSchedule :=
  (sturmDispatchFrameA q S m).extendWith (pairDegreeMaskSchedule q)
    (fun k => .copy ((sturmDispatchBank q S m).width + k))

/-- Address of bit `k` (word `k / 2 ^ q`, bit `k % 2 ^ q`) of arm `j`. -/
def sturmDispatchRecord (q S m j k : ℕ) : ℕ :=
  (pairDegreeMaskSchedule q).width + (j * (sturmDispatchArm q S m 0).width +
    (k / 2 ^ q * (signVariationSchedule q).width + k % 2 ^ q))

/-- The selected arm's two words. -/
abbrev sturmDispatch (q S m : ℕ) : LayerSchedule :=
  (sturmDispatchFrameB q S m).routeInto (maskedBankSchedule q (2 * 2 ^ q))
    (maskedBankGatherRoute q (fun j => (parallelDegreeMask q).width + j) (sturmDispatchRecord
      q S m))

/-! ## Copies of two private facts -/

private theorem gather_inputs {q bits : ℕ}
    (maskAddr : ℕ → ℕ) (recordAddr : ℕ → ℕ → ℕ) (read : ℕ → Bool) :
    let mask := fun i : Fin (2 ^ q) => read (maskAddr i.val)
    let records := fun (i : Fin (2 ^ q)) (b : Fin bits) => read (recordAddr i.val b.val)
    (fun i : Fin (2 ^ q + bits * 2 ^ q) => (maskedBankGatherRoute q maskAddr recordAddr
      i.val).eval read) =
      maskedBankInputs mask records := by
  intro mask records
  funext i
  by_cases h : i.val < 2 ^ q
  · simp only [maskedBankGatherRoute, maskedBankInputs, ite_eq_left h, AddressedGate.eval,
      LayerSchedule.carryInputs, dite_eq_left h]
    exact (bitSource_contents mask ⟨i.val, h⟩).symm
  · let k : Fin (bits * 2 ^ q) := ⟨i.val - 2 ^ q, by have hi := i.isLt; omega⟩
    obtain ⟨b, j, hk⟩ := exists_block_address k
    have hm : k.val % 2 ^ q = j.val := hk ▸ block_address_mod b j
    have hd : k.val / 2 ^ q = b.val := hk ▸ block_address_div b j
    simp only [maskedBankGatherRoute, ite_eq_right h, AddressedGate.eval, maskedBankInputs,
      LayerSchedule.carryInputs, dite_eq_right h]
    change read (recordAddr (k.val % 2 ^ q) (k.val / 2 ^ q)) =
      (bitSource (2 ^ q)).packBlocks (fun b j => records j b) k
    simp only [LayerSchedule.packBlocks, hm, hd, dite_eq_left j.isLt, records]

/-- With no selected slot every output bit is false. -/
theorem maskedBankGather_none {source : LayerSchedule} {q bits : ℕ}
    (input : Fin source.literalCount → Bool) (maskAddr : ℕ → ℕ) (recordAddr : ℕ → ℕ → ℕ)
    (h : ∀ j : Fin (2 ^ q), source.contents input source.depth (maskAddr j.val) = false)
    (b : Fin bits) :
    let S := source.routeInto (maskedBankSchedule q bits) (maskedBankGatherRoute q maskAddr
      recordAddr)
    S.contents input S.depth b.val = false := by
  intro S
  rw [LayerSchedule.routeInto_contents, gather_inputs]
  rw [← (maskedBankSchedule q bits).eval_eq_contents _ b, maskedBankSchedule_eval]
  apply decide_eq_false
  rintro ⟨j, hj, _⟩
  rw [h j] at hj
  exact Bool.false_ne_true hj

/-- The degree mask of the zero polynomial is empty. -/
theorem parallelDegreeMask_zero {q : ℕ} (i : Fin (2 ^ q)) :
    (parallelDegreeMask q).circuit.eval (polynomialPrefixBits (0 : (Word q)[X])) i = false := by
  let S := highestPassingMask q
  let Z := balancedDisjunction q
  let G := Z.replicate (2 ^ q)
  let seed := polynomialPrefixBits (0 : (Word q)[X])
  have hseed : seed = Z.packBlocks (fun _ _ => false) := by
    funext w
    change polynomialPrefixBits (0 : (Word q)[X]) w = _
    rw [polynomialPrefixBits_zero]
    unfold LayerSchedule.packBlocks
    split <;> rfl
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    AddressedGate.eval]
  change (G.routeInto S (fun i => .copy (i * 2 ^ q))).contents seed _ i.rev.val = _
  rw [LayerSchedule.routeInto_contents]
  have hflags : (fun j : Fin (2 ^ q) => (AddressedGate.copy (j.val * 2 ^ q)).eval
      (G.contents seed G.depth)) = fun _ => false := by
    funext j
    let z0 : Fin Z.width := ⟨0, Nat.two_pow_pos q⟩
    change G.contents seed Z.depth (j.val * Z.width + z0.val) = false
    rw [hseed, Z.replicate_contents _ Z.depth j z0]
    change Z.contents _ Z.depth ((0 : Fin 1).val) = false
    rw [← Z.eval_eq_contents, balancedDisjunction_eval]
    simp
  rw [hflags, ← S.eval_eq_contents, LayerSchedule.eval_eq_contents,
    LayerSchedule.routeInto_contents,
    ← LayerSchedule.eval_eq_contents, firstPassingSchedule_eval]
  have h0 : (bitSource (2 ^ q)).contents (fun _ : Fin (2 ^ q) => false) 0 (2 ^ q -
    (i.rev.val + 1)) =
      false := by
    have := bitSource_contents (fun _ : Fin (2 ^ q) => false) ⟨2 ^ q - (i.rev.val + 1), by omega⟩
    exact this
  change ((bitSource (2 ^ q)).contents (fun _ : Fin (2 ^ q) => false) 0 (2 ^ q - (i.rev.val
    + 1)) && _) = _
  rw [h0, Bool.false_and]

/-! ## Frames -/

section Frames

variable {q S m : ℕ}

private theorem frameA_run (input : Fin (sturmPairLiterals q) → Bool) :
    let A := sturmDispatchFrameA q S m
    let E := sturmDispatchBank q S m
    (∀ k < E.width, A.contents input A.depth k = E.contents input E.depth k) ∧
      ∀ k : Fin (sturmPairLiterals q), A.contents input A.depth (E.width + k.val) = input k := by
  intro A E
  have hin : (fun i : Fin E.literalCount => (AddressedGate.copy i.val).eval
      ((bitSource (sturmPairLiterals q)).contents input 0)) = input :=
    funext (bitSource_contents input)
  refine ⟨fun k hk => ?_, fun k => ?_⟩
  · have h := LayerSchedule.extendWith_core (bitSource (sturmPairLiterals q)) E AddressedGate.copy
      input hk
    rw [hin] at h
    exact h
  · exact (LayerSchedule.extendWith_kept (bitSource (sturmPairLiterals q)) E AddressedGate.copy
      input
      k.isLt).trans (bitSource_contents input k)

private theorem frameB_run (input : Fin (sturmPairLiterals q) → Bool) :
    let B := sturmDispatchFrameB q S m
    let A := sturmDispatchFrameA q S m
    let D := pairDegreeMaskSchedule q
    (∀ k < D.width, B.contents input B.depth k = D.contents input D.depth k) ∧
      ∀ k < A.width, B.contents input B.depth (D.width + k) = A.contents input A.depth k := by
  intro B A D
  obtain ⟨_, hkeep⟩ := frameA_run (S := S) (m := m) input
  have hin : (fun i : Fin D.literalCount =>
      (AddressedGate.copy ((sturmDispatchBank q S m).width + i.val)).eval (A.contents input
        A.depth)) =
      input := funext hkeep
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have h := LayerSchedule.extendWith_core A D (fun k => .copy ((sturmDispatchBank q S
      m).width + k))
      input hk
    rw [hin] at h
    exact h
  · exact LayerSchedule.extendWith_kept A D _ input hk

end Frames

/-! ## The dispatch -/

/-- An arm of the bank. -/
theorem sturmDispatchBank_read {q S m : ℕ} (input : Fin (sturmPairLiterals q) → Bool) {j k : ℕ}
    (hj : j < 2 ^ q) (hk : k < (sturmDispatchArm q S m 0).width) :
    let E := sturmDispatchBank q S m
    let C := sturmDispatchArm q S m j
    E.contents input E.depth (j * (sturmDispatchArm q S m 0).width + k) = C.contents input
      C.depth k := by
  intro E C
  have hsh (i : ℕ) : (sturmDispatchArm q S m i).shape = (sturmDispatchArm q S m 0).shape :=
    (sturmArm_shape q S (m + i) i).trans (sturmArm_shape q S (m + 0) 0).symm
  exact broadcastFamily_read (family := sturmDispatchArm q S m) (blocks := 2 ^ q)
    (fun i => LayerSchedule.shape_literalCount (hsh i.val))
    (fun i => LayerSchedule.shape_width (hsh i.val))
    (fun i => LayerSchedule.shape_depth (hsh i.val)) input rfl hj hk rfl

private theorem dispatch_mask {q S m : ℕ} (p r : ℤ[X]) (j : Fin (2 ^ q)) :
    (sturmDispatchFrameB q S m).contents (remainderPairBits p r) (sturmDispatchFrameB q S m).depth
        ((parallelDegreeMask q).width + j.val) =
      (parallelDegreeMask q).circuit.eval (polynomialPrefixBits (r.map (Int.castRingHom
        (Word q)))) j := by
  obtain ⟨hcore, _⟩ := frameB_run (S := S) (m := m) (remainderPairBits p r)
  let D := pairDegreeMaskSchedule q
  have hWD : 2 * (parallelDegreeMask q).width ≤ D.width := le_max_right _ _
  have hlt : (parallelDegreeMask q).width + j.val < D.width := by
    have := j.isLt.trans_le (parallelDegreeMask q).resultCount_le
    omega
  rw [hcore _ hlt]
  have e := pairDegreeMaskSchedule_run p r (1 : Fin 2) j
  have e₁ : (1 : Fin 2).val * (parallelDegreeMask q).width + j.val =
      (parallelDegreeMask q).width + j.val := by
    change 1 * (parallelDegreeMask q).width + j.val = _
    rw [one_mul]
  exact (congrArg (fun k => (pairDegreeMaskSchedule q).contents (remainderPairBits p r)
    (pairDegreeMaskSchedule q).depth k) e₁.symm).trans e

/-- **Dispatch, nonzero second operand.** -/
theorem sturmDispatch_run {q S m : ℕ} (p r : ℤ[X]) (hr : r ≠ 0) (hb : r.natDegree < 2 ^ q)
    (hlc : signedWordFits (2 ^ q) r.leadingCoeff) {t : ℕ} (ht : t < 2) (bit : Fin (2 ^ q)) :
    (sturmDispatch q S m).contents (remainderPairBits p r) (sturmDispatch q S m).depth (t * 2
      ^ q + bit.val) =
      (sturmDispatchArm q S m r.natDegree).contents (remainderPairBits p r)
        (sturmDispatchArm q S m r.natDegree).depth (t * (signVariationSchedule q).width +
          bit.val) := by
  have hm (j : Fin (2 ^ q)) :
      (sturmDispatchFrameB q S m).contents (remainderPairBits p r) (sturmDispatchFrameB q S m).depth
        ((parallelDegreeMask q).width + j.val) = true ↔ j = ⟨r.natDegree, hb⟩ := by
    rw [dispatch_mask p r j, parallelIntegerDegreeMask_eval hr hlc hb j]
    simp only [decide_eq_true_eq]
    exact ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  have hk : t * 2 ^ q + bit.val < 2 * 2 ^ q := by
    have := bit.isLt
    interval_cases t <;> omega
  have run := maskedBankGather_single (source := sturmDispatchFrameB q S m) (remainderPairBits p r)
    (fun j => (parallelDegreeMask q).width + j)
    (sturmDispatchRecord q S m) ⟨r.natDegree, hb⟩ hm ⟨t * 2 ^ q + bit.val, hk⟩
  refine run.trans ?_
  have hdiv : (t * 2 ^ q + bit.val) / 2 ^ q = t := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos q), Nat.div_eq_of_lt bit.isLt, add_zero]
  have hmod : (t * 2 ^ q + bit.val) % 2 ^ q = bit.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.isLt]
  -- positions
  have hsv : 2 ^ q ≤ (signVariationSchedule q).width := by
    have : 2 ^ q ≤ (signVariationSchedule q).resultCount := by
      change 2 ^ q ≤ (encodedProductBank (2 ^ q + 3) q (signSummaryAppendSchedule q)
        rfl).resultCount
      exact Nat.le_add_right _ _
    exact this.trans (signVariationSchedule q).resultCount_le
  have hpos : t * (signVariationSchedule q).width + bit.val < (sturmDispatchArm q S m 0).width := by
    have hres : 2 * (signVariationSchedule q).width ≤ (sturmDispatchArm q S m 0).width := by
      have h1 : (sturmDispatchArm q S m 0).width = (sturmArm q S (m + 0) 0).width := rfl
      have h2 := LayerSchedule.shape_width (sturmArm_shape q S (m + 0) 0)
      have h3 : 2 * (signVariationSchedule q).width ≤ (sturmArm q S 0 0).width := by
        have h4 : (sturmLogic q 0 0).resultCount = 2 * (signVariationSchedule q).width := rfl
        have h5 := (sturmLogic q 0 0).resultCount_le
        have h6 : (sturmLogic q 0 0).width ≤ (sturmArm q S 0 0).width := le_max_right _ _
        omega
      omega
    have := bit.isLt
    interval_cases t <;> omega
  have hE : r.natDegree * (sturmDispatchArm q S m 0).width + (t * (signVariationSchedule
    q).width + bit.val) <
      (sturmDispatchBank q S m).width := by
    have h1 : r.natDegree * (sturmDispatchArm q S m 0).width + (t * (signVariationSchedule q).width
      + bit.val) < 2 ^ q * (sturmDispatchArm q S m 0).width :=
      block_address_lt (⟨r.natDegree, hb⟩ : Fin (2 ^ q)) (⟨_, hpos⟩ : Fin (sturmDispatchArm
        q S m 0).width)
    have h2 : 2 ^ q * (sturmDispatchArm q S m 0).width ≤ (sturmDispatchBank q S m).width :=
      le_max_right _ _
    omega
  have hA : r.natDegree * (sturmDispatchArm q S m 0).width + (t * (signVariationSchedule
    q).width + bit.val) <
      (sturmDispatchFrameA q S m).width := by
    have : (sturmDispatchBank q S m).width + sturmPairLiterals q ≤ (sturmDispatchFrameA q S
      m).width :=
      le_max_right _ _
    omega
  obtain ⟨_, hkeepB⟩ := frameB_run (S := S) (m := m) (remainderPairBits p r)
  obtain ⟨hcoreA, _⟩ := frameA_run (S := S) (m := m) (remainderPairBits p r)
  change (sturmDispatchFrameB q S m).contents (remainderPairBits p r) (sturmDispatchFrameB q S
    m).depth (sturmDispatchRecord q S m r.natDegree (t * 2 ^ q + bit.val)) = _
  unfold sturmDispatchRecord
  rw [hdiv, hmod, hkeepB _ hA, hcoreA _ hE]
  exact sturmDispatchBank_read (remainderPairBits p r) hb hpos

/-- **Dispatch, zero second operand.** -/
theorem sturmDispatch_zero {q S m : ℕ} (p : ℤ[X]) (k : Fin (2 * 2 ^ q)) :
    (sturmDispatch q S m).contents (remainderPairBits p 0) (sturmDispatch q S m).depth k.val
      = false := by
  apply maskedBankGather_none (source := sturmDispatchFrameB q S m) (remainderPairBits p 0)
  intro j
  rw [dispatch_mask p 0 j, Polynomial.map_zero]
  exact parallelDegreeMask_zero j

end RelativizedClasses
