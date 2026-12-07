import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadPrefixRoute

/-! # Balanced endpoint products retain the ordered pivot-presence bits -/

namespace RelativizedClasses

open Complexity

/-- The endpoint frame records the addresses of signs and pivot data in its source. -/
structure SturmEndpointRegisters where
  /-- The addresses of the two initial signs. -/
  initial : ℕ → ℕ
  /-- The address of each row's degree parity. -/
  parity : ℕ → ℕ
  /-- The addresses of the two stored sign bits per factor. -/
  factors : ℕ → ℕ
  /-- The address of each row's activity flag. -/
  active : ℕ → ℕ

/-- The internal contract on the input to the parity-prefix circuit. -/
structure SturmEndpointRegisterReads {q : ℕ} (E : SturmEndpointRegisters) (read : ℕ → Bool)
    (degrees : List ℕ) (left right : SignType) (factor : ℕ → SignType) : Prop where
  leftLeading (bit : Fin 2) : read (E.initial bit.val) = sturmSignBit left bit
  rightLeading (bit : Fin 2) : read (E.initial (2 + bit.val)) = sturmSignBit right bit
  parity (i : Fin (2 ^ q)) : read (E.parity i.val) = decide ((degrees.getD i.val 0) % 2 = 1)
  factor (i : Fin (2 ^ q)) (bit : Fin 2) : read (E.factors (2 * i.val + bit.val)) = sturmSignBit
    (factor i.val) bit
  active (i : Fin (2 ^ q)) : read (E.active i.val) = decide (i.val < degrees.length)

/-- Allocate a sign-product reduction for each row at both endpoints. -/
abbrev sturmPrefixProducts (q : ℕ) : LayerSchedule :=
  (sturmSignReduction (q + 1)).replicate (2 * 2 ^ q)

/-- Compute the two endpoint sign products and preserve one shared array of activity flags. -/
def sturmPrefixFrame (S : LayerSchedule) (q : ℕ) (E : SturmEndpointRegisters) : LayerSchedule :=
  let P := sturmPrefixProducts q
  S.routeInto (P.carryAlong (2 ^ q))
    (P.carryRoute (sturmPrefixTermRoute q E.initial E.parity E.factors) (fun i => .copy
      (E.active i)))

/-- The output row reads the same degree at either endpoint. -/
def sturmProductRow {q : ℕ} (b : Fin (2 * 2 ^ q)) : Fin (2 ^ q) :=
  ⟨b.val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private def sturmPrefixArguments {q : ℕ} (degrees : List ℕ) (left right : SignType)
    (factor : ℕ → SignType) (b : Fin (2 * 2 ^ q)) : Fin (sturmSignReduction (q + 1)).literalCount
      → Bool :=
  sturmSignReductionInputs
    (sturmPrefixTerm degrees left right factor (decide (b.val < 2 ^ q)) (sturmProductRow b).val)

private theorem sturmPrefixFrame_contents {S : LayerSchedule} {q : ℕ} (E : SturmEndpointRegisters)
    (input : Fin S.literalCount → Bool) (degrees : List ℕ) (left right : SignType)
    (factor : ℕ → SignType) (h : SturmEndpointRegisterReads (q := q) E (S.contents input S.depth)
      degrees left right factor) :
    let P := sturmPrefixProducts q
    let E' := sturmPrefixFrame S q E
    let args := (sturmSignReduction (q + 1)).packBlocks (sturmPrefixArguments degrees left
      right factor)
    let active := fun i : Fin (2 ^ q) => decide (i.val < degrees.length)
    E'.contents input E'.depth = (P.carryAlong (2 ^ q)).contents (P.carryInputs args active)
      P.depth := by
  intro P E' args active
  let R := sturmSignReduction (q + 1)
  have hArgs : (fun w : Fin P.literalCount =>
      (sturmPrefixTermRoute q E.initial E.parity E.factors w.val).eval (S.contents input S.depth))
        = args := by
    funext w
    obtain ⟨b, j, hb⟩ := exists_block_address (show Fin (2 * 2 ^ q * R.width) from w)
    obtain ⟨t, bit, hj⟩ := exists_block_address (show Fin (2 ^ (q + 1) * 4) from j)
    have hBuild : w = ⟨b.val * R.width + j.val, block_address_lt b j⟩ := Fin.ext hb
    have hDiv : (b.val * R.width + j.val) / (2 ^ (q + 1) * 4) = b.val := block_address_div b j
    have hMod : (b.val * R.width + j.val) % (2 ^ (q + 1) * 4) = j.val := block_address_mod b j
    rw [hBuild]
    simp only [args, LayerSchedule.packBlocks, hDiv, hMod,
      dite_eq_left (show j.val < 2 ^ (q + 1) * 4 from j.isLt)]
    change _ = sturmPrefixArguments degrees left right factor b j
    have hWire : j = ⟨t.val * 4 + bit.val, block_address_lt t bit⟩ := Fin.ext hj
    rw [hWire]
    exact sturmPrefixTermRoute_at E.initial E.parity E.factors _ degrees left right factor
      b t bit h.leftLeading h.rightLeading h.parity h.factor
  have hActive : (fun i : Fin (2 ^ q) =>
      (AddressedGate.copy (E.active i.val)).eval (S.contents input S.depth)) = active :=
        funext h.active
  unfold E' sturmPrefixFrame
  rw [LayerSchedule.routeCarryAlong_contents, hArgs, hActive]

/-- Read one of the two product signs. -/
theorem sturmPrefixFrame_sign {S : LayerSchedule} {q : ℕ} (E : SturmEndpointRegisters)
    (input : Fin S.literalCount → Bool) (degrees : List ℕ) (left right : SignType)
    (factor : ℕ → SignType) (h : SturmEndpointRegisterReads (q := q) E (S.contents input S.depth)
      degrees left right factor) (b : Fin (2 * 2 ^ q)) (i : Fin 2) :
    let row := sturmProductRow b
    let W := (sturmSignReduction (q + 1)).width
    let T := sturmPrefixFrame S q E
    T.contents input T.depth (b.val * W + i.val) =
      sturmSignBit (sturmParitySign (decide (b.val < 2 ^ q)) (degrees.getD row.val 0) *
        sturmLeadingSign left right factor row.val) i := by
  intro row W T
  let R := sturmSignReduction (q + 1)
  let bit := i.castLE R.resultCount_le
  rw [sturmPrefixFrame_contents E input degrees left right factor h]
  change ((sturmPrefixProducts q).carryAlong (2 ^ q)).contents _ _
    (b.val * R.width + bit.val) = _
  rw [(sturmPrefixProducts q).carryAlong_core _ _ (block_address_lt b bit),
    R.replicate_contents _ _ b bit]
  change R.contents (sturmPrefixArguments degrees left right factor b) R.depth i.val = _
  refine (R.eval_eq_contents _ i).symm.trans ?_
  exact (sturmSignReduction_eval _ i).trans
    (congrArg (fun v => sturmSignBit v i) (sturmPrefixTerm_product degrees left right factor _ row))

/-- The same active-degree bit accompanies either signed endpoint. -/
theorem sturmPrefixFrame_active {S : LayerSchedule} {q : ℕ} (E : SturmEndpointRegisters)
    (input : Fin S.literalCount → Bool) (degrees : List ℕ) (left right : SignType)
    (factor : ℕ → SignType) (h : SturmEndpointRegisterReads (q := q) E (S.contents input S.depth)
      degrees left right factor) (i : Fin (2 ^ q)) :
    let T := sturmPrefixFrame S q E
    T.contents input T.depth ((sturmPrefixProducts q).width + i.val) = decide (i.val <
      degrees.length) := by
  intro T
  rw [sturmPrefixFrame_contents E input degrees left right factor h]
  exact (sturmPrefixProducts q).carryAlong_retained _ _ le_rfl i

/-- The frame that evaluates endpoint prefix products has a polynomial-time directory on the sign
and activity addresses. -/
theorem sturmPrefixFrameDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q : List Bool → ℕ} (hq : UnaryFn q) {E : List Bool → SturmEndpointRegisters}
    (hi : SturmBitAddress (fun x => (E x).initial)) (hp : SturmBitAddress (fun x => (E x).parity))
    (hf : SturmBitAddress (fun x => (E x).factors)) (ha : SturmBitAddress (fun x => (E x).active)) :
    LayerDirectory (fun x => sturmPrefixFrame (S x) (q x) (E x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let R := sturmSignReductionDirectory (hq.add (UnaryFn.const 1))
  unfold sturmPrefixFrame
  apply hS.routeCarryAlong (R.replicate ((c 2).mul n)) n
  · intro shape layer wire hx _ hw
    let W := R.width.comp hx
    let N := n.comp hx
    let b := hw.div W
    let row := b.mod N
    let t := (hw.mod W).div (c 4)
    let i := (hw.mod W).mod (c 4)
    let chain := row.mod (c 2)
    let position := t.sub (c 2)
    let lead := ((c 2).mul chain).add i
    let factor := ((c 2).mul (((c 2).mul position).add chain)).add i
    let one := DirectoryGate.constant true
    exact .branch ((c 2).le i) one
      (.branch (t.eq (c 0)) (.branch ((i.eq (c 0)).or (N.le b)) one (.neg (hp hx row)))
        (.branch (t.eq (c 1)) (.copy (hi hx lead))
          (.branch (position.lt (row.div (c 2))) (.copy (hf hx factor)) one)))
  · exact fun hx _ hw => .copy (ha hx hw)

end RelativizedClasses
