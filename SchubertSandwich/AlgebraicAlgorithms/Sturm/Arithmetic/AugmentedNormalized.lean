import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedLayout

/-! # Normalizing a packed symbolic Sturm row -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev PWidth (q : ℕ) := 2 ^ q * 2 ^ q

/-- The output packet contains the numerator slots and then the shared denominator. -/
abbrev sturmPackedRowWidth (q count : ℕ) : ℕ := (count + 1) * PWidth q

/-- Gather prefix bits and copy a chosen bank of side registers. -/
def sturmPackedOutputGate (coreWidth keepAt : ℕ) (route : ℕ → AddressedGate)
    (wire : ℕ) : AddressedGate :=
  if wire < coreWidth then route wire else .copy (keepAt + (wire - coreWidth))

/-- Route the computed row into a packed prefix and copy a designated source slice behind it. -/
abbrev sturmPackedOutput (source : LayerSchedule) (coreWidth keepAt keep : ℕ)
    (route : ℕ → AddressedGate) : LayerSchedule :=
  source.routeInto (bitSource (coreWidth + keep)) (sturmPackedOutputGate coreWidth keepAt route)

/-- The packed-output schedule has a polynomial-time directory given its core routing and retained
slice. -/
theorem sturmPackedOutputDirectory {source : List Bool → LayerSchedule}
    {coreWidth keepAt keep : List Bool → ℕ} {route : List Bool → ℕ → AddressedGate}
    (hs : LayerDirectory source) (hc : DirectoryNat coreWidth) (ha : DirectoryNat keepAt)
      (hk : DirectoryNat keep)
    (hr : DirectoryRouter (fun shape _ wire => route shape wire)) :
    LayerDirectory (fun x => sturmPackedOutput (source x) (coreWidth x) (keepAt x) (keep x)
      (route x)) := by
  apply hs.routeInto (LayerDirectory.source (hc.add hk))
  intro shape layer wire hf hl hi
  let c := hc.comp hf
  exact .branch (hi.lt c) (hr hf hl hi) (.copy ((ha.comp hf).add (hi.sub c)))

/-- A core register contains the value of its specified route evaluated on the source registers. -/
theorem sturmPackedOutput_read (source : LayerSchedule) (coreWidth keepAt keep : ℕ)
    (route : ℕ → AddressedGate) (input : Fin source.literalCount → Bool) (i : Fin coreWidth) :
    let S := sturmPackedOutput source coreWidth keepAt keep route
    S.contents input S.depth i.val = (route i.val).eval (source.contents input source.depth) := by
  intro S
  dsimp only [S, sturmPackedOutput]
  rw [LayerSchedule.routeInto_contents]
  have h := bitSource_contents
    (fun k : Fin (coreWidth + keep) => (sturmPackedOutputGate coreWidth keepAt route k.val).eval
      (source.contents input source.depth))
    (i.castLE (Nat.le_add_right coreWidth keep))
  simpa only [sturmPackedOutputGate, Fin.val_castLE, ite_eq_left i.isLt] using h

/-- The suffix copies the designated source slice and returns false beyond that slice. -/
theorem sturmPackedOutput_keep (source : LayerSchedule) (coreWidth keepAt keep : ℕ)
    (route : ℕ → AddressedGate) (input : Fin source.literalCount → Bool) (k : ℕ) :
    let S := sturmPackedOutput source coreWidth keepAt keep route
    S.contents input S.depth (coreWidth + k) =
      if k < keep then source.contents input source.depth (keepAt + k) else false := by
  intro S
  dsimp only [S, sturmPackedOutput]
  rw [LayerSchedule.routeInto_contents]
  by_cases hk : k < keep
  · rw [ite_eq_left hk]
    have hi : coreWidth + k < coreWidth + keep := Nat.add_lt_add_left hk _
    have h := bitSource_contents
      (fun i : Fin (coreWidth + keep) => (sturmPackedOutputGate coreWidth keepAt route i.val).eval
        (source.contents input source.depth)) ⟨coreWidth + k, hi⟩
    simpa only [sturmPackedOutputGate, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right coreWidth k)),
      Nat.add_sub_cancel_left, AddressedGate.eval] using h
  · rw [ite_eq_right hk]
    exact contents_zero_outside (bitSource (coreWidth + keep)) _ _ _ (by
      change ¬ coreWidth + k < coreWidth + keep; omega)

/-- Copy the top numerator and its tagged leading coefficient, or gather the
Cramer numerator and reserved determinant slot. -/
def sturmNormalizedRowGate (q count m j oldOffset : ℕ) (a : SturmRowPrefixLayout) (wire : ℕ)
    : AddressedGate :=
  let k := wire / PWidth q
  let b := wire % PWidth q
  if j = m then a.coefficientGate oldOffset count (if k < count then k else m) b
  else .copy ((if k < count then k else 2 ^ q - 1) * (densePolynomialSumBank q q).width + b)

/-- The gate that gathers a normalized row is polynomial-time addressable given the old row
layout. -/
theorem sturmNormalizedRowGate_directory {q count m j oldOffset wire : List Bool → ℕ}
    {a : List Bool → SturmRowPrefixLayout} (hq : UnaryFn q)
    (hc : DirectoryNat count) (hm : DirectoryNat m) (hj : DirectoryNat j) (ho : DirectoryNat
      oldOffset)
    (ha : SturmRowPrefixLayout.Directory a) (hi : DirectoryNat wire) :
    DirectoryGate (fun x => sturmNormalizedRowGate (q x) (count x) (m x) (j x) (oldOffset x)
      (a x) (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let k := hi.div W
  let b := hi.mod W
  let D := (densePolynomialSumBankDirectory hq hq).width
  exact .branch (hj.eq hm)
    (SturmRowPrefixLayout.coefficientGate_directory ha ho hc (.branch (k.lt hc) k hm) b)
    (.copy (((DirectoryNat.branch (k.lt hc) k (N.sub (.constant 1))).mul D).add b))

/-- Normalize one row and carry the source registers after the packed output. -/
def sturmNormalizedRowStage (source : LayerSchedule) (q count ec width m n j : ℕ)
    (a b : SturmRowPrefixLayout) : LayerSchedule :=
  let tag : SturmMatrixTag := ⟨false, m, n, j⟩
  let core := sturmRowArithmetic q tag count ec width
  let A := sturmPrefixedRowArithmetic source q tag count ec width a b
  sturmPackedOutput A (sturmPackedRowWidth q count) core.width source.width
    (sturmNormalizedRowGate q count m j core.width a)

/-- The stage producing a normalized symbolic Sturm row has a polynomial-time directory. -/
theorem sturmNormalizedRowStageDirectory {source : List Bool → LayerSchedule}
    {q count ec width m n j : List Bool → ℕ} {a b : List Bool → SturmRowPrefixLayout}
    (hs : LayerDirectory source) (hq : UnaryFn q) (hc : DirectoryNat count)
    (he : DirectoryNat ec) (hw : DirectoryNat width) (hm : DirectoryNat m)
    (hn : DirectoryNat n) (hj : DirectoryNat j)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmNormalizedRowStage (source x) (q x) (count x) (ec x) (width x)
      (m x) (n x) (j x) (a x) (b x)) := by
  let N := DirectoryNat.twoPow hq
  let hQ : FPPred (fun _ : List Bool => false = true) := FPPred.const _
  let core := sturmRowArithmeticDirectory hq (t := fun x => ⟨false, m x, n x, j x⟩) hQ hm
    hn hj hc he hw
  let A := sturmPrefixedRowArithmeticDirectory hs hq (tag := fun x => ⟨false, m x, n x, j x⟩)
    hQ hm hn hj hc he hw ha hb
  apply sturmPackedOutputDirectory A ((hc.add (.constant 1)).mul (N.mul N)) core.width hs.width
  intro shape layer wire hf _ hi
  exact sturmNormalizedRowGate_directory (hq.comp hf) (hc.comp hf) (hm.comp hf) (hj.comp hf)
    (core.width.comp hf) (ha.comp hf) hi

/-- The source registers appear unchanged after the packed normalized row. -/
theorem sturmNormalizedRowStage_retained (source : LayerSchedule) (q count ec width m n j : ℕ)
    (a b : SturmRowPrefixLayout) (input : Fin source.literalCount → Bool) (k : ℕ) :
    let S := sturmNormalizedRowStage source q count ec width m n j a b
    S.contents input S.depth (sturmPackedRowWidth q count + k) =
      source.contents input source.depth k := by
  intro S
  let t : SturmMatrixTag := ⟨false, m, n, j⟩
  let T := sturmRowArithmetic q t count ec width
  let A := sturmPrefixedRowArithmetic source q t count ec width a b
  let route := sturmNormalizedRowGate q count m j T.width a
  calc
    _ = (if k < source.width then A.contents input A.depth (T.width + k) else false) :=
      sturmPackedOutput_keep A (sturmPackedRowWidth q count) T.width source.width route input k
    _ = _ := by
      by_cases hk : k < source.width
      · rw [ite_eq_left hk]
        exact sturmCarryAll_retained source T (sturmRowPairGate q count a b) input k
      · rw [ite_eq_right hk]
        exact (contents_zero_outside source input _ k hk).symm

private theorem sturmCramerRowValue {R : Type*} [CommRing R]
    (p r : SymbolicSturmRow R) (m n j capacity count k : ℕ)
    (hN : 1 < capacity) (hCount : count < capacity)
    (hOrder : symbolicSturmSize m n j ≤ capacity) :
    let t : SturmMatrixTag := ⟨false, m, n, j⟩
    t.rowValue p.numerator r.numerator capacity (if k < count then k else capacity - 1) =
      if k < count then (p.cramerRow r m n j).numerator.coeff k else (p.cramerRow r m n
        j).denominator := by
  intro t
  by_cases hk : k < count
  · have hReserve : count ≤ capacity - 1 := Nat.le_sub_of_add_le hCount
    simp only [hk, ite_true, SymbolicSturmRow.cramerRow]
    exact sturmRowValue_sylvester _ _ m n j capacity k hN hOrder (hk.trans_le hReserve).ne
  · simp only [hk, ite_false, SymbolicSturmRow.cramerRow]
    have h := sturmRowValue_denominator t p.numerator r.numerator capacity (Nat.zero_lt_of_lt
      hN) hOrder
    simp only [t, Bool.false_eq_true, ite_false, SturmMatrixTag.order,
      SturmMatrixTag.matrix_sylvester] at h
    exact h

private theorem sturmNormalizedRowGate_eval {q vars base count m n j offset : ℕ}
    {a : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)} (read : ℕ → Bool)
    (ha : a.Reads q base count (fun i => read (offset + i)) p)
    (hp : p.numerator.natDegree < count)
    (hN : 1 < 2 ^ q) (hc : count < 2 ^ q) (hOrder : symbolicSturmSize m n j ≤ 2 ^ q)
    (hRaw : ∀ (k : Fin (2 ^ q)) (b : Fin (PWidth q)),
      read (k.val * (densePolynomialSumBank q q).width + b.val) =
        polynomialPrefixBits (radixWordPolynomial base
          ((⟨false, m, n, j⟩ : SturmMatrixTag).rowValue p.numerator r.numerator (2 ^ q) k.val)) b)
    (k : Fin (count + 1)) (b : Fin (PWidth q)) :
    (sturmNormalizedRowGate q count m j offset a (k.val * PWidth q + b.val)).eval read =
      polynomialPrefixBits (radixWordPolynomial base (if k.val < count then
        (p.normalizedAt r m n j).numerator.coeff k.val else (p.normalizedAt r m n j).denominator))
          b := by
  simp only [sturmNormalizedRowGate, block_address_div k b, block_address_mod k b,
    SymbolicSturmRow.normalizedAt]
  by_cases hTop : j = m
  · simp only [hTop, ite_true]
    have hv := SturmRowPrefixLayout.coefficientGate_eval ha hp (if k.val < count then k.val
      else m) b
    by_cases hk : k.val < count <;> simpa only [hk, ite_true, ite_false,
      SymbolicSturmRow.normalized] using hv
  · simp only [hTop, ite_false, AddressedGate.eval]
    let i : Fin (2 ^ q) := ⟨if k.val < count then k.val else 2 ^ q - 1, by split <;> omega⟩
    exact (hRaw i b).trans (congrArg (fun v => polynomialPrefixBits (radixWordPolynomial base v) b)
      (sturmCramerRowValue p r m n j (2 ^ q) count k.val hN hc hOrder))

private theorem sturmNormalizedRowStage_slot {source : LayerSchedule} {q vars base count
    sampleBits m n j : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin source.literalCount → Bool)
    (ha : a.Reads q base count (source.contents input source.depth) p)
    (hb : b.Reads q base count (source.contents input source.depth) r)
    (h : SturmPrefixArithmeticBounds q base count sampleBits ⟨false, m, n, j⟩ p r)
    (hc : count < 2 ^ q) (k : Fin (count + 1)) (bit : Fin (PWidth q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmNormalizedRowStage source q count ec width m n j a b
    let row := p.normalizedAt r m n j
    S.contents input S.depth (k.val * PWidth q + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base
        (if k.val < count then row.numerator.coeff k.val else row.denominator)) bit := by
  intro ec width S row
  let t : SturmMatrixTag := ⟨false, m, n, j⟩
  let T := sturmRowArithmetic q t count ec width
  let A := sturmPrefixedRowArithmetic source q t count ec width a b
  let route := sturmNormalizedRowGate q count m j T.width a
  let wire : Fin (sturmPackedRowWidth q count) := ⟨k.val * PWidth q + bit.val,
    block_address_lt k bit⟩
  have hRead : (fun i => A.contents input A.depth (T.width + i)) = source.contents input
    source.depth :=
    funext (sturmCarryAll_retained source T (sturmRowPairGate q count a b) input)
  have ha' : a.Reads q base count (fun i => A.contents input A.depth (T.width + i)) p :=
    hRead.symm ▸ ha
  have hN : 1 < 2 ^ q := Nat.one_lt_pow h.q_pos.ne' (by decide)
  calc
    _ = (route wire.val).eval (A.contents input A.depth) :=
      sturmPackedOutput_read A (sturmPackedRowWidth q count) T.width source.width route input wire
    _ = _ := sturmNormalizedRowGate_eval (A.contents input A.depth) ha' h.left_degree hN hc
      (Nat.le_of_succ_le h.order) (sturmPrefixedRowArithmetic_prefix input ha hb h) k bit

/-- The row prefix is exact on the top branch and on every Cramer branch. -/
theorem sturmNormalizedRowStage_reads {source : LayerSchedule} {q vars base count sampleBits
    m n j : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin source.literalCount → Bool)
    (ha : a.Reads q base count (source.contents input source.depth) p)
    (hb : b.Reads q base count (source.contents input source.depth) r)
    (h : SturmPrefixArithmeticBounds q base count sampleBits ⟨false, m, n, j⟩ p r)
    (hc : count < 2 ^ q) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmNormalizedRowStage source q count ec width m n j a b
    (SturmRowPrefixLayout.packed q count 0).Reads q base count (S.contents input S.depth)
      (p.normalizedAt r m n j) := by
  intro ec width S
  constructor
  · intro k bit
    have hv := sturmNormalizedRowStage_slot input ha hb h hc k.castSucc bit
    change S.contents input S.depth (k.val * PWidth q + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base
        (if k.val < count then (p.normalizedAt r m n j).numerator.coeff k.val
          else (p.normalizedAt r m n j).denominator)) bit at hv
    rw [ite_eq_left k.isLt] at hv
    simpa only [SturmRowPrefixLayout.packed, Nat.zero_add] using hv
  · intro bit
    have hv := sturmNormalizedRowStage_slot input ha hb h hc (Fin.last count) bit
    change S.contents input S.depth (count * PWidth q + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base
        (if count < count then (p.normalizedAt r m n j).numerator.coeff count
          else (p.normalizedAt r m n j).denominator)) bit at hv
    rw [ite_eq_right (Nat.lt_irrefl count)] at hv
    simpa only [SturmRowPrefixLayout.packed, Nat.zero_add] using hv

end RelativizedClasses
