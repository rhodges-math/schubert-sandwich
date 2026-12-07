import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedProducts

/-! # The exact quotient of two packed symbolic Sturm rows -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev PWidth (q : ℕ) := 2 ^ q * 2 ^ q
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Use the triangular bank for the quotient, multiply its coefficients by the
right denominator, and multiply its divisor slot by the left denominator. -/
def sturmQuotientRowStage (source : LayerSchedule) (q count ec width m n : ℕ)
    (a b : SturmRowPrefixLayout) (keepAt keep : ℕ) : LayerSchedule :=
  let tag : SturmMatrixTag := ⟨true, m, n, 0⟩
  let T := sturmRowArithmetic q tag count ec width
  let A := sturmPrefixedRowArithmetic source q tag count ec width a b
  sturmRowProducts A q count (T.width + a.denominator) (T.width + b.denominator) (T.width +
    keepAt) keep

/-- The stage computing a packed quotient and retaining a source slice has a polynomial-time
directory. -/
theorem sturmQuotientRowStageDirectory {source : List Bool → LayerSchedule}
    {q count ec width m n keepAt keep : List Bool → ℕ} {a b : List Bool → SturmRowPrefixLayout}
    (hs : LayerDirectory source) (hq : UnaryFn q) (hc : DirectoryNat count)
    (he : DirectoryNat ec) (hw : DirectoryNat width) (hm : DirectoryNat m)
    (hn : DirectoryNat n) (ha : SturmRowPrefixLayout.Directory a)
      (hb : SturmRowPrefixLayout.Directory b)
    (haKeep : DirectoryNat keepAt) (hkeep : DirectoryNat keep) :
    LayerDirectory (fun x => sturmQuotientRowStage (source x) (q x) (count x) (ec x) (width x)
      (m x) (n x) (a x) (b x) (keepAt x) (keep x)) := by
  let tag := fun x => (⟨true, m x, n x, 0⟩ : SturmMatrixTag)
  let hQ : FPPred (fun x => (tag x).quotient = true) := FPPred.const (true = true)
  let T := sturmRowArithmeticDirectory (t := tag) hq hQ hm hn (.constant 0) hc he hw
  let A := sturmPrefixedRowArithmeticDirectory (tag := tag) hs hq hQ hm hn (.constant 0) hc
    he hw ha hb
  exact sturmRowProductsDirectory A hq hc (T.width.add ha.denominator) (T.width.add hb.denominator)
    (T.width.add haKeep) hkeep

/-- The suffix of the packed quotient copies the requested source registers and pads with false. -/
theorem sturmQuotientRowStage_kept (source : LayerSchedule) (q count ec width m n : ℕ)
    (a b : SturmRowPrefixLayout) (keepAt keep : ℕ) (input : Fin source.literalCount → Bool)
      (k : ℕ) :
    let S := sturmQuotientRowStage source q count ec width m n a b keepAt keep
    S.contents input S.depth (sturmPackedRowWidth q count + k) =
      if k < keep then source.contents input source.depth (keepAt + k) else false := by
  intro S
  let tag : SturmMatrixTag := ⟨true, m, n, 0⟩
  let T := sturmRowArithmetic q tag count ec width
  let A := sturmPrefixedRowArithmetic source q tag count ec width a b
  calc
    _ = (if k < keep then A.contents input A.depth ((T.width + keepAt) + k) else false) :=
      sturmRowProducts_kept A q count (T.width + a.denominator) (T.width + b.denominator)
        (T.width + keepAt) keep input k
    _ = _ := by
      by_cases hk : k < keep
      · simp only [hk, ite_true, Nat.add_assoc T.width]
        exact sturmCarryAll_retained source T (sturmRowPairGate q count a b) input (keepAt + k)
      · simp only [hk, ite_false]

private theorem sturmQuotientRowValue {R : Type*} [CommRing R] (p r : R[X]) (q m n count k : ℕ)
    (hc : count < 2 ^ q) (ht : (m - n + 1) ≤ 2 ^ q) :
    (⟨true, m, n, 0⟩ : SturmMatrixTag).rowValue p r (2 ^ q) (sturmArithmeticSlot q count k) =
      if k < count then (symbolicSturmQuotient p r m n).coeff k else symbolicSturmDivisor r
        m n := by
  have hN := Nat.two_pow_pos q
  by_cases hk : k < count
  · simp only [sturmArithmeticSlot, hk, ite_true]
    exact sturmRowValue_quotient p r m n 0 _ k hN (hk.trans_le (Nat.le_sub_of_add_le hc)).ne
  · simp only [sturmArithmeticSlot, hk, ite_false]
    exact sturmRowValue_denominator ⟨true, m, n, 0⟩ p r (2 ^ q) hN ht

private theorem sturmQuotientProducts_slot {source : LayerSchedule} {q vars base count m n offset
    keepAt keep : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin source.literalCount → Bool)
    (ha : a.Reads q base count (fun i => source.contents input source.depth (offset + i)) p)
    (hb : b.Reads q base count (fun i => source.contents input source.depth (offset + i)) r)
    (hPrimitive : ∀ (i : Fin (2 ^ q)) (bit : Fin (PWidth q)),
      source.contents input source.depth (i.val * (densePolynomialSumBank q q).width + bit.val) =
        polynomialPrefixBits (radixWordPolynomial base
          ((⟨true, m, n, 0⟩ : SturmMatrixTag).rowValue p.numerator r.numerator (2 ^ q) i.val)) bit)
    (ht : m - n + 1 ≤ 2 ^ q)
    (hc : count < 2 ^ q) (k : Fin (count + 1)) (bit : Fin (PWidth q)) :
    let S := sturmRowProducts source q count (offset + a.denominator) (offset + b.denominator)
      (offset + keepAt) keep
    let row := p.quotient r m n
    S.contents input S.depth (k.val * PWidth q + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base
        (if k.val < count then row.numerator.coeff k.val else row.denominator)) bit := by
  intro S row
  let raw := fun i : Fin (count + 1) =>
    if i.val < count then (symbolicSturmQuotient p.numerator r.numerator m n).coeff i.val
    else symbolicSturmDivisor r.numerator m n
  let scale := fun i : Fin (count + 1) => if i.val < count then r.denominator else p.denominator
  let H : Coeff vars →+* (Word q)[X] :=
    (Polynomial.mapRingHom (Int.castRingHom (Word q))).comp (radixPolynomial base)
  have hRaw (i : Fin (count + 1)) (b : Fin (PWidth q)) :
      source.contents input source.depth (sturmArithmeticSlot q count i.val *
        (densePolynomialSumBank q q).width + b.val) =
        polynomialPrefixBits (H (raw i)) b := by
    let pos : Fin (2 ^ q) := ⟨sturmArithmeticSlot q count i.val, by
      have hN := Nat.two_pow_pos q
      unfold sturmArithmeticSlot
      split <;> omega⟩
    exact (hPrimitive pos b).trans (congrArg (fun v => polynomialPrefixBits (H v) b)
      (sturmQuotientRowValue p.numerator r.numerator q m n count i.val hc ht))
  have hScale (i : Fin (count + 1)) (bit : Fin (PWidth q)) :
      source.contents input source.depth ((if i.val < count then offset + b.denominator else offset
        + a.denominator) + bit.val) =
        polynomialPrefixBits (H (scale i)) bit := by
    by_cases hi : i.val < count
    · simp only [hi, ite_true, scale, Nat.add_assoc offset]
      exact hb.2 bit
    · simp only [hi, ite_false, scale, Nat.add_assoc offset]
      exact ha.2 bit
  have hOut := sturmRowProducts_read (source := source) (q := q) (count := count)
    (denominator := offset + a.denominator) (numerator := offset + b.denominator)
    (keepAt := offset + keepAt) (keep := keep) input
    (fun i => H (raw i)) (fun i => H (scale i)) hRaw hScale k bit
  have hEq :
      (if k.val < count then row.numerator.coeff k.val else row.denominator) = raw k * scale k := by
    by_cases hk : k.val < count
    · simp only [row, raw, scale, hk, ite_true, SymbolicSturmRow.quotient, coeff_C_mul]
      exact mul_comm _ _
    · simp only [row, raw, scale, hk, ite_false, SymbolicSturmRow.quotient]
      exact mul_comm _ _
  refine hOut.trans ?_
  change _ = polynomialPrefixBits (H (if k.val < count then row.numerator.coeff k.val else
    row.denominator)) bit
  rw [hEq, map_mul]

private theorem sturmQuotientRowStage_slot {source : LayerSchedule} {q vars base count sampleBits m
    n keepAt keep : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin source.literalCount → Bool)
    (ha : a.Reads q base count (source.contents input source.depth) p)
    (hb : b.Reads q base count (source.contents input source.depth) r)
    (h : SturmPrefixArithmeticBounds q base count sampleBits ⟨true, m, n, 0⟩ p r)
    (hc : count < 2 ^ q) (k : Fin (count + 1)) (bit : Fin (PWidth q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmQuotientRowStage source q count ec width m n a b keepAt keep
    let row := p.quotient r m n
    S.contents input S.depth (k.val * PWidth q + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base
        (if k.val < count then row.numerator.coeff k.val else row.denominator)) bit := by
  intro ec width S row
  let t : SturmMatrixTag := ⟨true, m, n, 0⟩
  let T := sturmRowArithmetic q t count ec width
  let A := sturmPrefixedRowArithmetic source q t count ec width a b
  have hRead : (fun i => A.contents input A.depth (T.width + i)) = source.contents input
    source.depth :=
    funext (sturmCarryAll_retained source T (sturmRowPairGate q count a b) input)
  exact sturmQuotientProducts_slot (source := A) (offset := T.width) (keepAt := keepAt)
    (keep := keep)
    input (hRead.symm ▸ ha) (hRead.symm ▸ hb) (sturmPrefixedRowArithmetic_prefix input ha hb h)
      (Nat.le_of_succ_le h.order) hc k bit

/-- The packed quotient agrees with its symbolic numerator and shared denominator. -/
theorem sturmQuotientRowStage_reads {source : LayerSchedule} {q vars base count sampleBits m n
    keepAt keep : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin source.literalCount → Bool)
    (ha : a.Reads q base count (source.contents input source.depth) p)
    (hb : b.Reads q base count (source.contents input source.depth) r)
    (h : SturmPrefixArithmeticBounds q base count sampleBits ⟨true, m, n, 0⟩ p r)
    (hc : count < 2 ^ q) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmQuotientRowStage source q count ec width m n a b keepAt keep
    (SturmRowPrefixLayout.packed q count 0).Reads q base count (S.contents input S.depth)
      (p.quotient r m n) := by
  intro ec width S
  constructor
  · intro k bit
    have hv := sturmQuotientRowStage_slot (keepAt := keepAt) (keep := keep) input ha hb h hc
      k.castSucc bit
    change S.contents input S.depth (k.val * PWidth q + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base
        (if k.val < count then (p.quotient r m n).numerator.coeff k.val else (p.quotient r m
          n).denominator)) bit at hv
    rw [ite_eq_left k.isLt] at hv
    simpa only [SturmRowPrefixLayout.packed, Nat.zero_add] using hv
  · intro bit
    have hv := sturmQuotientRowStage_slot (keepAt := keepAt) (keep := keep) input ha hb h hc
      (Fin.last count) bit
    change S.contents input S.depth (count * PWidth q + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base
        (if count < count then (p.quotient r m n).numerator.coeff count else (p.quotient r m
          n).denominator)) bit at hv
    rw [ite_eq_right (Nat.lt_irrefl count)] at hv
    simpa only [SturmRowPrefixLayout.packed, Nat.zero_add] using hv

end RelativizedClasses
