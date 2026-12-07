import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.TaggedDeterminants

/-! # Factor wiring for the numerator and denominator of a tagged Sturm row -/

namespace PolynomialSystems

open Polynomial Matrix
open scoped Polynomial

/-- A factor is a constant, a determinant, or one input coefficient. -/
inductive SturmRowFactor
  | zero
  | one
  | determinant (slot : ℕ)
  | shifted
  | leading

/-- The last output slot contains the common denominator. Earlier slots
contain Cramer quotients or shifted Sylvester dot products. -/
def SturmMatrixTag.rowFactor (t : SturmMatrixTag) (capacity output term factor : ℕ)
    : SturmRowFactor :=
  if output = capacity - 1 then
    if term = 0 then
      if t.quotient then
        if factor < t.order then .leading else .one
      else if factor = 0 then .determinant t.order else .one
    else if factor = 0 then .zero else .one
  else if t.quotient then
    if factor = 0 then
      if term = 0 ∧ output < t.order then .determinant output else .zero
    else .one
  else if factor = 0 then
    if term < t.order then .determinant term else .zero
  else if factor = 1 ∧ term < t.order then .shifted
  else .one

/-- Any determinant selected by a row factor lies below one plus the tagged matrix order. -/
theorem SturmMatrixTag.rowFactor_det_lt (t : SturmMatrixTag) {capacity output term factor slot : ℕ}
    (h : t.rowFactor capacity output term factor = .determinant slot) : slot < t.order + 1 := by
  unfold SturmMatrixTag.rowFactor at h
  generalize t.order = s at h ⊢
  split_ifs at h <;> cases h <;> omega

/-- The right leading coefficient is read as a zeroth-row quotient entry. -/
def SturmMatrixTag.leadingTag (t : SturmMatrixTag) : SturmMatrixTag :=
  ⟨true, 0, t.rightDegree, 0⟩

/-- The coefficient represented by one factor. -/
noncomputable def SturmRowFactor.value {R : Type*} [CommRing R] (t : SturmMatrixTag) (p r : R[X])
    (output term : ℕ) : SturmRowFactor → R
  | .zero => 0
  | .one => 1
  | .determinant slot => (t.matrix p r slot).det
  | .shifted => (t.shiftTag.shifted output term).read p r
  | .leading => r.coeff t.rightDegree

end PolynomialSystems

namespace RelativizedClasses

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

open Complexity PolynomialSystems

/-- Load a coefficient from the operand words carried alongside the determinant bank. -/
def sturmHeldEntryGate (q : ℕ) (t u : SturmMatrixTag)
    (count ec width row col bit : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let D := polynomialDeterminantSchedule q t.order ec width
  let gate := sturmEntryGate u N count (N * N) row col bit
  (gate.restrict ((2 * count) * (N * N))).atOffset ((t.order + 1) * D.width)

/-- The gate reading a symbolic matrix entry from retained coefficients is computable in polynomial
time. -/
theorem sturmHeldEntryGate_directory {q count ec width row col bit : List Bool → ℕ}
    {t u : List Bool → SturmMatrixTag} (hq : UnaryFn q)
    (ht : DirectoryNat (fun x => (t x).order)) (hu : FPPred (fun x => (u x).quotient = true))
    (hn : DirectoryNat (fun x => (u x).rightDegree))
    (hj : DirectoryNat (fun x => (u x).candidate)) (hc : DirectoryNat count)
    (he : DirectoryNat ec) (hw : DirectoryNat width)
    (hr : DirectoryNat row) (hk : DirectoryNat col) (hb : DirectoryNat bit) :
    DirectoryGate (fun x => sturmHeldEntryGate (q x) (t x) (u x) (count x) (ec x) (width x)
      (row x) (col x) (bit x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let size := ((DirectoryNat.constant 2).mul hc).mul W
  let D := polynomialDeterminantDirectory hq ht he hw
  let offset := (ht.add (.constant 1)).mul D.width
  exact (sturmEntryGate_directory hu hn hj N hc W hr hk hb).inBlock size offset

/-- The factor selector only reads determinant prefixes and retained input words. -/
def sturmRowFactorGate (q : ℕ) (t : SturmMatrixTag) (count ec width output term factor bit : ℕ) :
    AddressedGate :=
  match t.rowFactor (2 ^ q) output term factor with
  | .zero => .constant false
  | .one => .constant (decide (bit = 0))
  | .determinant slot => sturmCramerBitGate q t ec width slot bit
  | .shifted => sturmHeldEntryGate q t t.shiftTag count ec width output term bit
  | .leading => sturmHeldEntryGate q t t.leadingTag count ec width 0 0 bit

/-- The gate selecting a factor of a tagged row term has a polynomial-time directory. -/
theorem sturmRowFactorGate_directory {q count ec width output term factor bit : List Bool → ℕ}
    {t : List Bool → SturmMatrixTag} (hq : UnaryFn q)
    (hQ : FPPred (fun x => (t x).quotient = true))
    (hm : DirectoryNat (fun x => (t x).leftDegree))
    (hn : DirectoryNat (fun x => (t x).rightDegree))
    (hj : DirectoryNat (fun x => (t x).candidate))
    (hc : DirectoryNat count) (he : DirectoryNat ec) (hw : DirectoryNat width)
    (ho : DirectoryNat output) (ht : DirectoryNat term)
    (hf : DirectoryNat factor) (hb : DirectoryNat bit) :
    DirectoryGate (fun x => sturmRowFactorGate (q x) (t x) (count x) (ec x) (width x)
      (output x) (term x) (factor x) (bit x)) := by
  let N := DirectoryNat.twoPow hq
  let D := sturmMatrixOrder_directory hQ hm hn hj
  let zero := DirectoryGate.constant false
  let one := DirectoryGate.test (hb.eq (.constant 0))
  let det := fun {f : List Bool → ℕ} (hs : DirectoryNat f) => sturmCramerBitGate_directory
    hq D he hw hs hb
  let shifted := sturmHeldEntryGate_directory (u := fun x => (t x).shiftTag) hq D
    (FPPred.const (false = true))
    (hn.sub hj) (.constant 0) hc he hw ho ht hb
  let lead := sturmHeldEntryGate_directory (u := fun x => (t x).leadingTag) hq D
    (FPPred.const (true = true))
    hn (.constant 0) hc he hw (.constant 0) (.constant 0) hb
  let termZero := ht.eq (.constant 0)
  let factorZero := hf.eq (.constant 0)
  let termActive := ht.lt D
  let den := DirectoryGate.branch termZero
    (.branch hQ (.branch (hf.lt D) lead one) (.branch factorZero (det D) one))
    (.branch factorZero zero one)
  let numQ := DirectoryGate.branch factorZero (.branch (termZero.and (ho.lt D)) (det ho) zero) one
  let numS := DirectoryGate.branch factorZero (.branch termActive (det ht) zero)
    (.branch ((hf.eq (.constant 1)).and termActive) shifted one)
  have h := DirectoryGate.branch (ho.eq (N.sub (.constant 1))) den (.branch hQ numQ numS)
  exact h.equal fun x => by
    unfold sturmRowFactorGate SturmMatrixTag.rowFactor
    split_ifs <;> simp [*]

/-- The routed product stage returns both the numerator and the common denominator. -/
abbrev sturmRowArithmetic (q : ℕ) (t : SturmMatrixTag) (count ec width : ℕ) : LayerSchedule :=
  polynomialProductSums (sturmCramerBank q t count ec width) q
    (polynomialProductFactorRoute q (sturmRowFactorGate q t count ec width))

/-- The tagged row-arithmetic schedule has a polynomial-time directory given the compact matrix and
interpolation fields. -/
theorem sturmRowArithmeticDirectory {q count ec width : List Bool → ℕ}
    {t : List Bool → SturmMatrixTag} (hq : UnaryFn q)
    (hQ : FPPred (fun x => (t x).quotient = true))
    (hm : DirectoryNat (fun x => (t x).leftDegree))
    (hn : DirectoryNat (fun x => (t x).rightDegree))
    (hj : DirectoryNat (fun x => (t x).candidate))
    (hc : DirectoryNat count) (he : DirectoryNat ec) (hw : DirectoryNat width) :
    LayerDirectory (fun x => sturmRowArithmetic (q x) (t x) (count x) (ec x) (width x)) := by
  apply polynomialProductSumsDirectory (sturmCramerBankDirectory hq hQ hm hn hj hc he hw) hq
  apply polynomialProductFactorDirectory hq
  intro shape output term factor bit hs ho ht hf hb
  exact sturmRowFactorGate_directory (hq.comp hs) (hQ.comp hs) (hm.comp hs) (hn.comp hs)
    (hj.comp hs) (hc.comp hs) (he.comp hs) (hw.comp hs) ho ht hf hb

end RelativizedClasses

/-! # Each addressed row factor has its exact radix coefficient prefix -/

namespace RelativizedClasses

open PolynomialSystems PolynomialSystems.SturmMatrixTag
open scoped Polynomial


private theorem sturmHeldEntryGate_eval {q vars : ℕ} (base count ec width : ℕ)
    (t u : SturmMatrixTag) (row col : ℕ) (p r : (Coeff vars)[X])
    (hp : p.natDegree < count) (hr : r.natDegree < count) (bit : Fin (2 ^ q * 2 ^ q)) :
    let S := sturmCramerBank q t count ec width
    let input := sturmDeterminantInputs (q := q) base count t 0 ec width p r
    (sturmHeldEntryGate q t u count ec width row col bit.val).eval (S.contents input S.depth) =
      polynomialPrefixBits (radixWordPolynomial base ((u.entry (2 ^ q) row col).read p r)) bit := by
  intro S input
  let W := 2 ^ q * 2 ^ q
  let n := (2 * count) * W
  let D := polynomialDeterminantSchedule q t.order ec width
  let offset := (t.order + 1) * D.width
  let read := S.contents input S.depth
  let g := sturmEntryGate u (2 ^ q) count W row col bit.val
  change ((g.restrict n).atOffset offset).eval read = _
  rw [ParallelBitGate.eval_atOffset, AddressedGate.eval_restrict]
  have h : ∀ k < n, (if hk : k < n then read (offset + (⟨k, hk⟩ : Fin n).val) else false) =
      sturmCoefficientBits (q := q) base count p r k := by
    intro k hk
    rw [dite_eq_left hk]
    exact sturmCramerBank_retained base count t ec width p r ⟨k, hk⟩
  refine (sturmEntryGate_congr u (2 ^ q) row col bit _ _ h).trans ?_
  exact sturmEntryGate_eval base count u (2 ^ q) row col p r hp hr bit

/-- Every factor gate is an exact radix coefficient read. -/
theorem sturmRowFactorGate_eval {q vars sampleBits : ℕ} (hq : 0 < q) (base count : ℕ)
    (t : SturmMatrixTag) (ht : t.order + 1 ≤ 2 ^ q)
    (hb : 1 < base) (heCount : base ^ vars + 1 ≤ 2 ^ q)
    (p r : (Coeff vars)[X]) (hp : p.natDegree < count) (hr : r.natDegree < count)
    (hGrid : SturmGridBounds base t p r sampleBits)
    (hw : fixedScaleDivisionCapacity (integerGridDeterminantWidth (base ^ vars) sampleBits + 1)
      (integerGridDeterminantWidth (base ^ vars) sampleBits) < 2 ^ q)
    (output term factor : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmCramerBank q t count ec width
    (sturmRowFactorGate q t count ec width output.val term.val factor.val bit.val).eval
      (S.contents (sturmDeterminantInputs base count t 0 ec width p r) S.depth) =
      polynomialPrefixBits (radixWordPolynomial base
        ((t.rowFactor (2 ^ q) output.val term.val factor.val).value t p r output.val term.val))
          bit := by
  intro ec width S
  unfold sturmRowFactorGate
  cases h : t.rowFactor (2 ^ q) output.val term.val factor.val with
  | zero =>
    simpa only [SturmRowFactor.value, radixWordPolynomial, map_zero, Polynomial.map_zero,
      AddressedGate.eval] using (polynomialPrefixBits_zero bit).symm
  | one =>
    simpa only [SturmRowFactor.value, radixWordPolynomial, map_one, Polynomial.map_one,
      AddressedGate.eval] using (polynomialPrefixBits_one bit).symm
  | determinant slot =>
    let s : Fin (t.order + 1) := ⟨slot, t.rowFactor_det_lt h⟩
    exact sturmCramerBitGate_eval hq base count t ht hb heCount p r hp hr hGrid hw s bit
  | shifted =>
    have hRead := sturmHeldEntryGate_eval base count ec width t t.shiftTag output.val term.val
      p r hp hr bit
    simpa only [SturmRowFactor.value, SturmMatrixTag.entry, ite_eq_right term.isLt.ne] using hRead
  | leading =>
    have hRead := sturmHeldEntryGate_eval base count ec width t t.leadingTag 0 0 p r hp hr bit
    have hN : (0 : ℕ) ≠ 2 ^ q := (Nat.two_pow_pos q).ne
    have hEntry : ((t.leadingTag.entry (2 ^ q) 0 0).read p r) = r.coeff t.rightDegree := by
      simp only [SturmMatrixTag.entry, ite_eq_right hN, SturmMatrixTag.leadingTag,
        SturmMatrixTag.shifted, ite_true, Nat.add_zero, Nat.zero_le, Nat.sub_zero,
          CoefficientSource.read]
    rw [hEntry] at hRead
    exact hRead

end RelativizedClasses

/-! # Exact polynomial rows from the routed Sturm factor bank -/

namespace PolynomialSystems

open Polynomial Matrix
open scoped Polynomial BigOperators

variable {R : Type*} [CommRing R]

/-- The last row is one padded product. Earlier rows sum all padded products. -/
noncomputable def SturmMatrixTag.rowValue (t : SturmMatrixTag) (p r : R[X])
    (capacity output : ℕ) : R :=
  ∑ term ∈ Finset.range capacity, ∏ factor ∈ Finset.range capacity,
    (t.rowFactor capacity output term factor).value t p r output term

private theorem sturmValue_ite (t : SturmMatrixTag) (p r : R[X]) (output term : ℕ)
    (condition : Prop) [Decidable condition] (yes no : SturmRowFactor) :
    (if condition then yes else no).value t p r output term =
      if condition then yes.value t p r output term else no.value t p r output term := by
  split <;> simp only [*]

/-- A nonempty product with only the first factor possibly nontrivial equals that factor. -/
theorem prod_sturm_first {M : Type*} [CommMonoid M] {N : ℕ} (hN : 0 < N) (a : M) :
    (∏ j ∈ Finset.range N, if j = 0 then a else 1) = a :=
  Finset.prod_ite_eq_of_mem' _ _ (fun _ => a) (Finset.mem_range.mpr hN)

/-- A product with at least two positions and only its first two factors nontrivial equals their
product. -/
theorem prod_sturm_two {M : Type*} [CommMonoid M] {N : ℕ} (hN : 1 < N) (a b : M) :
    (∏ j ∈ Finset.range N, if j = 0 then a else if j = 1 then b else 1) = a * b := by
  calc
    _ = ∏ j ∈ Finset.range N, (if j = 0 then a else 1) * (if j = 1 then b else 1) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = 0
      · subst j
        simp
      · simp [h]
    _ = _ := by
      rw [Finset.prod_mul_distrib, prod_sturm_first (by omega),
        Finset.prod_ite_eq_of_mem' _ _ (fun _ => b) (Finset.mem_range.mpr hN)]

private theorem prod_sturm_repeat {M : Type*} [CommMonoid M] {n N : ℕ} (hN : n ≤ N) (a : M) :
    (∏ j ∈ Finset.range N, if j < n then a else 1) = a ^ n := by
  calc
    _ = ∏ j ∈ Finset.range n, if j < n then a else 1 := by
      symm
      apply Finset.prod_subset (Finset.range_mono hN)
      intro j _ hj
      rw [ite_eq_right (fun h => hj (Finset.mem_range.mpr h))]
    _ = ∏ _j ∈ Finset.range n, a := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [ite_eq_left (Finset.mem_range.mp hj)]
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

/-- Padding a finite sum by guarded zero terms leaves the sum unchanged. -/
theorem sum_sturm_guard {A : Type*} [AddCommMonoid A] {n N : ℕ} (hN : n ≤ N) (f : ℕ → A) :
    (∑ j ∈ Finset.range N, if j < n then f j else 0) = ∑ j ∈ Finset.range n, f j := by
  calc
    _ = ∑ j ∈ Finset.range n, if j < n then f j else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_mono hN)
      intro j _ hj
      rw [ite_eq_right (fun h => hj (Finset.mem_range.mpr h))]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_left (Finset.mem_range.mp hj)]

/-- An ordinary Sylvester numerator row is the coefficient of the monic-row numerator. -/
theorem sturmRowValue_sylvester (p r : R[X]) (m n j N output : ℕ)
    (hN : 1 < N) (hcap : symbolicSturmSize m n j ≤ N) (hout : output ≠ N - 1) :
    (⟨false, m, n, j⟩ : SturmMatrixTag).rowValue p r N output =
      (symbolicSturmNumerator p r m n j).coeff output := by
  let t : SturmMatrixTag := ⟨false, m, n, j⟩
  have hQ : t.quotient ≠ true := Bool.false_ne_true
  have hcap' : t.order ≤ N := hcap
  let u := fun term => (t.matrix p r term).det
  let v := fun term => (t.shiftTag.shifted output term).read p r
  calc
    _ = ∑ term ∈ Finset.range N, if term < t.order then u term * v term else 0 := by
      unfold SturmMatrixTag.rowValue
      apply Finset.sum_congr rfl
      intro term _
      change (∏ f ∈ Finset.range N, (t.rowFactor N output term f).value t p r output term) = _
      by_cases ht : term < t.order
      · simpa only [SturmMatrixTag.rowFactor, hout, hQ, ht, ite_true, ite_false, and_true,
          SturmRowFactor.value.eq_1, SturmRowFactor.value.eq_2,
          SturmRowFactor.value.eq_3, SturmRowFactor.value.eq_4, SturmRowFactor.value.eq_5,
            Bool.false_eq_true, u, v, sturmValue_ite] using prod_sturm_two hN (u term) (v term)
      · simpa only [SturmMatrixTag.rowFactor, hout, hQ, ht, ite_false, and_false,
          SturmRowFactor.value.eq_1, SturmRowFactor.value.eq_2,
          SturmRowFactor.value.eq_3, SturmRowFactor.value.eq_4, SturmRowFactor.value.eq_5,
            Bool.false_eq_true, sturmValue_ite] using prod_sturm_first (by omega : 0 < N) (0 : R)
    _ = _ := by
      rw [sum_sturm_guard hcap', ← Fin.sum_univ_eq_sum_range]
      exact (coeff_symbolicSturmNumerator_tagged p r m n j output).symm

/-- An ordinary triangular row is the coefficient of the quotient numerator. -/
theorem sturmRowValue_quotient (p r : R[X]) (m n j N output : ℕ)
    (hN : 0 < N) (hout : output ≠ N - 1) :
    (⟨true, m, n, j⟩ : SturmMatrixTag).rowValue p r N output =
      (symbolicSturmQuotient p r m n).coeff output := by
  let t : SturmMatrixTag := ⟨true, m, n, j⟩
  let v : R := if output < t.order then (t.matrix p r output).det else 0
  have hQ : t.quotient = true := rfl
  calc
    _ = ∑ term ∈ Finset.range N, if term = 0 then v else 0 := by
      unfold SturmMatrixTag.rowValue
      apply Finset.sum_congr rfl
      intro term _
      change (∏ f ∈ Finset.range N, (t.rowFactor N output term f).value t p r output term) = _
      by_cases ht : term = 0
      · simpa only [SturmMatrixTag.rowFactor, hout, hQ, ht, ite_false, ite_true, true_and,
          SturmRowFactor.value.eq_1, SturmRowFactor.value.eq_2,
          SturmRowFactor.value.eq_3, SturmRowFactor.value.eq_4, SturmRowFactor.value.eq_5,
            Bool.false_eq_true, sturmValue_ite, v] using prod_sturm_first hN v
      · simpa only [SturmMatrixTag.rowFactor, hout, hQ, ht, ite_false, ite_true, false_and,
          SturmRowFactor.value.eq_1, SturmRowFactor.value.eq_2,
          SturmRowFactor.value.eq_3, SturmRowFactor.value.eq_4, SturmRowFactor.value.eq_5,
            Bool.false_eq_true, sturmValue_ite] using prod_sturm_first hN (0 : R)
    _ = v := Finset.sum_ite_eq_of_mem' _ _ (fun _ => v) (Finset.mem_range.mpr hN)
    _ = _ := (coeff_symbolicSturmQuotient_tagged p r m n j output).symm

/-- The final row is the unchanged Sylvester determinant or the tagged leading coefficient power. -/
theorem sturmRowValue_denominator (t : SturmMatrixTag) (p r : R[X]) (N : ℕ)
    (hN : 0 < N) (hcap : t.order ≤ N) :
    t.rowValue p r N (N - 1) =
      if t.quotient then (r.coeff t.rightDegree) ^ t.order else (t.matrix p r t.order).det := by
  let v : R := if t.quotient then (r.coeff t.rightDegree) ^ t.order else (t.matrix p r t.order).det
  calc
    _ = ∑ term ∈ Finset.range N, if term = 0 then v else 0 := by
      unfold SturmMatrixTag.rowValue
      apply Finset.sum_congr rfl
      intro term _
      by_cases h0 : term = 0
      · by_cases hQ : t.quotient = true
        · simpa only [SturmMatrixTag.rowFactor, h0, hQ, ite_true, SturmRowFactor.value.eq_1,
          SturmRowFactor.value.eq_2,
          SturmRowFactor.value.eq_3, SturmRowFactor.value.eq_4, SturmRowFactor.value.eq_5,
            Bool.false_eq_true,
            sturmValue_ite, v] using prod_sturm_repeat hcap (r.coeff t.rightDegree)
        · simpa only [SturmMatrixTag.rowFactor, h0, hQ, ite_true, ite_false,
          SturmRowFactor.value.eq_1, SturmRowFactor.value.eq_2,
          SturmRowFactor.value.eq_3, SturmRowFactor.value.eq_4, SturmRowFactor.value.eq_5,
            Bool.false_eq_true,
            sturmValue_ite, v] using prod_sturm_first hN (t.matrix p r t.order).det
      · simpa only [SturmMatrixTag.rowFactor, h0, ite_true, ite_false, SturmRowFactor.value.eq_1,
        SturmRowFactor.value.eq_2,
          SturmRowFactor.value.eq_3, SturmRowFactor.value.eq_4, SturmRowFactor.value.eq_5,
            Bool.false_eq_true,
          sturmValue_ite] using prod_sturm_first hN (0 : R)
    _ = _ := Finset.sum_ite_eq_of_mem' _ _ (fun _ => v) (Finset.mem_range.mpr hN)

end PolynomialSystems
