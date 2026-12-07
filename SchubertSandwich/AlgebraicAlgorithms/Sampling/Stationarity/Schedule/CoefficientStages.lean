import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Schedule.Frame
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Schedule.Mathematics
import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.ActiveSquaresBank
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.BankCorrect
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.BankCorrection
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Gradient.GramDetRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.SumBank

/-! # The coefficient-bank composition of the stationarity polynomial -/

namespace RelativizedClasses

open Complexity

/-- The objective is row zero, followed by all padded constraint slots. -/
abbrev stationarityRowsSource (q slots : ℕ) : LayerSchedule :=
  bitSource ((slots + 1) * stationarityGradientPrefix q)

/-- Compute the constraint squares and keep the original rows for differentiation. -/
abbrev stationaritySquaresWorker (q slots : ℕ) : LayerSchedule :=
  activeSquaresBank (stationarityRowsSource q slots) q slots

/-- Run the row-squares computation on the incoming coefficient bank. -/
abbrev stationarityAfterSquares (source : LayerSchedule) (q slots : ℕ) : LayerSchedule :=
  stationarityRunRetaining source (stationaritySquaresWorker q slots) 0 0
    (stationarityRowsSource q slots).literalCount

/-- The gradient reads the original rows saved after the square circuit. -/
abbrev stationarityRowsGradientWorker (q slots cols first base count : ℕ) : LayerSchedule :=
  stationarityGradientBank (stationarityRowsSource q slots) q (slots + 1) cols count base first

/-- Extend the squares stage with the spatial gradients of the stationarity rows. -/
abbrev stationarityAfterGradient (source : LayerSchedule) (q slots cols first base count : ℕ) :
    LayerSchedule :=
  stationarityRunRetaining (stationarityAfterSquares source q slots)
    (stationarityRowsGradientWorker q slots cols first base count)
    (stationaritySquaresWorker q slots).width 0 (stationarityGradientPrefix q)

/-- The Gram circuit reads the gradient and leaves the saved squares available. -/
abbrev stationarityRowsGramWorker (q slots cols : ℕ) (active : ℕ → Bool) : LayerSchedule :=
  gradientGramBank (bitSource ((slots + 1) * cols * stationarityGradientPrefix q))
    q (slots + 1) cols active

/-- Extend the gradient stage with the activity-adjusted Gram computation. -/
abbrev stationarityAfterGram (source : LayerSchedule) (q slots cols first base count : ℕ)
    (active : ℕ → Bool) : LayerSchedule :=
  stationarityRunRetaining (stationarityAfterGradient source q slots cols first base count)
    (stationarityRowsGramWorker q slots cols active) 0
    (stationarityRowsGradientWorker q slots cols first base count).width
    (stationarityGradientPrefix q)

/-- The determinant's retained suffix still contains the constraint squares. -/
abbrev stationarityAfterDeterminant (source : LayerSchedule)
    (q slots cols first base count width : ℕ) (active : ℕ → Bool) : LayerSchedule :=
  gradientGramDeterminant (stationarityAfterGram source q slots cols first base count active)
    q (slots + 1) count width (stationarityRowsGramWorker q slots cols active).width
    (stationarityGradientPrefix q)

/-- Add the determinant to the saved square prefix and return one contiguous bank. -/
abbrev stationaritySchedule (source : LayerSchedule) (q slots cols first base count width : ℕ)
    (active : ℕ → Bool) : LayerSchedule :=
  stationaritySumBank (stationarityAfterDeterminant source q slots cols first base count
    width active)
    q 0 count (parallelDivisionSchedule q width).width
    (polynomialDeterminantSchedule q (slots + 1) count width).width

/-- The source, addresses and activity predicate determine a directory for the stationarity
schedule. -/
theorem stationaritySchedule_directory {source : List Bool → LayerSchedule}
    (hS : LayerDirectory source) {q slots cols first base count width : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat slots) (hc : UnaryFn cols) (hf : UnaryFn first)
    (hb : DirectoryNat base) (hn : DirectoryNat count) (hw : DirectoryNat width)
    {active : List Bool → ℕ → Bool}
    (hInactive : ∀ {shape : List Bool → List Bool} {i : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat i → FPPred (fun x => active (shape x) (i x) = false)) :
    LayerDirectory (fun x => stationaritySchedule (source x) (q x) (slots x) (cols x) (first x)
      (base x) (count x) (width x) (active x)) := by
  let W := DirectoryNat.twoPow hq
  let P := W.mul W
  let R := hs.add (DirectoryNat.constant 1)
  let rowWidth := R.mul P
  let gradWidth := (R.mul (DirectoryNat.ofUnary hc)).mul P
  let literal := LayerDirectory.source rowWidth
  let sq := activeSquaresBank_directory literal hq hs
  let grad := stationarityGradientBank_directory literal hq R hc hn hb hf
  let gram := gradientGramBank_directory (LayerDirectory.source gradWidth)
    hq R (DirectoryNat.ofUnary hc) hInactive
  let detach := DirectoryNat.constant 0
  let afterSq := stationarityRunRetaining_directory hS sq detach detach rowWidth
  let afterGrad := stationarityRunRetaining_directory afterSq grad sq.width detach P
  let afterGram := stationarityRunRetaining_directory afterGrad gram detach grad.width P
  let afterDet := gradientGramDeterminant_directory afterGram hq R hn hw gram.width P
  exact stationaritySumBankDirectory afterDet hq detach hn (parallelDivisionDirectory hq hw).width
    (polynomialDeterminantDirectory hq R hn hw).width

end RelativizedClasses

/-! # Exact row, gradient, and Gram prefixes in the stationarity schedule -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial
open scoped Matrix Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The first stage exposes the constraint-square prefix and retains the row source. -/
theorem stationarityAfterSquares_read {source : LayerSchedule} {q slots vars base : ℕ}
    (hq : 0 < q) (hs : slots ≤ 2 ^ q) (input : Fin source.literalCount → Bool)
    (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ)
    (hRead : ∀ (row : Fin (slots + 1)) (pos : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth (row.val * stationarityGradientPrefix q + pos.val) =
        polynomialPrefixBits (radixWordPolynomial base (p row)) pos)
    (pos : Fin (stationarityGradientPrefix q)) :
    let S := stationarityAfterSquares source q slots
    S.contents input S.depth pos.val =
      polynomialPrefixBits (radixWordPolynomial base (stationarityRowsSquares p)) pos := by
  intro S
  let R := stationarityRowsSource q slots
  let C := stationaritySquaresWorker q slots
  let args (i : Fin R.literalCount) := source.contents input source.depth (0 + i.val)
  let F : MvPolynomial (Fin vars) ℤ →+* (Word q)[X] :=
    (Polynomial.mapRingHom (Int.castRingHom (Word q))).comp (radixPolynomial base)
  have hLoad (row : Fin slots) (j : Fin (stationarityGradientPrefix q)) :
      R.contents args R.depth ((row.val + 1) * stationarityGradientPrefix q + j.val) =
        polynomialPrefixBits (F (p row.succ)) j := by
    let addr : Fin R.literalCount := ⟨_, block_address_lt row.succ j⟩
    change (bitSource _).contents args 0 addr.val = _
    rw [bitSource_contents args addr]
    change source.contents input source.depth (0 + addr.val) = _
    rw [Nat.zero_add]
    exact hRead row.succ j
  have hCapacity : stationarityGradientPrefix q ≤ C.width :=
    (densePolynomialSumBank q q).resultCount_le.trans
      ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos q)).trans (le_max_right _ _))
  let i : Fin C.width := pos.castLE hCapacity
  change S.contents input S.depth i.val =
    polynomialPrefixBits (F (stationarityRowsSquares p)) pos
  rw [stationarityRunRetaining_core source C 0 0 R.literalCount input i,
    stationarityRowsSquares, map_sum]
  simp only [map_pow]
  exact activeSquaresBank_contents hq hs R args (fun j => F (p j.succ)) hLoad pos

/-- The gradient stage reads the retained original rows. -/
theorem stationarityAfterGradient_read {source : LayerSchedule}
    {q slots vars cols first base : ℕ} (hb : 1 < base) (hn : base ^ vars ≤ 2 ^ q)
    (hSpatial : first + cols ≤ vars) (input : Fin source.literalCount → Bool)
    (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ) (hp : ∀ row, (p row).totalDegree < base)
    (hRead : ∀ (row : Fin (slots + 1)) (pos : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth (row.val * stationarityGradientPrefix q + pos.val) =
        polynomialPrefixBits (radixWordPolynomial base (p row)) pos)
    (row : Fin (slots + 1)) (col : Fin cols) (pos : Fin (stationarityGradientPrefix q)) :
    let S := stationarityAfterGradient source q slots cols first base (base ^ vars)
    let G := stationarityRowsGradient first hSpatial p
    S.contents input S.depth ((row.val * cols + col.val) * stationarityGradientPrefix q + pos.val) =
      polynomialPrefixBits (radixWordPolynomial base (G row col)) pos := by
  intro S G
  let R := stationarityRowsSource q slots
  let C := stationaritySquaresWorker q slots
  let B := stationarityRowsGradientWorker q slots cols first base (base ^ vars)
  let Sq := stationarityAfterSquares source q slots
  let args (i : Fin R.literalCount) := Sq.contents input Sq.depth (C.width + i.val)
  have hLoad (r : Fin (slots + 1)) (k : Fin (stationarityGradientPrefix q)) :
      R.contents args R.depth (r.val * stationarityGradientPrefix q + k.val) =
        polynomialPrefixBits (radixWordPolynomial base (p r)) k := by
    let addr : Fin R.literalCount := ⟨_, block_address_lt r k⟩
    change (bitSource _).contents args 0 addr.val = _
    rw [bitSource_contents args addr]
    change Sq.contents input Sq.depth (C.width + addr.val) = _
    rw [stationarityRunRetaining_saved source C 0 0 R.literalCount input addr, Nat.zero_add]
    exact hRead r k
  let b : Fin ((slots + 1) * cols) := ⟨_, block_address_lt row col⟩
  let i : Fin B.width := ⟨b.val * stationarityGradientPrefix q + pos.val,
    (block_address_lt b pos).trans_le B.resultCount_le⟩
  change S.contents input S.depth i.val = _
  rw [stationarityRunRetaining_core Sq B C.width 0 (stationarityGradientPrefix q) input i]
  exact stationarityGradientBank_contents hb hn hSpatial args p hp hLoad row col pos

/-- The Gram stage has the exact compact prefixes of the gradient products. -/
theorem stationarityAfterGram_read {source : LayerSchedule}
    {q slots vars cols first base : ℕ} (hq : 0 < q) (hb : 1 < base) (hn : base ^ vars ≤ 2 ^ q)
    (hShape : (slots + 1) * (slots + 1) ≤ 2 ^ q) (hc : cols ≤ 2 ^ q)
    (hSpatial : first + cols ≤ vars) (active : ℕ → Bool) (input : Fin source.literalCount → Bool)
    (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ) (hp : ∀ row, (p row).totalDegree < base)
    (hRead : ∀ (row : Fin (slots + 1)) (pos : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth (row.val * stationarityGradientPrefix q + pos.val) =
        polynomialPrefixBits (radixWordPolynomial base (p row)) pos)
    (i j : Fin (slots + 1)) (pos : Fin (stationarityGradientPrefix q)) :
    let S := stationarityAfterGram source q slots cols first base (base ^ vars) active
    let M := stationarityRowsGram first hSpatial active p
    S.contents input S.depth ((i.val * (slots + 1) + j.val) *
      stationarityGradientPrefix q + pos.val) =
      polynomialPrefixBits (radixWordPolynomial base (M i j)) pos := by
  intro S M
  let F := stationarityRowsGradientWorker q slots cols first base (base ^ vars)
  let G := stationarityRowsGradient first hSpatial p
  let B := stationarityRowsGramWorker q slots cols active
  let P := stationarityGradientPrefix q
  let R := bitSource ((slots + 1) * cols * P)
  let Grad := stationarityAfterGradient source q slots cols first base (base ^ vars)
  let args (k : Fin R.literalCount) := Grad.contents input Grad.depth (0 + k.val)
  have hLoad (r : Fin (slots + 1)) (c : Fin cols) (k : Fin P) :
      R.contents args R.depth ((r.val * cols + c.val) * P + k.val) =
        polynomialPrefixBits (radixWordPolynomial base (G r c)) k := by
    let b : Fin ((slots + 1) * cols) := ⟨_, block_address_lt r c⟩
    let addr : Fin R.literalCount := ⟨_, block_address_lt b k⟩
    change (bitSource _).contents args 0 addr.val = _
    rw [bitSource_contents args addr]
    change Grad.contents input Grad.depth (0 + ((r.val * cols + c.val) * P + k.val)) = _
    rw [Nat.zero_add]
    exact stationarityAfterGradient_read hb hn hSpatial input p hp hRead r c k
  let b : Fin ((slots + 1) * (slots + 1)) := ⟨_, block_address_lt i j⟩
  let addr : Fin B.width := ⟨b.val * P + pos.val, (block_address_lt b pos).trans_le
    B.resultCount_le⟩
  change S.contents input S.depth addr.val = _
  rw [stationarityRunRetaining_core Grad B 0 F.width P input addr]
  exact gradientGramBank_contents active args G hLoad hq hShape hc i j pos

end RelativizedClasses

/-! # Exact coefficients of the full modular stationarity schedule -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Matrix



private theorem stationarityShapeBounds {q slots vars cols first base : ℕ}
    (hq : 0 < q) (hb : 1 < base) (hC : base ^ vars ≤ 2 ^ q) (hSpatial : first + cols ≤ vars)
    (hShape : (slots + 1) * (slots + 1) ≤ 2 ^ q) :
    slots ≤ 2 ^ q ∧ (slots + 1) + 1 ≤ 2 ^ q ∧ cols ≤ 2 ^ q := by
  have hRows : slots + 1 ≤ 2 ^ q :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos slots)).trans hShape
  have hv : vars ≤ base ^ vars := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by omega : 2 ≤ base) vars)
  refine ⟨(Nat.le_succ slots).trans hRows, ?_, (show cols ≤ vars by omega).trans (hv.trans hC)⟩
  cases slots with
  | zero => exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hq
  | succ slots =>
    have h₂ : 2 ≤ (slots + 1) + 1 := by omega
    have hh := Nat.mul_le_mul_left ((slots + 1) + 1) h₂
    exact (show ((slots + 1) + 1) + 1 ≤ ((slots + 1) + 1) * 2 by omega).trans (hh.trans hShape)

/-- The retained square prefix survives the gradient, Gram, and determinant circuits. -/
theorem stationarityAfterDeterminant_saved {source : LayerSchedule} {q slots vars base : ℕ}
    (hq : 0 < q) (hs : slots ≤ 2 ^ q) (input : Fin source.literalCount → Bool)
    (cols first count width : ℕ) (active : ℕ → Bool) (p : Fin (slots + 1) → MvPolynomial
      (Fin vars) ℤ)
    (hRead : ∀ (row : Fin (slots + 1)) (pos : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth (row.val * stationarityGradientPrefix q + pos.val) =
        polynomialPrefixBits (radixWordPolynomial base (p row)) pos)
    (pos : Fin (stationarityGradientPrefix q)) :
    let S := stationarityAfterDeterminant source q slots cols first base count width active
    let D := polynomialDeterminantSchedule q (slots + 1) count width
    S.contents input S.depth (D.width + pos.val) =
      polynomialPrefixBits (radixWordPolynomial base (stationarityRowsSquares p)) pos := by
  intro S D
  let U := stationaritySquaresWorker q slots
  let V := stationarityRowsGradientWorker q slots cols first base count
  let W := stationarityRowsGramWorker q slots cols active
  let X := stationarityAfterSquares source q slots
  let Y := stationarityAfterGradient source q slots cols first base count
  let Z := stationarityAfterGram source q slots cols first base count active
  let P := stationarityGradientPrefix q
  calc
    S.contents input S.depth (D.width + pos.val) =
        Z.contents input Z.depth (W.width + pos.val) :=
      gradientGramDeterminant_saved Z q (slots + 1) count width W.width P input pos
    _ = Y.contents input Y.depth (V.width + pos.val) :=
      stationarityRunRetaining_saved Y W 0 V.width P input pos
    _ = X.contents input X.depth (0 + pos.val) :=
      stationarityRunRetaining_saved X V U.width 0 P input pos
    _ = _ := by
      rw [Nat.zero_add]
      exact stationarityAfterSquares_read hq hs input p hRead pos

/-- The full prefix represents the Gram determinant plus all constraint squares. -/
theorem stationaritySchedule_prefix {source : LayerSchedule}
    {q slots vars cols first base sampleBits : ℕ}
    (hq : 0 < q) (hb : 1 < base) (hC : base ^ vars + 1 ≤ 2 ^ q)
    (hSpatial : first + cols ≤ vars) (hShape : (slots + 1) * (slots + 1) ≤ 2 ^ q)
    (active : ℕ → Bool) (input : Fin source.literalCount → Bool)
    (p : Fin (slots + 1) → MvPolynomial (Fin vars) ℤ) (hp : ∀ row, (p row).totalDegree < base)
    (hRead : ∀ (row : Fin (slots + 1)) (pos : Fin (stationarityGradientPrefix q)),
      source.contents input source.depth (row.val * stationarityGradientPrefix q + pos.val) =
        polynomialPrefixBits (radixWordPolynomial base (p row)) pos)
    (pos : Fin (stationarityGradientPrefix q)) :
    let A := stationarityRowsGram first hSpatial active p
    let count := base ^ vars
    let width := integerGridDeterminantWidth count sampleBits
    let S := stationaritySchedule source q slots cols first base count width active
    (∀ i j, (A i j).totalDegree < base) →
    A.det.totalDegree < base →
    (∀ i : Fin count, |(radixMatrixSample base A (i.val : ℤ)).det| ≤ 2 ^ sampleBits) →
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ q →
    S.contents input S.depth pos.val =
      polynomialPrefixBits (radixWordPolynomial base (stationarityRowsPolynomial first
        hSpatial active p))
        pos := by
  intro A count width S hA hDet hSample hWidth
  have hCount : count ≤ 2 ^ q := (Nat.le_succ _).trans hC
  obtain ⟨hs, hn, hc⟩ := stationarityShapeBounds hq hb hCount hSpatial hShape
  let Raw := stationarityAfterGram source q slots cols first base count active
  let Z := stationarityAfterDeterminant source q slots cols first base count width active
  let squareBase := (polynomialDeterminantSchedule q (slots + 1) count width).width
  let stride := (parallelDivisionSchedule q width).width
  let saved := stationarityGradientPrefix q
  let gramWidth := (stationarityRowsGramWorker q slots cols active).width
  let square := stationarityRowsSquares p
  have hRaw (i j : Fin (slots + 1)) (u : Fin (stationarityGradientPrefix q)) :
      Raw.contents input Raw.depth ((i.val * (slots + 1) + j.val) *
        stationarityGradientPrefix q + u.val) =
        polynomialPrefixBits (radixWordPolynomial base (A i j)) u :=
    stationarityAfterGram_read hq hb hCount hShape hc hSpatial active input p hp hRead i j u
  have hGram (e : Fin vars →₀ ℕ) (he : ∀ i, e i < base) (bit : Fin (2 ^ q)) :
      Z.contents input Z.depth (0 + (radixExponent base e * stride + bit.val)) =
        modularBit (A.det.coeff e : Word q) bit := by
    rw [Nat.zero_add]
    exact gradientGramDeterminant_coeff (source := Raw) hq hn hb hC A input gramWidth saved
      hRaw hA hDet hSample hWidth e he bit
  have hSquare (u : Fin (stationarityGradientPrefix q)) :
      Z.contents input Z.depth (squareBase + u.val) =
        polynomialPrefixBits (radixWordPolynomial base square) u :=
    stationarityAfterDeterminant_saved hq hs input cols first count width active p hRead u
  exact stationaritySumBank_radix_prefix (source := Z) (gramBase := 0)
    (gramStride := stride) (squareBase := squareBase) input base hb A.det square hDet hGram
    hSquare pos

end RelativizedClasses
