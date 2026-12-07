import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.DerivativeSchedule
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Algebra.UnaryExponentDirectory

/-! # Physical radix prefixes for a full stationarity gradient -/

namespace RelativizedClasses

open Complexity

/-- The dense coefficient prefix has one modular word at each radix address. -/
abbrev stationarityGradientPrefix (q : ℕ) : ℕ := 2 ^ q * 2 ^ q

/-- Each arm keeps one row and differentiates in its assigned spatial coordinate. -/
abbrev stationarityGradientWorker (q cols count base first block : ℕ) : LayerSchedule :=
  radixDerivativeSchedule q count base (base ^ (first + block % max cols 1))

/-- Row and spatial coordinate form one index into the parallel circuit bank. -/
abbrev stationarityGradientFamily (q rows cols count base first : ℕ) : LayerSchedule :=
  let family := stationarityGradientWorker q cols count base first
  parallelScheduleFamily family (rows * cols) (family 0).width (family 0).depth

/-- The zero layer of each arm receives the source coefficient prefix of its row. -/
def stationarityGradientLoad (q cols width wire : ℕ) : AddressedGate :=
  let p := stationarityGradientPrefix q
  let offset := wire % width
  if offset < p then .copy ((wire / width / cols) * p + offset) else .constant false

/-- Gather each arm's computed coefficients in a contiguous row-major prefix. -/
def stationarityGradientStore (q width wire : ℕ) : AddressedGate :=
  let p := stationarityGradientPrefix q
  .copy (wire / p * width + wire % p)

/-- Compute the family of partial derivatives of the deformed rows. -/
abbrev stationarityGradientBank (source : LayerSchedule) (q rows cols count base first : ℕ) :
    LayerSchedule :=
  let worker := stationarityGradientWorker q cols count base first 0
  (source.routeInto (stationarityGradientFamily q rows cols count base first)
    (stationarityGradientLoad q cols worker.width)).routeInto
      (bitSource ((rows * cols) * stationarityGradientPrefix q))
      (stationarityGradientStore q worker.width)

/-- Directories use bounded spatial-coordinate indices and binary radix shifts. -/
theorem stationarityGradientBank_directory {S : List Bool → LayerSchedule}
    {q rows cols count base first : List Bool → ℕ} (hS : LayerDirectory S)
    (hq : UnaryFn q) (hr : DirectoryNat rows) (hc : UnaryFn cols)
    (hn : DirectoryNat count) (hb : DirectoryNat base) (hf : UnaryFn first) :
    LayerDirectory (fun x => stationarityGradientBank (S x) (q x) (rows x) (cols x)
      (count x) (base x) (first x)) := by
  let W := DirectoryNat.twoPow hq
  let P := W.mul W
  let C := DirectoryNat.ofUnary hc
  let blocks := hr.mul C
  let cap := hc.max (UnaryFn.const 1)
  let capNat := DirectoryNat.ofUnary cap
  let worker := radixDerivativeScheduleDirectory hq hn hb (DirectoryNat.constant 0)
  have hFamily : LayerDirectory (fun x => stationarityGradientFamily (q x) (rows x) (cols x)
      (count x) (base x) (first x)) := by
    apply parallelScheduleFamilyDirectory blocks worker.width worker.depth
    intro shape block layer wire hshape hblock hl hw
    let naturalColumn := hblock.mod (capNat.comp hshape)
    have column : UnaryFn (fun x => block x % max (cols (shape x)) 1) :=
      (UnaryFn.fromBitsLE_min naturalColumn (cap.comp hshape)).of_eq (fun x => by
        rw [Nat.fromBitsLE_bits]
        exact min_eq_left (Nat.mod_lt _ (Nat.zero_lt_one.trans_le (le_max_right _ _))).le)
    let stride := (hb.comp hshape).powUnary ((hf.comp hshape).add column)
    exact (radixDerivativeScheduleDirectory (hq.comp hshape) (hn.comp hshape)
      (hb.comp hshape) stride).router id_mem_FP hl hw
  have hIn : DirectoryRouter (fun x _ wire => stationarityGradientLoad (q x) (cols x)
      (stationarityGradientWorker (q x) (cols x) (count x) (base x) (first x) 0).width wire) := by
    intro shape layer wire hshape _ hi
    let width := worker.width.comp hshape
    let p := P.comp hshape
    let offset := hi.mod width
    let row := (hi.div width).div (C.comp hshape)
    exact .branch (offset.lt p) (.copy ((row.mul p).add offset)) (.constant false)
  have hOut : DirectoryRouter (fun x _ wire => stationarityGradientStore (q x)
      (stationarityGradientWorker (q x) (cols x) (count x) (base x) (first x) 0).width wire) := by
    intro shape layer wire hshape _ hi
    let width := worker.width.comp hshape
    let p := P.comp hshape
    exact .copy (((hi.div p).mul width).add (hi.mod p))
  exact (hS.routeInto hFamily hIn).routeInto (LayerDirectory.source (blocks.mul P)) hOut

private theorem gradientWorker_depth (q cols count base first block : ℕ) :
    (stationarityGradientWorker q cols count base first block).depth = 3 + q * (2 * q + 9) := by
  change (0 + (1 + (productSchedule q).depth)) + (1 + 0) = _
  rw [productSchedule_depth]
  omega

private theorem gradientWorker_width (q cols count base first block : ℕ) :
    (stationarityGradientWorker q cols count base first block).width ≤ 2 ^ (4 * q + 4) := by
  let W := 2 ^ q
  change max (max (W * W) (W * (productSchedule q).width)) (W * W) ≤ _
  have hP : W * (productSchedule q).width ≤ 2 ^ (4 * q + 4) := by
    refine (Nat.mul_le_mul_left W (productSchedule_width_le q)).trans ?_
    change 2 ^ q * 2 ^ (3 * q + 4) ≤ _
    rw [← pow_add, show q + (3 * q + 4) = 4 * q + 4 by omega]
  have hW : W * W ≤ W * (productSchedule q).width :=
    Nat.mul_le_mul_left W (productSchedule q).resultCount_le
  exact max_le (max_le (hW.trans hP) hP) (hW.trans hP)

/-- The width is linear in the number of derivative arms and the depth is shared. -/
theorem stationarityGradientBank_resource (source : LayerSchedule) (q rows cols count base
    first : ℕ) :
    let S := stationarityGradientBank source q rows cols count base first
    S.literalCount = source.literalCount ∧
      S.resultCount = rows * cols * stationarityGradientPrefix q ∧
      S.depth = source.depth + (q * (2 * q + 9) + 5) ∧
      S.width ≤ max source.width (rows * cols * 2 ^ (4 * q + 4)) := by
  intro S
  let W := stationarityGradientWorker q cols count base first 0
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change (source.depth + (1 + W.depth)) + (1 + 0) = _
    rw [gradientWorker_depth]
    omega
  · change max (max source.width (rows * cols * W.width))
      (rows * cols * stationarityGradientPrefix q) ≤ _
    have hW := Nat.mul_le_mul_left (rows * cols) (gradientWorker_width q cols count base first 0)
    have hP : stationarityGradientPrefix q ≤ W.width := W.resultCount_le
    exact max_le (max_le (le_max_left _ _) (hW.trans (le_max_right _ _)))
      (((Nat.mul_le_mul_left (rows * cols) hP).trans hW).trans (le_max_right _ _))

end RelativizedClasses
