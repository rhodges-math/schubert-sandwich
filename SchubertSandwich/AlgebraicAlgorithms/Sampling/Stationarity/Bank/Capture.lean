import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Bank.Read

/-! # Preserve selected source registers through deformation and objective insertion -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Supply the deformation from a full copy of the preceding register array. -/
noncomputable abbrev samplingObjectiveTail (sourceWidth q m n d radix address : ℕ) :
    LayerSchedule :=
  samplingObjectiveBank (samplingDeformationBank (bitSource sourceWidth) q m n d radix address)
    q n d radix

/-- The carry route can save raw atom coefficients before the deformation overwrites them. -/
noncomputable abbrev samplingObjectiveCapture (source : LayerSchedule)
    (q m n d radix address extra : ℕ) (save : ℕ → AddressedGate) : LayerSchedule :=
  let T := samplingObjectiveTail source.width q m n d radix address
  source.routeInto (T.carryAlong extra) (T.carryRoute AddressedGate.copy save)

/-- A bit source filled from a terminal register array reproduces every read, including padding. -/
private theorem copiedRegisters_eq (source : LayerSchedule)
    (input : Fin source.literalCount → Bool) :
    let literal := fun i : Fin source.width => source.contents input source.depth i.val
    (bitSource source.width).contents literal 0 = source.contents input source.depth := by
  intro literal
  funext wire
  by_cases h : wire < source.width
  · exact bitSource_contents literal ⟨wire, h⟩
  · exact (contents_zero_outside (bitSource source.width) literal 0 wire h).trans
      (contents_zero_outside source input source.depth wire h).symm

/-- Saving the initial atom bits leaves the exact objective and deformation rows intact. -/
theorem samplingObjectiveCapture_fullPrefix {source : LayerSchedule} {q k m n d radix D extra : ℕ}
    (hb : 1 < radix) (hSpatial : n ≤ k) (input : Fin source.literalCount → Bool)
    (g : Fin m → MvPolynomial (Fin k) ℤ)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial radix (g i))) (hDegree : ∀ i, (g i).totalDegree ≤ D)
    (hRadix : max (D + 1) d + 1 < radix) (s : SamplingShape m n d)
    (t : SamplingProjectionAddress m n d) (save : ℕ → AddressedGate)
    (row : Fin (n + 2)) (pos : Fin (2 ^ q * 2 ^ q)) :
    let address := ((samplingProjectionOrdinal m n d).index (s, t)).val
    let S := samplingObjectiveCapture source q m n d radix address extra save
    S.contents input S.depth (row.val * (2 ^ q * 2 ^ q) + pos.val) =
      polynomialPrefixBits (radixWordPolynomial radix
        (Fin.cases (samplingObjectivePolynomial hSpatial d)
          (samplingDeformationPolynomial hSpatial g s) row)) pos := by
  intro address S
  let T := samplingObjectiveTail source.width q m n d radix address
  let literal := fun i : Fin source.width => source.contents input source.depth i.val
  have hLiteral : SamplingLiftCoefficientReader q ((bitSource source.width).contents literal 0)
      (fun i => radixPolynomial radix (g i)) := (copiedRegisters_eq source input).symm ▸ hRead
  have hAddr : row.val * (2 ^ q * 2 ^ q) + pos.val < T.width :=
    (block_address_lt row pos).trans_le (le_max_right _ _)
  let R := T.carryRoute AddressedGate.copy save
  change (source.routeInto (T.carryAlong extra) R).contents input
    (source.routeInto (T.carryAlong extra) R).depth _ = _
  rw [show R = T.carryRoute AddressedGate.copy save from rfl,
    LayerSchedule.routeCarryAlong_contents, LayerSchedule.carryAlong_core _ _ _ hAddr]
  exact samplingObjectiveDeformation_fullPrefix (source := bitSource source.width)
    hb hSpatial literal g hLiteral hDegree hRadix s t row pos

/-- The suffix starts after the tail's full register array and reads the original source stage. -/
theorem samplingObjectiveCapture_saved {source : LayerSchedule}
    (q m n d radix address extra : ℕ) (save : ℕ → AddressedGate)
    (input : Fin source.literalCount → Bool) (i : Fin extra) :
    let T := samplingObjectiveTail source.width q m n d radix address
    let S := samplingObjectiveCapture source q m n d radix address extra save
    S.contents input S.depth (T.width + i.val) =
      (save i.val).eval (source.contents input source.depth) := by
  intro T S
  let R := T.carryRoute AddressedGate.copy save
  change (source.routeInto (T.carryAlong extra) R).contents input
    (source.routeInto (T.carryAlong extra) R).depth (T.width + i.val) = _
  rw [show R = T.carryRoute AddressedGate.copy save from rfl,
    LayerSchedule.routeCarryAlong_contents, LayerSchedule.carryAlong_retained _ _ _ le_rfl]

/-- With the original atom prefix selected for saving, each saved coefficient has its old address
relative to the suffix. -/
theorem samplingObjectiveCapture_atomPrefix {source : LayerSchedule} {q m n d radix address : ℕ}
    (input : Fin source.literalCount → Bool) (p : Fin m → Polynomial ℤ)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth) p)
    (atom : Fin m) (slot bit : Fin (2 ^ q)) :
    let T := samplingObjectiveTail source.width q m n d radix address
    let S := samplingObjectiveCapture source q m n d radix address
      (m * (2 ^ q * 2 ^ q)) AddressedGate.copy
    S.contents input S.depth
      (T.width + (atom.val * (2 ^ q * 2 ^ q) + (slot.val * 2 ^ q + bit.val))) =
      modularBit ((p atom).coeff slot.val : ZMod (2 ^ (2 ^ q))) bit := by
  let i : Fin (m * (2 ^ q * 2 ^ q)) :=
    ⟨atom.val * (2 ^ q * 2 ^ q) + (polynomialPrefixAddress slot bit).val,
      block_address_lt atom (polynomialPrefixAddress slot bit)⟩
  exact (samplingObjectiveCapture_saved q m n d radix address _ AddressedGate.copy input i).trans
    (hRead atom slot bit)

/-- Capturing the original atom registers keeps compact directory access. -/
theorem samplingObjectiveCapture_directory {source : List Bool → LayerSchedule}
    {q m n d radix address extra A : List Bool → ℕ} {save : List Bool → ℕ → AddressedGate}
    (hs : LayerDirectory source) (hq : UnaryFn q) (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) (hB : DirectoryNat radix) (ha : DirectoryNat address) (hA : UnaryFn A)
    (hBound : ∀ x, 6 * m x + 3 ≤ 2 ^ A x) (he : DirectoryNat extra)
    (hSave : DirectoryRouter (fun shape _ wire => save shape wire)) :
    LayerDirectory (fun shape =>
      samplingObjectiveCapture (source shape) (q shape) (m shape) (n shape) (d shape)
        (radix shape) (address shape) (extra shape) (save shape)) := by
  let deformation := samplingDeformationBank_directory (LayerDirectory.source hs.width)
    hq hm hn hd hB ha hA hBound
  let tail := samplingObjectiveBank_directory deformation hq hn hd hB
  exact hs.routeCarryAlong tail he (fun _ _ hi => DirectoryGate.copy hi) hSave

end RelativizedClasses
