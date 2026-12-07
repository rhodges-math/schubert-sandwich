import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Preprocess.Directory
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadSelect
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Guards

/-! # Keep the previous row and choose the one valid endpoint word -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Compute all preprocessing flags and retain the original source columns. -/
def sturmPreprocessFrame (S : LayerSchedule) (e base columnStart : ℕ) : LayerSchedule :=
  sturmCarryFrame S (sturmPreprocessFlags (bitSource S.width) e base columnStart) S.width
    AddressedGate.copy

/-- The source registers appear unchanged after the preprocessing flag workspace. -/
theorem sturmPreprocessFrame_retained (S : LayerSchedule) (e base columnStart : ℕ)
    (input : Fin S.literalCount → Bool) (i : ℕ) :
    let W := sturmPreprocessFlags (bitSource S.width) e base columnStart
    let T := sturmPreprocessFrame S e base columnStart
    T.contents input T.depth (W.width + i) = S.contents input S.depth i :=
  sturmCarryFrame_copy input i

/-- The flag in the frame at a key's address records acceptance of that key on the packed projection
data. -/
theorem sturmPreprocessFrame_flag (S : LayerSchedule) {e : ℕ} (base columnStart : ℕ)
    (input : Fin S.literalCount → Bool) (key : SturmPreprocessKey e) :
    let T := sturmPreprocessFrame S e base columnStart
    T.contents input T.depth (sturmPreprocessKeyAddress key).val =
      @decide (SturmPreprocessAccept key (sturmPreprocessPresent base columnStart key (S.contents
        input S.depth)))
        (Classical.propDecidable _) := by
  intro T
  let V := bitSource S.width
  let W := sturmPreprocessFlags V e base columnStart
  let args : Fin V.literalCount → Bool := fun i => S.contents input S.depth i.val
  have hOld : V.contents args V.depth = S.contents input S.depth := sturmCopySource_contents S input
  refine (sturmCarryFrame_read S W S.width AddressedGate.copy input (sturmPreprocessKeyAddress
    key)).trans ?_
  refine (sturmPreprocessFlags_eval V base columnStart args key).trans ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [hOld]

/-- Take the key component of the wire address modulo the key count. -/
abbrev sturmPreprocessFlagAddress (e wire : ℕ) : ℕ := wire % 2 ^ sturmPreprocessKeyExponent e

/-- Use the key and bit components of a wire address to locate the designated source endpoint
bit. -/
abbrev sturmPreprocessWordAddress (e start : ℕ) (endpointBit : ℕ → ℕ → ℕ) (wire : ℕ) : ℕ :=
  let count := 2 ^ sturmPreprocessKeyExponent e
  start + endpointBit (wire % count) (wire / count)

/-- A bank of speculative words is gated by its corresponding verified preprocessing records. -/
def sturmPreprocessSelect (S : LayerSchedule) (e q base columnStart : ℕ)
    (endpointBit : ℕ → ℕ → ℕ) : LayerSchedule :=
  let W := sturmPreprocessFlags (bitSource S.width) e base columnStart
  let T := sturmPreprocessFrame S e base columnStart
  let flag := sturmPreprocessFlagAddress e
  sturmSelectionSchedule T (sturmPreprocessKeyExponent e) (2 ^ q) flag flag flag
    (sturmPreprocessWordAddress e W.width endpointBit)

/-- A selected word bit is the disjunction of the corresponding endpoint bits of all passing
preprocessing keys. -/
theorem sturmPreprocessSelect_eval (S : LayerSchedule) (e q base columnStart : ℕ)
    (endpointBit : ℕ → ℕ → ℕ) (input : Fin S.literalCount → Bool) (bit : Fin (2 ^ q)) :
    let read := S.contents input S.depth
    (sturmPreprocessSelect S e q base columnStart endpointBit).circuit.eval input bit =
      @decide (∃ j : Fin (2 ^ sturmPreprocessKeyExponent e),
        let key := sturmPreprocessKeyAt e j
        SturmPreprocessAccept key (sturmPreprocessPresent base columnStart key read) ∧
          read (endpointBit j.val bit.val) = true) (Classical.propDecidable _) := by
  intro read
  let W := sturmPreprocessFlags (bitSource S.width) e base columnStart
  let T := sturmPreprocessFrame S e base columnStart
  let flag := sturmPreprocessFlagAddress e
  let word := sturmPreprocessWordAddress e W.width endpointBit
  refine (sturmSelectionSchedule_eval (S := T) (p := sturmPreprocessKeyExponent e) flag flag flag
    word input bit).trans ?_
  have hFlag (j : Fin (2 ^ sturmPreprocessKeyExponent e)) :
      T.contents input T.depth (flag (bit.val * 2 ^ sturmPreprocessKeyExponent e + j.val)) =
        @decide (SturmPreprocessAccept (sturmPreprocessKeyAt e j)
          (sturmPreprocessPresent base columnStart (sturmPreprocessKeyAt e j) read))
            (Classical.propDecidable _) := by
    have he : flag (bit.val * 2 ^ sturmPreprocessKeyExponent e + j.val) = j.val :=
      block_address_mod bit j
    rw [he]
    simpa only [sturmPreprocessKeyAddress_at] using
      sturmPreprocessFrame_flag S base columnStart input (sturmPreprocessKeyAt e j)
  have hWord (j : Fin (2 ^ sturmPreprocessKeyExponent e)) : T.contents input T.depth (word
    (bit.val * 2 ^ sturmPreprocessKeyExponent e + j.val)) =
      read (endpointBit j.val bit.val) := by
    unfold word sturmPreprocessWordAddress
    dsimp only
    rw [block_address_mod bit j, block_address_div bit j]
    exact sturmPreprocessFrame_retained S e base columnStart input _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, hFlag, hWord]
  constructor
  · rintro ⟨j, he, _, _, hw⟩
    exact ⟨j, he, hw⟩
  · rintro ⟨j, he, hw⟩
    exact ⟨j, he, he, he, hw⟩

/-- The preprocessing selector has a polynomial-time directory given the endpoint word addresses. -/
theorem sturmPreprocessSelectDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {e q base columnStart : List Bool → ℕ} (he : UnaryFn e) (hq : UnaryFn q)
    (hb : DirectoryNat base) (hc : DirectoryNat columnStart)
    {endpointBit : List Bool → ℕ → ℕ → ℕ}
    (hWord : ∀ {shape : List Bool → List Bool} {key bit : List Bool → ℕ},
      shape ∈ FP → DirectoryNat key → DirectoryNat bit →
        DirectoryNat (fun x => endpointBit (shape x) (key x) (bit x))) :
    LayerDirectory (fun x => sturmPreprocessSelect (S x) (e x) (q x) (base x) (columnStart x)
      (endpointBit x)) := by
  let exp := (he.mul (.const 8)).add (.const 3)
  let count := DirectoryNat.twoPow exp
  let W := sturmPreprocessFlagsDirectory (LayerDirectory.source hS.width) he hb hc
  have F : LayerDirectory (fun x => sturmPreprocessFrame (S x) (e x) (base x) (columnStart x)) :=
    hS.routeCarryAlong W hS.width (fun _ _ hi => .copy hi) (fun _ _ hi => .copy hi)
  have hFlag : SturmBitAddress (fun x => sturmPreprocessFlagAddress (e x)) :=
    fun hs hw => hw.mod (count.comp hs)
  have hBit : SturmBitAddress (fun x => sturmPreprocessWordAddress (e x)
      (sturmPreprocessFlags (bitSource (S x).width) (e x) (base x) (columnStart x)).width
        (endpointBit x)) := by
    intro shape wire hs hw
    let k := count.comp hs
    exact (W.width.comp hs).add (hWord hs (hw.mod k) (hw.div k))
  exact sturmSelectionScheduleDirectory F exp (DirectoryNat.twoPow hq) hFlag hFlag hFlag hBit

/-- The preprocessing selector adds the degree exponent, key exponent and nine layers to the source
depth. -/
theorem sturmPreprocessSelect_depth (S : LayerSchedule) (e q base columnStart : ℕ)
    (endpointBit : ℕ → ℕ → ℕ) :
    (sturmPreprocessSelect S e q base columnStart endpointBit).depth =
      S.depth + e + sturmPreprocessKeyExponent e + 9 := by
  let W := sturmPreprocessFlags (bitSource S.width) e base columnStart
  have hW : W.depth = e + 5 := by
    simpa only [show (bitSource S.width).depth = 0 from rfl, Nat.zero_add] using
      sturmPreprocessFlags_depth (bitSource S.width) e base columnStart
  change S.depth + (1 + W.depth) + (1 + 0) + (1 + sturmPreprocessKeyExponent e) + (1 + 0) = _
  omega

/-- The preprocessing selector workspace is determined by the flag bank width, key count and output
word size. -/
theorem sturmPreprocessSelect_width (S : LayerSchedule) (e q base columnStart : ℕ)
    (endpointBit : ℕ → ℕ → ℕ) :
    let W := sturmPreprocessFlags (bitSource S.width) e base columnStart
    (sturmPreprocessSelect S e q base columnStart endpointBit).width =
      max (W.width + S.width) (2 * (2 ^ q * 2 ^ sturmPreprocessKeyExponent e)) := by
  intro W
  let bits := 2 ^ q
  let entries := bits * 2 ^ sturmPreprocessKeyExponent e
  let carry := W.width + S.width
  change max (max (max (max S.width carry) (2 * entries)) entries) bits = max carry (2 * entries)
  have hKeep : entries ≤ max carry (2 * entries) := (by omega : entries ≤ 2 * entries).trans
    (le_max_right _ _)
  have hBits : bits ≤ entries := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [max_eq_right (Nat.le_add_left _ _), max_eq_left hKeep, max_eq_left (hBits.trans hKeep)]

end RelativizedClasses
