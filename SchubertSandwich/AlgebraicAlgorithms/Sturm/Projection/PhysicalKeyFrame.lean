import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.PhysicalKey
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Moment.MatchDirectory
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Guards

/-! # Preserve the query bank while generating packed keys -/

namespace RelativizedClasses

open Complexity

/-- Compute the identifier words and retain the full source frame behind the key circuit. -/
def sturmPhysicalKeyFrame (S : LayerSchedule) (q t c m : ℕ) (exponent : ℕ → ℕ → ℕ)
    (expected : SturmExpectedExponent) : LayerSchedule :=
  sturmCarryFrame S (sturmPhysicalKey (bitSource S.width) q t c m exponent expected) S.width
    AddressedGate.copy

/-- Keys come first; the active flags and Tarski words remain at shifted addresses. -/
def sturmPhysicalKeyRegisters (width t : ℕ) (E : SturmMomentRegisters) : SturmMomentRegisters where
  active row := width + E.active row
  queryBit row bit := row * 2 ^ t + bit
  wordBit query bit := width + E.wordBit query bit

/-- The physical key frame copies the source registers unchanged after the key circuit workspace. -/
theorem sturmPhysicalKeyFrame_retained (S : LayerSchedule) (q t c m : ℕ) (exponent : ℕ → ℕ → ℕ)
    (expected : SturmExpectedExponent) (input : Fin S.literalCount → Bool) (i : ℕ) :
    let W := sturmPhysicalKey (bitSource S.width) q t c m exponent expected
    let T := sturmPhysicalKeyFrame S q t c m exponent expected
    T.contents input T.depth (W.width + i) = S.contents input S.depth i :=
  sturmCarryFrame_copy input i

/-- With a unique key at each active row, the frame meets the moment-selector input conditions on
the computed identifiers. -/
theorem sturmPhysicalKeyFrame_input (S : LayerSchedule) {q t c m : ℕ} (hCapacity : 2 * m ≤ 2 ^ c)
    (exponent : ℕ → ℕ → ℕ) (expected : SturmExpectedExponent) (E : SturmMomentRegisters)
    (input : Fin S.literalCount → Bool) (active : Fin (2 ^ q) → Bool) (id : Fin (2 ^ q) → Fin
      (2 ^ t))
    (hActive : ∀ row, S.contents input S.depth (E.active row.val) = active row)
    (hKeys : ∀ row, active row = true →
      SturmUniqueKey expected m (fun b => S.contents input S.depth (exponent row.val b)) (id row)) :
    let W := sturmPhysicalKey (bitSource S.width) q t c m exponent expected
    let T := sturmPhysicalKeyFrame S q t c m exponent expected
    SturmMomentKeyReads (sturmPhysicalKeyRegisters W.width t E) (T.contents input T.depth)
      active id := by
  intro W T
  constructor
  · intro row
    exact (sturmPhysicalKeyFrame_retained S q t c m exponent expected input (E.active
      row.val)).trans (hActive row)
  · intro row hr bit hb
    let V := bitSource S.width
    let args : Fin V.literalCount → Bool := fun j => S.contents input S.depth j.val
    let k : Fin (2 ^ t) := ⟨bit, hb.trans Nat.lt_two_pow_self⟩
    refine (sturmCarryFrame_read S W S.width AddressedGate.copy input
      ⟨row.val * 2 ^ t + k.val, block_address_lt row k⟩).trans ?_
    have hs : V.contents args V.depth = S.contents input S.depth := sturmCopySource_contents S input
    have h : SturmUniqueKey expected m (fun b => V.contents args V.depth (exponent row.val b))
      (id row) := by
      rw [hs]
      exact hKeys row hr
    exact sturmPhysicalKey_eval V hCapacity exponent expected args row k (id row) h

/-- The physical key frame with its retained source has a polynomial-time directory. -/
theorem sturmPhysicalKeyFrameDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q t c m : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) (hc : UnaryFn c)
      (hm : DirectoryNat m)
    {exponent : List Bool → ℕ → ℕ → ℕ} (hE : SturmExponentAddress exponent)
    {expected : List Bool → SturmExpectedExponent} (hX : SturmExpectedExponentDirectory expected) :
    LayerDirectory (fun x => sturmPhysicalKeyFrame (S x) (q x) (t x) (c x) (m x) (exponent x)
      (expected x)) :=
  hS.routeCarryAlong (sturmPhysicalKeyDirectory (LayerDirectory.source hS.width) hq ht hc hm hE hX)
    hS.width (fun _ _ hw => .copy hw) (fun _ _ hw => .copy hw)

/-- The moment-register layout with computed physical keys has a polynomial-time directory after
shifting the source addresses. -/
theorem sturmPhysicalKeyRegistersDirectory {width : List Bool → ℕ} (hw : DirectoryNat width)
    {t : List Bool → ℕ} (ht : UnaryFn t)
    {E : List Bool → SturmMomentRegisters} (hE : SturmMomentRegisterDirectory E) :
    SturmMomentRegisterDirectory (fun x => sturmPhysicalKeyRegisters (width x) (t x) (E x)) := by
  constructor
  · intro shape row hShape hRow
    exact (hw.comp hShape).add (hE.active hShape hRow)
  · intro shape row bit hShape hRow hBit
    exact (hRow.mul ((DirectoryNat.twoPow ht).comp hShape)).add hBit
  · intro shape query bit hShape hQuery hBit
    exact (hw.comp hShape).add (hE.wordBit hShape hQuery hBit)

end RelativizedClasses
