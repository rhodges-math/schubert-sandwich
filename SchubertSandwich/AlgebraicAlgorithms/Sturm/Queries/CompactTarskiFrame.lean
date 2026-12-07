import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.CompactTarskiQueryBank

/-! # Retain the candidate matrix beside the contiguous Tarski words -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- Run the compact query bank and carry the source registers after its workspace. -/
def sturmCompactQueryWordFrame (S : LayerSchedule) (e q t base : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) : LayerSchedule :=
  sturmCarryFrame S (sturmCompactQueryWordBank (bitSource S.width) e q t base columns)
    S.width AddressedGate.copy

/-- The source register at `i` is preserved at `W.width + i`, where `W` is the compact query
bank. -/
theorem sturmCompactQueryWordFrame_retained (S : LayerSchedule) (e q t base : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) (input : Fin S.literalCount → Bool) (i : ℕ) :
    let W := sturmCompactQueryWordBank (bitSource S.width) e q t base columns
    let T := sturmCompactQueryWordFrame S e q t base columns
    T.contents input T.depth (W.width + i) = S.contents input S.depth i :=
  sturmCarryFrame_copy input i

/-- Reading bit `bit` at `query * 2^q + bit` gives the determinant Tarski query on the given
endpoint signs and degree bounds. -/
theorem sturmCompactQueryWordFrame_tarskiRead {R : Type*} [CommRing R] (f : R →+* ℝ) (a g
    : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hg : f g.denominator ≠ 0) (hp : a.specialize f ≠ 0)
    (S : LayerSchedule) (e q t base : ℕ) (columns : ℕ → ℕ → SturmEndpointColumns)
    (input : Fin S.literalCount → Bool) (query : Fin (2 ^ t)) (bit : Fin (2 ^ q)) :
    let p := a.specialize f
    let test := g.specialize f
    let tags := SymbolicSturmRow.tarskiTags p test
    let left := a.tarskiFirst g tags
    let right := a.tarskiSecond g tags
    let T := sturmCompactQueryWordFrame S e q t base columns
    (∀ arm : Fin (2 ^ (e + e)), SturmEndpointSignReads f left right (arm.val / 2 ^ e)
      (arm.val % 2 ^ e)
      (2 ^ e) (columns query.val arm.val) (S.contents input S.depth) base) →
    (left.specialize f).natDegree < 2 ^ e → (right.specialize f).natDegree < 2 ^ e →
    T.contents input T.depth (query.val * 2 ^ q + bit.val) =
      modularBit (determinantRealQuery p test : ZMod (2 ^ (2 ^ q))) bit := by
  intro p test tags left right T h hLeft hRight
  let V := bitSource S.width
  let args : Fin V.literalCount → Bool := fun i => S.contents input S.depth i.val
  let W := sturmCompactQueryWordBank V e q t base columns
  let j : Fin W.resultCount := ⟨query.val * 2 ^ q + bit.val, block_address_lt query bit⟩
  have hOld : V.contents args V.depth = S.contents input S.depth := sturmCopySource_contents S input
  refine (sturmCarryFrame_read S W S.width AddressedGate.copy input j).trans
    ((W.eval_eq_contents args j).trans ?_)
  apply sturmCompactQueryWordBank_tarskiRead f a g ha hg hp V e q t base columns args query bit
  · intro arm
    rw [hOld]
    exact h arm
  · exact hLeft
  · exact hRight

/-- Combine the compact query-bank directory with the copies that retain the source registers. -/
theorem sturmCompactQueryWordFrameDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {e q t base : List Bool → ℕ} (he : UnaryFn e) (hq : UnaryFn q) (ht : UnaryFn t)
    (hb : DirectoryNat base) {columns : List Bool → ℕ → ℕ → SturmEndpointColumns}
    (hC : SturmIndexedQueryColumns columns) :
    LayerDirectory (fun x => sturmCompactQueryWordFrame (S x) (e x) (q x) (t x) (base x)
      (columns x)) :=
  hS.routeCarryAlong (sturmCompactQueryWordBankDirectory (LayerDirectory.source hS.width)
    he hq ht hb hC)
    hS.width (fun _ _ hw => .copy hw) (fun _ _ hw => .copy hw)

/-- The frame allocates the query-bank workspace followed by the original source width. -/
theorem sturmCompactQueryWordFrame_width (S : LayerSchedule) (e q t base : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) :
    (sturmCompactQueryWordFrame S e q t base columns).width =
      (sturmCompactQueryWordBank (bitSource S.width) e q t base columns).width + S.width :=
  max_eq_right (Nat.le_add_left _ _)

/-- The frame depth is the source depth plus the query-bank depth and one routing layer. -/
theorem sturmCompactQueryWordFrame_depth (S : LayerSchedule) (e q t base : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) :
    (sturmCompactQueryWordFrame S e q t base columns).depth =
      S.depth + (sturmCompactQueryWordBank (bitSource S.width) e q t base columns).depth + 1 := by
  let W := sturmCompactQueryWordBank (bitSource S.width) e q t base columns
  change S.depth + (1 + W.depth) = S.depth + W.depth + 1
  omega

end RelativizedClasses
