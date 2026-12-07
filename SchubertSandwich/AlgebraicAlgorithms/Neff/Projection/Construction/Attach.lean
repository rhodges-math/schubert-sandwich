import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.InputRead

/-! # Attach a split arm to an exact normalized coefficient source -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- One routing layer supplies the normalized seed to the split circuit. -/
abbrev neffProjectionAttach (A B : LayerSchedule) (q numBase stride denBase : ℕ) : LayerSchedule :=
  A.routeInto B (neffProjectionInputGate q numBase stride denBase)

/-- Describe the attached split circuit using the coefficient offset, stride, and denominator
offset. -/
theorem neffProjectionAttach_directory {A B : List Bool → LayerSchedule} (hA : LayerDirectory A)
    (hB : LayerDirectory B) {q numBase stride denBase : List Bool → ℕ} (hq : UnaryFn q)
    (hn : DirectoryNat numBase) (hs : DirectoryNat stride) (hd : DirectoryNat denBase) :
    LayerDirectory (fun x => neffProjectionAttach (A x) (B x) (q x) (numBase x) (stride x)
      (denBase x)) := by
  apply hA.routeInto hB
  intro shape layer wire hshape _ hw
  exact neffProjectionInputGate_directory (hq.comp hshape) (hn.comp hshape) (hs.comp hshape)
    (hd.comp hshape) hw

/-- The attached circuit sees the exact common-denominator seed. -/
theorem neffProjectionAttach_contents {q numBase stride denBase denominator : ℕ}
    (A B : LayerSchedule) (hLiteral : B.literalCount = scaledPolynomialRecordWidth q)
    (input : Fin A.literalCount → Bool) (p : Polynomial ℤ) (hDen : 0 < denominator)
    (hNum : ∀ (i bit : Fin (2 ^ q)), A.contents input A.depth (numBase + (i.val * stride +
      bit.val)) =
      modularBit (p.coeff i.val : Word q) bit)
    (hDenominator : ∀ bit : Fin (2 ^ q), A.contents input A.depth (denBase + bit.val) =
      modularBit (denominator : Word q) bit) :
    let C := neffProjectionAttach A B q numBase stride denBase
    C.contents input C.depth =
      B.contents (fun k => scaledPolynomialRecordBits (neffRealSplitSeed p denominator hDen)
        (Fin.cast hLiteral k))
        B.depth := by
  intro C
  have hArgs : (fun k : Fin B.literalCount =>
      (neffProjectionInputGate q numBase stride denBase k.val).eval (A.contents input A.depth)) =
      fun k => scaledPolynomialRecordBits (neffRealSplitSeed p denominator hDen) (Fin.cast
        hLiteral k) := by
    funext k
    exact neffProjectionInputGate_pack p hDen (A.contents input A.depth) hNum hDenominator
      (Fin.cast hLiteral k)
  change (A.routeInto B (neffProjectionInputGate q numBase stride denBase)).contents input
    C.depth = _
  rw [LayerSchedule.routeInto_contents, hArgs]

end RelativizedClasses
