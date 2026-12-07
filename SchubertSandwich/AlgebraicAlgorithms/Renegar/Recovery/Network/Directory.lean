import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Network.Core
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Merge.Directory

/-! # Compact gate addresses for the indexed tensor circuit -/

namespace RelativizedClasses

open Complexity

/-- A recovery pair at an addressed merge level and position has a polynomial-time directory. -/
theorem recoveryNetworkPairDirectory {q slots aux t c m D wordStart k j : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn t) (hc : UnaryFn c) (hk : UnaryFn k)
    (hs : DirectoryNat slots) (ha : DirectoryNat aux) (hm : DirectoryNat m) (hD : DirectoryNat D)
    (hWord : DirectoryNat wordStart) (hj : DirectoryNat j) :
    LayerDirectory (fun x => recoveryNetworkPair (q x) (slots x) (aux x) (t x) (c x) (m x) (D x)
      (wordStart x) (k x) (j x)) := by
  let two := DirectoryNat.constant 2
  let K := DirectoryNat.twoPow hk
  let bits := K.mul two
  let first := (two.mul hj).mul K
  exact recoveryTensorPairDirectory (L := fun x => recoveryPairLayout (q x) (k x) (slots x) (aux x))
    hq hk ht hc hs bits bits ha hm hD first hWord


private theorem recoveryPairRouter_of_directories {pair : List Bool → ℕ → LayerSchedule}
    (h : ∀ {shape : List Bool → List Bool} {block : List Bool → ℕ},
      shape ∈ FP → DirectoryNat block → LayerDirectory (fun x => pair (shape x) (block x))) :
    SignMergePairRouter pair := by
  intro shape block layer wire hs hb hl hw
  exact (h hs hb).router (shape := id) (layer := layer) (wire := wire) id_mem_FP hl hw

/-- The gate router for any pair at a given recovery level is polynomial-time computable from the
compact addresses. -/
theorem recoveryNetworkPairRouter {q slots aux t c m D wordStart k : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn t) (hc : UnaryFn c) (hk : UnaryFn k)
    (hs : DirectoryNat slots) (ha : DirectoryNat aux) (hm : DirectoryNat m) (hD : DirectoryNat D)
    (hWord : DirectoryNat wordStart) : SignMergePairRouter (fun x =>
      recoveryNetworkPair (q x) (slots x) (aux x) (t x) (c x) (m x) (D x) (wordStart x) (k x)) := by
  let pair := fun x => recoveryNetworkPair (q x) (slots x) (aux x) (t x) (c x) (m x) (D x)
    (wordStart x) (k x)
  apply recoveryPairRouter_of_directories (pair := pair)
  intro shape block hShape hBlock
  exact recoveryNetworkPairDirectory (hq.comp hShape) (ht.comp hShape) (hc.comp hShape)
    (hk.comp hShape)
    (hs.comp hShape) (ha.comp hShape) (hm.comp hShape) (hD.comp hShape) (hWord.comp hShape) hBlock

end RelativizedClasses
