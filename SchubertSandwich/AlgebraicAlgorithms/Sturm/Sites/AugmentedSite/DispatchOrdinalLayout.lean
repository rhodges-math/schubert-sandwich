import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchAddressDir
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchDirectory

/-! # The compact physical circuit selected by a numerical site address -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The decoded arm and three positions supply all fields of the physical site dispatcher. -/
theorem sturmSiteOrdinalFields_directory {cap address : List Bool → ℕ}
    (hCap : DirectoryNat cap) (hAddress : DirectoryNat address) :
    SturmSiteFieldDirectory (fun x => sturmSiteOrdinalFields (cap x) (address x)) := by
  obtain ⟨_, hArm, _, hPosition, hFlag⟩ := sturmSiteOrdinalParts_directory hCap hAddress
  let tags := sturmSiteOrdinalTags_directory hCap hAddress
  let arm := sturmSiteOrdinalDigit_directory hCap hArm 2
  let position := sturmSiteOrdinalDigit_directory hCap hPosition 3
  have hZero : FPPred (fun x => (sturmSiteOrdinalFields (cap x) (address x)).secondZero = true) :=
    (hFlag.eq (.constant 1)).of_iff (fun x => by simp [sturmSiteOrdinalFields])
  exact ⟨tags.root, tags.derivative, tags.squarefree, tags.test, arm 0, arm 1,
    position 0, position 1, position 2, hZero⟩


/-- A site ordinal selects the appropriate coefficient circuit on a prepared row packet. -/
abbrev sturmSiteOrdinalSchedule (S : LayerSchedule) (q count ec width cap address : ℕ)
    (rows : Fin 7 → SturmRowPrefixLayout) : LayerSchedule :=
  sturmSiteDispatchSchedule S q count ec width (sturmSiteOrdinalFields cap address) rows
    (sturmSiteOrdinalKind cap address).val

/-- The ordinal-driven site schedule has a polynomial-time directory given the seven row layouts. -/
theorem sturmSiteOrdinalSchedule_directory {S : List Bool → LayerSchedule}
    {q count ec width cap address : List Bool → ℕ} {rows : List Bool → Fin 7 → SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hc : DirectoryNat count) (he : DirectoryNat ec)
    (hw : DirectoryNat width) (hCap : DirectoryNat cap) (hi : DirectoryNat address)
    (hRows : ∀ i : Fin 7, SturmRowPrefixLayout.Directory (fun x => rows x i)) :
    LayerDirectory (fun x => sturmSiteOrdinalSchedule (S x) (q x) (count x) (ec x) (width x)
      (cap x) (address x) (rows x)) :=
  sturmSiteDispatchSchedule_directory hS hq hc he hw (sturmSiteOrdinalFields_directory hCap hi)
    hRows (sturmSiteOrdinalKind_directory hCap hi)

end RelativizedClasses
