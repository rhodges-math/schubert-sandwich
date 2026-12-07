import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.EndpointAddress.Core
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.QueryWordBank
import SchubertSandwich.AlgebraicAlgorithms.Algebra.UnaryExponentDirectory

/-! # Compact directories for the endpoint arm addresses -/

namespace RelativizedClasses

open Complexity

/-- The mixed-radix site calculation uses only binary arithmetic on its address fields. -/
theorem sturmEndpointSiteAddress_directory {e key arm kind u v w flag : List Bool → ℕ}
    (he : UnaryFn e) (hk : DirectoryNat key) (ha : DirectoryNat arm) (hKind : DirectoryNat kind)
    (hu : DirectoryNat u) (hv : DirectoryNat v) (hw : DirectoryNat w) (hf : DirectoryNat flag) :
    DirectoryNat (fun x => sturmEndpointSiteAddress (e x) (key x) (arm x) (kind x)
      (u x) (v x) (w x) (flag x)) := by
  let N := DirectoryNat.twoPow he
  let tail := (N.powUnary (.const 3)).mul (.constant 2)
  let armStride := (DirectoryNat.constant 13).mul tail
  let tagStride := (N.powUnary (.const 2)).mul armStride
  let localIndex := (((hu.mul N).add hv).mul N).add hw
  let blockIndex := (((hk.div (.constant 4)).mul tagStride).add (ha.mul armStride)).add
    (hKind.mul tail)
  exact (blockIndex.add (localIndex.mul (.constant 2))).add hf

/-- Each endpoint field has a compact address even when its arguments are given on demand. -/
theorem sturmEndpointAddressColumns_directory {e start key arm : List Bool → ℕ}
    (he : UnaryFn e) (hs : DirectoryNat start) (hk : DirectoryNat key) (ha : DirectoryNat arm) :
    SturmEndpointColumnDirectory (fun x => sturmEndpointAddressColumns (e x) (start x) (key x)
      (arm x)) := by
  let N := DirectoryNat.twoPow he
  let m := ha.div N
  have column {kind : ℕ} {u v w : List Bool → ℕ}
      (hu : DirectoryNat u) (hv : DirectoryNat v) (hw : DirectoryNat w) :
      DirectoryNat (fun x => start x + sturmEndpointSiteAddress (e x) (key x) (arm x) kind
        (u x) (v x) (w x) 0) :=
    hs.add (sturmEndpointSiteAddress_directory he hk ha (.constant kind) hu hv hw (.constant 0))
  have digit {kind : ℕ} : SturmBitAddress (fun x j => start x +
      sturmEndpointSiteAddress (e x) (key x) (arm x) kind (j % 2 ^ e x) (arm x / 2 ^ e x)
        (arm x / 2 ^ e x) 0) := by
    intro shape j hshape hj
    let n := N.comp hshape
    let row := m.comp hshape
    exact (hs.comp hshape).add (sturmEndpointSiteAddress_directory
      (he.comp hshape) (hk.comp hshape) (ha.comp hshape) (.constant kind)
      (hj.mod n) row row (.constant 0))
  refine ⟨digit, digit, digit, column m m m, column m m m, ?_⟩
  intro shape u v w hshape hu hv hw
  let n := N.comp hshape
  exact (hs.comp hshape).add (sturmEndpointSiteAddress_directory
    (he.comp hshape) (hk.comp hshape) (ha.comp hshape) (.constant 12)
    (hu.mod n) (hv.mod n) (hw.mod n) (.constant 0))

/-- The keyed terminal circuit can request any prep tag and terminal degree arm compactly. -/
theorem sturmEndpointAddressColumns_indexed {e start : List Bool → ℕ}
    (he : UnaryFn e) (hs : DirectoryNat start) :
    SturmIndexedQueryColumns (fun x => sturmEndpointAddressColumns (e x) (start x)) := by
  intro shape key arm hshape hk ha
  exact sturmEndpointAddressColumns_directory (he.comp hshape) (hs.comp hshape) hk ha

end RelativizedClasses
