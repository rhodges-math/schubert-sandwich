import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.EndpointAddress.Core
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.AugmentedEndpoints

/-! # The numerical terminal columns realize the symbolic endpoint selectors -/

namespace RelativizedClasses

open PolynomialSystems

/-- Every field agrees with the symbolic projection ordinal on a bounded degree arm. -/
theorem sturmEndpointAddressColumns_eq {e : ℕ} (start : ℕ) (key : SturmPreprocessKey e)
    (m n : Fin (2 ^ e)) :
    sturmEndpointAddressColumns e start (sturmPreprocessKeyAddress key).val (m.val * 2 ^ e
      + n.val) =
      augmentedSturmEndpointColumns (Nat.two_pow_pos e)
        (fun site => start + ((sturmProjectionSiteOrdinal (2 ^ e)).index site).val) key.1 m n := by
  let N := 2 ^ e
  let code := (sturmPreprocessKeyAddress key).val
  let arm := m.val * N + n.val
  let digit (j : ℕ) : Fin N := ⟨j % N, Nat.mod_lt _ (Nat.two_pow_pos e)⟩
  let numeric (k : Fin 13) (u v w : Fin N) :=
    start + sturmEndpointSiteAddress e code arm k.val u.val v.val w.val 0
  let logical (k : Fin 13) (u v w : Fin N) :=
    start + ((sturmProjectionSiteOrdinal N).index (key.1, ![m, n], k, ![u, v, w], false)).val
  let build (column : Fin 13 → Fin N → Fin N → Fin N → ℕ) : SturmEndpointColumns :=
    { leftNumerator := fun j => column 6 (digit j) m m
      rightNumerator := fun j => column 8 (digit j) m m
      pivot := fun j => column 9 (digit j) m m
      leftLeading := column 10 m m m
      rightLeading := column 11 m m m
      localLeading := fun u v w => column 12 (digit u) (digit v) (digit w) }
  have hField : numeric = logical := by
    funext k u v w
    exact congrArg (start + ·) (sturmEndpointSiteAddress_index key m n k u v w false)
  have hArm : arm / 2 ^ e = m.val := block_address_div m n
  have hNumeric : sturmEndpointAddressColumns e start code arm = build numeric := by
    simp only [sturmEndpointAddressColumns, hArm, build, numeric, digit]
    rfl
  exact hNumeric.trans (congrArg build hField)

/-- The same equality holds at the terminal circuit's one-dimensional degree arm number. -/
theorem sturmEndpointAddressColumns_at {e : ℕ} (start : ℕ) (key : SturmPreprocessKey e)
    (arm : Fin (2 ^ (e + e))) :
    let N := 2 ^ e
    let a := arm.cast (show 2 ^ (e + e) = N * N from pow_add 2 e e)
    let m : Fin N := ⟨a.val / N, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr a.isLt⟩
    let n : Fin N := ⟨a.val % N, Nat.mod_lt _ (Nat.two_pow_pos e)⟩
    sturmEndpointAddressColumns e start (sturmPreprocessKeyAddress key).val arm.val =
      augmentedSturmEndpointColumns (Nat.two_pow_pos e)
        (fun site => start + ((sturmProjectionSiteOrdinal N).index site).val) key.1 m n := by
  intro N a m n
  have hArm : m.val * N + n.val = arm.val := by
    change a.val / N * N + a.val % N = a.val
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  exact hArm ▸ sturmEndpointAddressColumns_eq start key m n

end RelativizedClasses
