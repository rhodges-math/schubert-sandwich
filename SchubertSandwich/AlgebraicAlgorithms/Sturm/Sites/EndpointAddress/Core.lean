import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.PreprocessSiteIndex

/-! # Mixed-radix addresses for the endpoint columns added to a projection row -/

namespace RelativizedClasses

open PolynomialSystems

/-- Locate one projection site of a bounded tag, degree arm and local coefficient index. -/
def sturmEndpointSiteAddress (e key arm kind u v w flag : ℕ) : ℕ :=
  let N := 2 ^ e
  let tail := N ^ 3 * 2
  key / 4 * (N ^ 2 * (13 * tail)) + arm * (13 * tail) + kind * tail +
    ((u * N + v) * N + w) * 2 + flag

/-- Terminal arms use the same tag block as the preprocessing scans. -/
def sturmEndpointAddressColumns (e start key arm : ℕ) : SturmEndpointColumns :=
  let N := 2 ^ e
  let m := arm / N
  let column := fun kind u v w => start + sturmEndpointSiteAddress e key arm kind u v w 0
  { leftNumerator := fun j => column 6 (j % N) m m
    rightNumerator := fun j => column 8 (j % N) m m
    pivot := fun j => column 9 (j % N) m m
    leftLeading := column 10 m m m
    rightLeading := column 11 m m m
    localLeading := fun u v w => column 12 (u % N) (v % N) (w % N) }

private theorem sturmTagAddress {e : ℕ} (key : SturmPreprocessKey e) :
    (sturmPreprocessKeyAddress key).val / 4 =
      ((((FiniteOrdinal.fin (2 ^ e)).tuple 8).prod FiniteOrdinal.bit).index key.1).val := by
  rcases key with ⟨⟨tags, z⟩, d, t⟩
  rw [sturmPreprocessKeyAddress_val, FiniteOrdinal.prod_index_val]
  have hd : d.toNat < 2 := by cases d <;> decide
  have ht : t.toNat < 2 := by cases t <;> decide
  let i := (((FiniteOrdinal.fin (2 ^ e)).tuple 8).index tags).val
  change (i * 8 + (4 * z.toNat + 2 * d.toNat + t.toNat)) / 4 = i * 2 + z.toNat
  omega

private theorem sturmPairIndex {N : ℕ} (u v : Fin N) :
    (((FiniteOrdinal.fin N).tuple 2).index ![u, v]).val = u.val * N + v.val := by
  rw [FiniteOrdinal.tuple_index_succ, FiniteOrdinal.tuple_index_succ]
  change u.val * N ^ 1 + (v.val * N ^ 0 + 0) = _
  simp only [pow_one, pow_zero, Nat.mul_one, Nat.add_zero]

private theorem sturmTripleIndex {N : ℕ} (u v w : Fin N) :
    (((FiniteOrdinal.fin N).tuple 3).index ![u, v, w]).val = (u.val * N + v.val) * N + w.val := by
  rw [FiniteOrdinal.tuple_index_succ]
  change u.val * N ^ 2 + (((FiniteOrdinal.fin N).tuple 2).index ![v, w]).val = _
  rw [sturmPairIndex]
  simp only [pow_two, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

/-- The numerical site address is exactly the logical product ordinal. -/
theorem sturmEndpointSiteAddress_index {e : ℕ} (key : SturmPreprocessKey e)
    (m n : Fin (2 ^ e)) (kind : Fin 13) (u v w : Fin (2 ^ e)) (flag : Bool) :
    sturmEndpointSiteAddress e (sturmPreprocessKeyAddress key).val (m.val * 2 ^ e + n.val)
        kind.val u.val v.val w.val flag.toNat =
      ((sturmProjectionSiteOrdinal (2 ^ e)).index (key.1, ![m, n], kind, ![u, v, w],
        flag)).val := by
  let W := FiniteOrdinal.fin (2 ^ e)
  let tags := (W.tuple 8).prod FiniteOrdinal.bit
  let tail := (W.tuple 3).prod FiniteOrdinal.bit
  let fields := (FiniteOrdinal.fin 13).prod tail
  let arms := (W.tuple 2).prod fields
  change _ = ((tags.prod arms).index (key.1, ![m, n], kind, ![u, v, w], flag)).val
  rw [FiniteOrdinal.prod_index_val tags arms, FiniteOrdinal.prod_index_val (W.tuple 2) fields,
    FiniteOrdinal.prod_index_val (FiniteOrdinal.fin 13) tail,
    FiniteOrdinal.prod_index_val (W.tuple 3) FiniteOrdinal.bit, sturmPairIndex, sturmTripleIndex,
    sturmEndpointSiteAddress, sturmTagAddress]
  let tag := (tags.index key.1).val
  let N := 2 ^ e
  let stride := N ^ 3 * 2
  change tag * (N ^ 2 * (13 * stride)) + (m.val * N + n.val) * (13 * stride) + kind.val * stride +
      ((u.val * N + v.val) * N + w.val) * 2 + flag.toNat =
    tag * (N ^ 2 * (13 * stride)) + ((m.val * N + n.val) * (13 * stride) + (kind.val * stride +
      (((u.val * N + v.val) * N + w.val) * 2 + flag.toNat)))
  simp only [Nat.add_assoc]

end RelativizedClasses
