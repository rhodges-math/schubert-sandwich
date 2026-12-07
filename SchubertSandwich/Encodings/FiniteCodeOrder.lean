import SchubertSandwich.Encodings.BoundedSortingQuery
import Mathlib.Data.Fintype.Card

/-! # Recovering an ordered finite code with prefix counts -/

namespace Encodings

open LinearProgramming

/-- The number of strictly smaller codes is the rank in a strictly increasing enumeration. -/
theorem finiteCode_prefixCard {J : Type*} [Fintype J] {K : ℕ}
    (e : Fin K ≃ J) (code : J → ℕ) (hmono : StrictMono (fun i => code (e i)))
    (r : Fin K) : Fintype.card {j // code j < code (e r)} = r.val := by
  have he := e.subtypeEquivOfSubtype (p := fun j => code j < code (e r))
  rw [← Fintype.card_congr he]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight
    (p := fun i : Fin K => code (e i) < code (e r))
    (q := fun i : Fin K => i.val < r.val)
    (fun _ => by simpa only [Fin.lt_def] using hmono.lt_iff_lt))]
  exact Fintype.card_fin_lt_of_le r.isLt.le

/-- Including a ranked element increases its strict-prefix count from its rank to rank plus one. -/
theorem finiteCode_prefixCard_succ {J : Type*} [Fintype J] {K : ℕ}
    (e : Fin K ≃ J) (code : J → ℕ) (hmono : StrictMono (fun i => code (e i)))
    (r : Fin K) : Fintype.card {j // code j < code (e r) + 1} = r.val + 1 := by
  have he := e.subtypeEquivOfSubtype (p := fun j => code j < code (e r) + 1)
  rw [← Fintype.card_congr he]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight
    (p := fun i : Fin K => code (e i) < code (e r) + 1)
    (q := fun i : Fin K => i.val < r.val + 1)
    (fun _ => by simpa only [Nat.lt_succ_iff, Fin.le_def] using hmono.le_iff_le))]
  exact Fintype.card_fin_lt_of_le r.isLt

/-- The code of a ranked element is the first position whose prefix count exceeds its rank. -/
theorem finiteCode_eq_scan {J : Type*} [Fintype J] {K : ℕ}
    (e : Fin K ≃ J) (code : J → ℕ) (hmono : StrictMono (fun i => code (e i)))
    (bound : ℕ) (hbound : ∀ j, code j < bound) (r : Fin K) :
    firstIdx (fun c => r.val < Fintype.card {j : J // code j < c + 1}) bound = code (e r) := by
  let c := code (e r)
  let P : ℕ → Prop := fun q => r.val < Fintype.card {j : J // code j < q + 1}
  change firstIdx P bound = c
  have hc := hbound (e r)
  have hp : Fintype.card {j : J // code j < c} = r.val :=
    finiteCode_prefixCard e code hmono r
  have hq : Fintype.card {j : J // code j < c + 1} = r.val + 1 :=
    finiteCode_prefixCard_succ e code hmono r
  have hhit : r.val < Fintype.card {j : J // code j < c + 1} := by
    rw [hq]
    omega
  have hlt : firstIdx P bound < bound := firstIdx_lt_iff.mpr ⟨c, hc, hhit⟩
  have hspec := firstIdx_spec hlt
  apply le_antisymm
  · by_contra h
    exact not_of_lt_firstIdx (p := P) (n := bound) (by omega) hhit
  · by_contra h
    have hm : Fintype.card {j : J // code j < firstIdx P bound + 1} ≤
        Fintype.card {j : J // code j < c} := by
      apply Fintype.card_subtype_mono
      intro j hj
      omega
    rw [hp] at hm
    omega

end Encodings
