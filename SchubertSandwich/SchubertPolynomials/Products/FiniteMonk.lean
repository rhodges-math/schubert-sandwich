import SchubertSandwich.SchubertPolynomials.Stability.MonkCoefficients
import SchubertSandwich.FlagVarieties.TypeA.Permutations.MonkCovers

/-! # Monk coefficients in a fixed finite symmetric group

One-based extension identifies finite crossing covers with supported finitary
crossing covers. A crossing transposition cannot leave the finite interval when
both of its endpoint permutations fix the complement.
-/

namespace SchubertPolynomial

open FinitaryPerm
open scoped Classical

/-- Finite crossing covers are exactly the corresponding one-based finitary crossing covers. -/
theorem finiteMonkCover_iff {n : ℕ} (cut : Fin (n - 1)) (u w : Equiv.Perm (Fin n)) :
    MonkCover (cut.val + 1) (ofFinite n u) (ofFinite n w) ↔
      Schubert.FinPermutation.MonkCover cut u w := by
  constructor
  · rintro ⟨q, r, hq, hr, he, hlength⟩
    have hqn : (q : ℕ) ≤ n := by have := cut.isLt; omega
    have hrn : (r : ℕ) ≤ n := by
      by_contra hnot
      have hfixed := ofFinite_apply_above n w r (by omega)
      have happly := congrArg (fun v : FinitaryPerm ℕ+ => v r) he
      simp only [mul_apply, swap_apply_right] at happly
      rw [hfixed] at happly
      have hinside := (isSupported_ofFinite n u).apply_le_iff q |>.mpr hqn
      rw [← happly] at hinside
      omega
    let a : Fin n := (positiveIndex n).symm ⟨q, hqn⟩
    let b : Fin n := (positiveIndex n).symm ⟨r, hrn⟩
    have haq : (positiveIndex n a).val = q :=
      congrArg Subtype.val ((positiveIndex n).apply_symm_apply ⟨q, hqn⟩)
    have hbr : (positiveIndex n b).val = r :=
      congrArg Subtype.val ((positiveIndex n).apply_symm_apply ⟨r, hrn⟩)
    have ha : a.val + 1 = (q : ℕ) := congrArg PNat.val haq
    have hb : b.val + 1 = (r : ℕ) := congrArg PNat.val hbr
    have hab : a < b := by change a.val < b.val; omega
    have hfinite : w = u * Equiv.swap a b := by
      apply ofFinite_injective n
      rw [ofFinite_mul, ofFinite_swap, haq, hbr]
      exact he
    have hlen : Schubert.FinPermutation.length w = Schubert.FinPermutation.length u + 1 := by
      simpa only [length_ofFinite, finiteLength] using hlength
    refine ⟨(a, b), ⟨hab, ?_, ?_, ?_⟩, hfinite⟩
    · change a.val ≤ cut.val
      omega
    · change cut.val < b.val
      omega
    · rw [← hfinite]
      exact hlen
  · rintro ⟨⟨a, b⟩, hstep, rfl⟩
    refine ⟨(positiveIndex n a).val, (positiveIndex n b).val, ?_, ?_, ?_, ?_⟩
    · change a.val + 1 ≤ cut.val + 1
      have hleft : a.val ≤ cut.val := hstep.2.1
      omega
    · change cut.val + 1 < b.val + 1
      have hright : cut.val < b.val := hstep.2.2.1
      omega
    · rw [ofFinite_mul, ofFinite_swap]
    · simpa only [length_ofFinite, finiteLength] using hstep.2.2.2

end SchubertPolynomial
