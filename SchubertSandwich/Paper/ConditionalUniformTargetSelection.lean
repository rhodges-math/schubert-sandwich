import SchubertSandwich.RelativizedClasses.ZimandExponents
import SchubertSandwich.Paper.ConditionalTargetIndex
import SchubertSandwich.Paper.ConditionalHardTableEvaluation
import SchubertSandwich.Paper.ConditionalHardTargetSeparation

/-! # Uniform regular targets from the indexed decoder and circuit hardness -/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses CompactIncidence Schubert.FinPermutation

/-- Proposition 6.7. The algorithm writes the truth table at the length set by the real
hardness exponent, then applies the dyadic target writer of Lemma 6.6. -/
theorem conditionalTargetSelection_of_index (hindex : ConditionalTargetIndex) :
    ConditionalTargetSelection := by
  classical
  intro hhard
  obtain ⟨hard, spaceComplete, hhardE, hcomplete, δ, hδ, cut, hlower⟩ :=
    zimandCircuit_iff_real.mp hhard
  obtain ⟨write, C, hwrite, hindex⟩ := hindex spaceComplete hcomplete
  obtain ⟨sizeCut, sizeBound⟩ := hardTarget_circuit_upper C δ hδ
  let H := ⌈((C : ℝ) + 1) / δ⌉₊
  have hH : 0 < H := Nat.ceil_pos.mpr (div_pos (by positivity) hδ)
  let input (z : List Bool) := pair z (hardTableBits H hard z)
  refine ⟨write ∘ input, max sizeCut (2 ^ cut),
    mem_FP_comp (mem_FP_pair id_mem_FP (hardTableBits_mem_FP H hhardE)) hwrite, ?_⟩
  intro n hn₂
  let z := unaryList n
  have hz : z.length = n := List.length_replicate
  let ell := H * Nat.clog 2 n
  let table (r : Fin (2 ^ ell)) := decide (List.ofFn (targetAddress r) ∈ hard)
  have ha : hardTableBits H hard z = List.ofFn table := by
    unfold hardTableBits hardAddressWidth table ell
    rw [hz]
  have hell : 0 < ell := Nat.mul_pos hH (Nat.clog_pos (by decide) (by omega))
  obtain ⟨p, hcode, hbox, hpos, hrad, hdecode⟩ := hindex hn₂ hell table
  refine ⟨p, ?_, hbox, hpos, hrad, ?_⟩
  · simpa only [Function.comp_apply, input, ← ha] using hcode
  · intro hn u v w bal near
    obtain ⟨circ, hs, hbits⟩ := hdecode ⟨u, v, w, bal, near⟩
    have hcomp : circ.Computes spaceComplete hard := by
      intro x
      obtain ⟨r, hr⟩ := targetAddress_surjective ell x
      rw [← hr, hbits r]
      exact ⟨of_decide_eq_true, decide_eq_true⟩
    have hcut : 2 ^ cut ≤ n := (le_max_right _ _).trans hn
    have hlog : cut ≤ Nat.clog 2 n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (hcut.trans (Nat.le_pow_clog (by decide) _))
    have hlength : cut ≤ ell := hlog.trans (Nat.le_mul_of_pos_left _ hH)
    have bound := sizeBound n ((le_max_left _ _).trans hn)
    have hcircuit : circ.size < n ^ (C + 1) := (hs.trans bound.1).trans_lt bound.2.1
    have hreal : (circ.size : ℝ) < (n : ℝ) ^ (C + 1) := by exact_mod_cast hcircuit
    have hpower : (2 : ℝ) ^ (δ * (ell : ℝ)) = ((2 ^ ell : ℕ) : ℝ) ^ δ := by
      rw [mul_comm δ, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
    apply (not_lt_of_ge (hlower ell hlength circ hcomp))
    rw [hpower]
    exact hreal.trans_le bound.2.2

end Sandwich
