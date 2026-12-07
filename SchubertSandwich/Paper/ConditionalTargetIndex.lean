import SchubertSandwich.Paper.ConditionalTargetWriter
import SchubertSandwich.Paper.ConditionalTableBit

/-! # A written dyadic target and its circuit bound -/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses CompactIncidence Schubert.FinPermutation

/-- Lemma 6.6. One polynomial-time writer computes the dyadic target and radius from the
unary rank and the table. Failure of separation supplies a small circuit for that table. -/
def ConditionalTargetIndex : Prop :=
  ∀ spaceComplete : Language, PSPACEComplete spaceComplete →
    ∃ (write : List Bool → List Bool) (C : ℕ), write ∈ FP ∧
      ∀ {n ell : ℕ}, 2 ≤ n → 0 < ell → ∀ a : Fin (2 ^ ell) → Bool,
        ∃ p : TargetDyadicPair (coordinateDimension n),
          write (pair (unaryList n) (List.ofFn a)) = p.code ∧
          p.center ∈ targetBox n ∧ 0 < p.radius ∧ p.radius ≤ 1 ∧
          ((∃ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v),
            NearPolarExceptional u v w bal p.radius p.center) →
            ∃ c : OracleCircuit ell, c.size ≤ (n + ell) ^ C ∧
              ∀ r, c.eval spaceComplete (targetAddress r) = a r)

private theorem targetDyadicPair_cast {d L L' : ℕ} (b : ℕ) (h : L = L')
    (a : Fin L' → Bool) :
    targetDyadicPair (d := d) b (fun r : Fin L => a (r.cast h)) = targetDyadicPair b a := by
  subst L'
  rfl

private theorem conditionalTargetIndex_of_decoder (decoder : TargetDecoderCircuit) :
    ConditionalTargetIndex := by
  intro spaceComplete complete
  obtain ⟨b, C, hb, decode⟩ := decoder spaceComplete complete
  let rank (z : List Bool) := (pairFst z).length
  let write := targetPairCode b rank pairSnd
  refine ⟨write, C, targetPairCode_mem_FP b (UnaryFn.length pairFst_mem_FP) pairSnd_mem_FP, ?_⟩
  intro n ell hn hell a
  let z := pair (unaryList n) (List.ofFn a)
  let p : TargetDyadicPair (coordinateDimension n) := targetDyadicPair (b.eval n) a
  have hr : rank z = n := by simp [rank, z, unaryList]
  have ha : pairSnd z = List.ofFn a := pairSnd_pair _ _
  have hL : 2 ≤ 2 ^ ell := Nat.pow_le_pow_right Nat.zero_lt_two hell
  have hcode : write z = p.code := by
    have hw := targetPairCode_spec b rank pairSnd z (hr.symm ▸ hn)
      (by simpa only [ha, List.length_ofFn] using hL) (hr.symm ▸ hb n hn)
    rw [hr, ha] at hw
    have hget :
        (fun r : Fin (List.ofFn a).length => (List.ofFn a).get r) =
          (fun r => a (r.cast List.length_ofFn)) := funext (List.get_ofFn a)
    rw [hget, targetDyadicPair_cast] at hw
    exact hw
  obtain ⟨center, radius⟩ := targetDyadicPair_spec (d := coordinateDimension n) (b.eval n) a
  refine ⟨p, hcode, ?_, ?_, ?_, ?_⟩
  · rw [center]
    exact (encodedTargetInBox_spec hn hL (hb n hn) a).2.1
  · rw [radius]
    exact pow_pos (targetRadix_pos _) _
  · rw [radius, encodedTargetRadius_binary]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  · rw [center, radius]
    exact decode hn hell a

/-- The indexed TableBit routine and the dyadic writer give the algorithm of Lemma 6.6. -/
theorem conditionalTargetIndex : ConditionalTargetIndex :=
  conditionalTargetIndex_of_decoder targetDecoderCircuit_spec

end Sandwich
