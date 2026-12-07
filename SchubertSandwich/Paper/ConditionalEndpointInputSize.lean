import SchubertSandwich.Paper.ConditionalEndpointInputFields
import SchubertSandwich.Paper.ConditionalDecoder.TargetAdviceLength
import SchubertSandwich.Paper.ConditionalEndpointRequestBound

/-! # Polynomial length of the endpoint's fixed geometric input -/

namespace Sandwich

open Complexity Encodings

local notation "d[" n "]" => (2 * (n * n))

private theorem binFieldTotal (n ell : ℕ) (hn : 2 ≤ n) :
    d[n] * targetBinWidth d[n] (2 ^ ell) ≤ 24 * (n + ell) ^ 4 := by
  let N := n + ell
  have hN : 2 ≤ N := by dsimp [N]; omega
  have nn : n ≤ N := Nat.le_add_right _ _
  have sq : N ≤ N ^ 2 := by rw [pow_two]; nlinarith
  have hd : d[n] ≤ 2 * N ^ 2 := Nat.mul_le_mul_left _ (by
    rw [pow_two]
    exact Nat.mul_le_mul nn nn)
  have hw : targetBinWidth d[n] (2 ^ ell) ≤ 12 * N ^ 2 := by
    have fit := targetBinWidth_size_le d[n] ell
    have ellFit : ell ≤ N := Nat.le_add_left _ _
    omega
  calc
    _ ≤ (2 * N ^ 2) * (12 * N ^ 2) := Nat.mul_le_mul hd hw
    _ = _ := by ring

private theorem permutationFieldTotal (n ell : ℕ) (he : 0 < ell) :
    3 * n * Nat.clog 2 (n + 1) ≤ 3 * (n + ell) ^ 2 := by
  have hclog : Nat.clog 2 (n + 1) ≤ n + ell :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
      ((show n + 1 ≤ n + ell by omega).trans Nat.lt_two_pow_self.le)
  rw [Nat.mul_assoc, pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_add_right _ _) hclog)

/-- The normalized chart source keeps no truth-table entries. -/
theorem endpointSource_length_le {n ell : ℕ} (hn : 2 ≤ n) (he : 0 < ell)
    (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] (2 ^ ell) + 1)) :
    (targetDecoderMachineWord n (2 ^ ell)
      (targetDecoderAdvice ![u, v, w] chart m []) []).length ≤ 150 * (n + ell) ^ 4 := by
  let N := n + ell
  have hN : 2 ≤ N := by dsimp [N]; omega
  have sq : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have nn : N ≤ N ^ 2 := by rw [pow_two]; nlinarith
  have hd : d[n] ≤ 2 * N ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hchart : chart.code.length ≤ 6 * N ^ 2 + 4 :=
    chart.code_length_le.trans (by
      have := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := d[n])))
      omega)
  have perm := permutationFieldTotal n ell he
  have bins := binFieldTotal n ell hn
  change (targetDecoderPrefix n (2 ^ ell) _).length ≤ 150 * N ^ 4
  rw [targetDecoderPrefix_length, Nat.size_pow]
  simp only [targetDecoderAdvice, pair_length, length_fixedPermutationBits, targetBinCode_length,
    List.map_nil, bitstringListCode, bitstringListBody, List.flatMap_nil, List.length_nil,
    List.replicate_zero]
  dsimp only [N] at hN nn sq hd hchart ⊢
  omega

/-- The endpoint's input length is polynomial once the request suffix is clipped. -/
theorem endpointCompactInput_length_le {n ell start polynomial root : ℕ} (hn : 2 ≤ n) (he : 0 < ell)
    (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] (2 ^ ell) + 1))
    (hs : start ≤ 2 ^ ell) (request : DyadicBitRequest) :
    (encodeEndpointBit u v w chart m start polynomial root request).length ≤
      100 * (n + ell) ^ 4 + 2 * (polynomial.size + root.size) + request.code.length := by
  have perm := permutationFieldTotal n ell he
  have bins := binFieldTotal n ell hn
  have head := tableChartCode_length hn chart
  have startSize := Nat.size_le_size hs
  rw [Nat.size_pow] at startSize
  have nbound : 2 ≤ n + ell := by omega
  have hN2 : (n + ell) ^ 2 ≤ (n + ell) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hN : n + ell ≤ (n + ell) ^ 2 := by rw [pow_two]; nlinarith
  have dSize : d[n].size ≤ 2 * (n + ell) ^ 2 := by
    apply (Nat.size_le.mpr Nat.lt_two_pow_self).trans
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have chartSize : n * (n + 1) ≤ (n + ell) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [encodeEndpointBit_length, Nat.size_pow]
  omega

end Sandwich
