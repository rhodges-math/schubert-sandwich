import SchubertSandwich.Encodings.FinitePermutationOrbit
import SchubertSandwich.Encodings.BoundedPermutations
import SchubertSandwich.LinearProgramming.Vectors.Loop

/-! # Polynomial-time bounded permutation orbits

A fixed-width binary state stores one clipped index. The same state is
updated for the prescribed unary number of rounds. Bounded quantifiers
then test reachability of all moved indices from one moved index.
-/

namespace Encodings

open Complexity LinearProgramming

/-- One fixed-width orbit update, defined on every binary state. -/
def finitePermutationOrbitStep (n : ℕ) (values : ℕ → ℕ) (state : List Bool) : List Bool :=
  Nat.toBitsLE (n + 2) (min (values (min (Nat.fromBitsLE state) (n - 1))) (n - 1))

/-- Binary states for the total clipped numerical orbit. -/
def finitePermutationOrbitWords (n : ℕ) (values : ℕ → ℕ) (x k : ℕ) : List Bool :=
  loopN (fun _ => finitePermutationOrbitStep n values) k
    (Nat.toBitsLE (n + 2) (min x (n - 1)))

/-- The fixed-width orbit loop simulates every numerical orbit exactly. -/
theorem finitePermutationOrbitWords_eq (n : ℕ) (values : ℕ → ℕ) (x k : ℕ) :
    finitePermutationOrbitWords n values x k =
      Nat.toBitsLE (n + 2) (finitePermutationOrbit n values x k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change finitePermutationOrbitStep n values
          (finitePermutationOrbitWords n values x k) = _
      rw [ih, finitePermutationOrbitStep]
      have hb := finitePermutationOrbit_le n values x k
      have hfit : finitePermutationOrbit n values x k < 2 ^ (n + 2) :=
        lt_of_le_of_lt (le_trans hb (show n - 1 ≤ n + 2 by omega)) Nat.lt_two_pow_self
      rw [Nat.fromBitsLE_toBitsLE hfit, min_eq_left hb]
      rfl

/-- Bounded orbit states are polynomial-time from a unary indexed vector reader. -/
theorem finitePermutationOrbitWords_mem_FP {N X K : List Bool → ℕ}
    {values : List Bool → ℕ → ℕ} (hN : UnaryFn N) (hX : UnaryFn X) (hK : UnaryFn K)
    (hvalues : UnaryFn fun q => values (pairFst q) (pairSnd q).length) :
    (fun z => finitePermutationOrbitWords (N z) (values z) (X z) (K z)) ∈ FP := by
  have hctx := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hstate := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hNc := hN.comp hctx
  have hdecode := UnaryFn.fromBitsLE_min hstate (hNc.sub (UnaryFn.const 1))
  have hread := hvalues.comp (mem_FP_pair hctx hdecode)
  have hread' : UnaryFn fun q => values (pairFst (pairFst q))
      (min (Nat.fromBitsLE (pairSnd (pairFst q))) (N (pairFst (pairFst q)) - 1)) := by
    simpa only [pairFst_pair, pairSnd_pair, List.length_replicate, Function.comp_apply] using hread
  have hstep := toBitsLE_mem_FP (hNc.add (UnaryFn.const 2))
    (hread'.min (hNc.sub (UnaryFn.const 1)))
  exact loopN_mem_FP (step := fun z _ => finitePermutationOrbitStep (N z) (values z))
    hstep (toBitsLE_mem_FP (hN.add (UnaryFn.const 2)) (hX.min (hN.sub (UnaryFn.const 1))))
    hK (hN.add (UnaryFn.const 2)) (fun _ _ _ _ => Nat.length_toBitsLE _ _)
    (fun _ => Nat.length_toBitsLE _ _)

/-- The numerical orbit is a polynomial-time unary quantity without any vector promise. -/
theorem finitePermutationOrbit_unary {N X K : List Bool → ℕ}
    {values : List Bool → ℕ → ℕ} (hN : UnaryFn N) (hX : UnaryFn X) (hK : UnaryFn K)
    (hvalues : UnaryFn fun q => values (pairFst q) (pairSnd q).length) :
    UnaryFn fun z => finitePermutationOrbit (N z) (values z) (X z) (K z) := by
  have hwords := finitePermutationOrbitWords_mem_FP hN hX hK hvalues
  refine (UnaryFn.fromBitsLE_min hwords (hN.sub (UnaryFn.const 1))).of_eq fun z => ?_
  rw [finitePermutationOrbitWords_eq]
  have hb := finitePermutationOrbit_le (N z) (values z) (X z) (K z)
  have hfit : finitePermutationOrbit (N z) (values z) (X z) (K z) < 2 ^ (N z + 2) :=
    lt_of_le_of_lt (le_trans hb (show N z - 1 ≤ N z + 2 by omega)) Nat.lt_two_pow_self
  rw [Nat.fromBitsLE_toBitsLE hfit, min_eq_left hb]

/-- Single-cycle recognition with prescribed support size is an unconditional FP predicate. -/
theorem oneCycleOfSize_fpPred {N size : List Bool → ℕ}
    {values : List Bool → ℕ → ℕ} (hN : UnaryFn N) (hsize : UnaryFn size)
    (hvalues : UnaryFn fun q => values (pairFst q) (pairSnd q).length) :
    FPPred fun z => OneCycleOfSize (N z) (size z) (values z) := by
  let c₁ := pairFst
  let c₂ := fun q => pairFst (pairFst q)
  let c₃ := fun q => pairFst (pairFst (pairFst q))
  have hc₁ : c₁ ∈ FP := pairFst_mem_FP
  have hc₂ : c₂ ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hc₃ : c₃ ∈ FP := mem_FP_comp hc₂ pairFst_mem_FP
  have hvalue₂ := hvalues.comp (mem_FP_pair hc₂ UnaryFn.idx)
  have hvalue₂' : UnaryFn fun q => values (c₂ q) (pairSnd q).length := by
    simpa only [pairFst_pair, pairSnd_pair, List.length_replicate] using hvalue₂
  have hvalues₃ := hvalues.comp
    (mem_FP_pair (mem_FP_comp pairFst_mem_FP hc₃) UnaryFn.idx)
  have hvalues₃' : UnaryFn fun q => values (c₃ (pairFst q)) (pairSnd q).length := by
    simpa only [pairFst_pair, pairSnd_pair, List.length_replicate,
      Function.comp_apply] using hvalues₃
  have horbit := finitePermutationOrbit_unary (values := fun q => values (c₃ q))
    (hN.comp hc₃) (UnaryFn.idx.comp hc₂) UnaryFn.idx hvalues₃'
  have hreach := FPPred.eq horbit (UnaryFn.idx.comp pairFst_mem_FP)
  have hsome := FPPred.exists_lt (hN.comp hc₂) hreach
  have hy := (FPPred.eq hvalue₂' UnaryFn.idx).or hsome
  have hall := FPPred.forall_lt (hN.comp hc₁) hy
  have hmx := (FPPred.eq hvalues UnaryFn.idx).not
  have hsomeX := FPPred.exists_lt hN (hmx.and hall)
  have hcard := FPPred.eq (hN.count hmx) hsize
  refine (hcard.and hsomeX).of_iff fun z => ?_
  simp only [c₁, c₂, c₃, pairFst_pair, pairSnd_pair, List.length_replicate,
    OneCycleOfSize, Fin.exists_iff, Fin.forall_iff, exists_prop]
  apply and_congr_right
  intro _
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  exact or_iff_not_imp_left

end Encodings
