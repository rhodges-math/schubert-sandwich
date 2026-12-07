import SchubertSandwich.DyadicEvaluation.Arithmetic.NatJetMultiply

/-!
# Polynomial-time uniform matrix derivative multiplication

Unary component codes choose one of the fixed product-rule term lists. Building every entry
produces a dense fixed-length state, and encoded inputs yield the exact integer product state.
-/

namespace DyadicEvaluation

open Complexity LinearProgramming

/-- Uniform matrix product-rule component words are polynomial-time. -/
theorem natJetMulComponentWord_mem_FP {W N D C I J : List Bool → ℕ}
    {X Y : List Bool → List Bool} (hW : UnaryFn W) (hN : UnaryFn N) (hD : UnaryFn D)
    (hC : UnaryFn C) (hI : UnaryFn I) (hJ : UnaryFn J) (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun z => natJetMulComponentWord (W z) (N z) (D z) (X z) (Y z) (C z) (I z) (J z)) ∈ FP := by
  let zero : List Bool → ℕ := fun _ => 0
  let U : List Bool → ℕ := fun z => (C z - (D z + 1)) / D z
  let V : List Bool → ℕ := fun z => (C z - (D z + 1)) % D z
  have hz : UnaryFn zero := UnaryFn.const 0
  have hU : UnaryFn U := (hC.sub (hD.add (UnaryFn.const 1))).div hD
  have hV : UnaryFn V := (hC.sub (hD.add (UnaryFn.const 1))).mod hD
  have hU1 := hU.add (UnaryFn.const 1)
  have hV1 := hV.add (UnaryFn.const 1)
  have hvalue := natJetProductSum_mem_FP [(zero, zero)]
    (fun t ht => by
      simp only [List.mem_singleton] at ht
      subst t
      exact ⟨hz, hz⟩) hW hN hI hJ hX hY
  have hfirst := natJetProductSum_mem_FP [(C, zero), (zero, C)]
    (fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨hC, hz⟩
      · exact ⟨hz, hC⟩) hW hN hI hJ hX hY
  have hsecond := natJetProductSum_mem_FP
    [(C, zero), (fun z => U z + 1, fun z => V z + 1),
      (fun z => V z + 1, fun z => U z + 1), (zero, C)]
    (fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨hC, hz⟩
      · exact ⟨hU1, hV1⟩
      · exact ⟨hV1, hU1⟩
      · exact ⟨hz, hC⟩) hW hN hI hJ hX hY
  have hc0 := FPPred.eq hC (UnaryFn.const 0)
  have hcd := FPPred.le hC hD
  refine mem_FP_of_eq (FPPred.ite_mem_FP hc0 hvalue
    (FPPred.ite_mem_FP hcd hfirst hsecond)) fun z => ?_
  unfold natJetMulComponentWord natJetMulTerms
  split_ifs <;> rfl

/-- A product-rule component selected by its row-major output position. -/
def natJetMulEntryWord (W n d : ℕ) (x y : List Bool) (q : ℕ) : List Bool :=
  natJetMulComponentWord W n d x y (q / n / n) (q / n % n) (q % n)

/-- The uniform dense state obtained by multiplying two encoded matrix derivative states. -/
def natJetMulStr (W n d : ℕ) (x y : List Bool) : List Bool :=
  (List.range (natJetStateLength n d)).flatMap (natJetMulEntryWord W n d x y)

/-- The output matrix derivative state has its prescribed fixed length on all input strings. -/
theorem length_natJetMulStr (W n d : ℕ) (x y : List Bool) :
    (natJetMulStr W n d x y).length = natJetStateLength n d * W :=
  length_flatMap_range_const _ _ _ fun _ => length_natJetMulComponentWord W n d x y _ _ _

/-- Encoded matrix derivative states multiply to the encoding of their exact integer product. -/
theorem natJetMulStr_eq (W n d : ℕ) (a b : NatMatrixJet ℤ) :
    natJetMulStr W n d (natJetStr W n d a) (natJetStr W n d b) =
      natJetStr W n d (natMatrixJetMul n a b) := by
  apply flatMap_range_eq_vecStr
  intro q hq
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    simp only [natJetStateLength, Nat.mul_zero] at hq
    omega
  have hc : q / n / n < 1 + d + d * d := by
    apply (Nat.div_lt_iff_lt_mul hn).2
    apply (Nat.div_lt_iff_lt_mul hn).2
    exact hq
  exact natJetMulComponentWord_eq W n d a b hc (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)

/-- Dense uniform matrix derivative multiplication is polynomial-time in all unary dimensions. -/
theorem natJetMulStr_mem_FP {W N D : List Bool → ℕ} {X Y : List Bool → List Bool}
    (hW : UnaryFn W) (hN : UnaryFn N) (hD : UnaryFn D) (hX : X ∈ FP) (hY : Y ∈ FP) :
    (fun z => natJetMulStr (W z) (N z) (D z) (X z) (Y z)) ∈ FP := by
  have hN' := hN.comp pairFst_mem_FP
  have hq := UnaryFn.idx
  have hcomponent := (hq.div hN').div hN'
  have hrow := (hq.div hN').mod hN'
  have hcolumn := hq.mod hN'
  exact flatMap_range_mem_FP' (natJetStateLength_unary hN hD)
    (natJetMulComponentWord_mem_FP (hW.comp pairFst_mem_FP) hN' (hD.comp pairFst_mem_FP)
      hcomponent hrow hcolumn (mem_FP_comp pairFst_mem_FP hX) (mem_FP_comp pairFst_mem_FP hY))

end DyadicEvaluation
