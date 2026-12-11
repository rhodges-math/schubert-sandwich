import SchubertSandwich.Paper.ConditionalTargetWriter
import SchubertSandwich.Paper.ConditionalTargetDyadicEncoding
import SchubertSandwich.StrongHardness.PolynomialWords

/-! # Writing the target with a quarter radius

Under SH(NP,1) the algorithm of Appendix A prints the hard word `f_L` of length
`L = 2 ^ (D * ⌈log₂ n⌉)` and outputs its encoded target with one quarter of the encoding
tolerance. The writer of Lemma 6.6 is followed by a step that adds two to the radius exponent.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses StrongHardness

/-- The same dyadic center with one quarter of the radius. -/
def TargetDyadicPair.quarter {d : ℕ} (p : TargetDyadicPair d) : TargetDyadicPair d :=
  { p with radiusExponent := p.radiusExponent + 2 }

/-- The quarter pair keeps the center. -/
@[simp] theorem TargetDyadicPair.quarter_center {d : ℕ} (p : TargetDyadicPair d) :
    p.quarter.center = p.center := rfl

/-- The quarter pair has one quarter of the radius. -/
theorem TargetDyadicPair.quarter_radius {d : ℕ} (p : TargetDyadicPair d) :
    p.quarter.radius = p.radius / 4 := by
  simp only [TargetDyadicPair.radius, TargetDyadicPair.quarter, targetRadix, pow_add]
  rw [mul_inv]
  norm_num
  ring

/-- Lengthen the unary radius exponent of a dyadic pair code by two. -/
def quarterCode (c : List Bool) : List Bool :=
  pair (pairFst c)
    (pair (List.replicate ((pairFst (pairSnd c)).length + 2) true) (pairSnd (pairSnd c)))

/-- The quarter step is polynomial-time. -/
theorem quarterCode_mem_FP : quarterCode ∈ FP := by
  have hexp : UnaryFn fun c => (pairFst (pairSnd c)).length + 2 :=
    (UnaryFn.length (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)).add (UnaryFn.const 2)
  exact mem_FP_pair pairFst_mem_FP
    (mem_FP_pair hexp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP))

/-- The quarter step acts on codes as the quarter operation on pairs. -/
theorem quarterCode_code {d : ℕ} (p : TargetDyadicPair d) :
    quarterCode p.code = p.quarter.code := by
  simp [quarterCode, TargetDyadicPair.code, TargetDyadicPair.quarter, unaryList]

/-- The length of the hard word printed at rank `n`. -/
def shnpWordLength (D n : ℕ) : ℕ :=
  2 ^ (D * Nat.clog 2 n)

/-- The selector of Appendix A: print the hard word at length `shnpWordLength D n` and write its
encoded target with a quarter of the encoding tolerance. -/
def shnpSelect (b : Polynomial ℕ) (word : ℕ → List Bool) (D : ℕ) (z : List Bool) : List Bool :=
  quarterCode (targetPairCode b (fun z => z.length) (fun z => word (shnpWordLength D z.length)) z)

/-- The selector is polynomial-time when the words have a polynomial printing clock. -/
theorem shnpSelect_mem_FP (b : Polynomial ℕ) {word : ℕ → List Bool} {K : ℕ}
    (hprint : UnaryPrinter word (fun n => (n + 1) ^ K)) (D : ℕ) :
    shnpSelect b word D ∈ FP := by
  have hlen : UnaryFn fun z : List Bool => z.length := UnaryFn.length id_mem_FP
  have hN : UnaryFn fun z : List Bool => shnpWordLength D z.length :=
    (((UnaryFn.const 2).pow_clog hlen).pow_const D).of_eq fun z => by
      simp only [shnpWordLength, ← pow_mul, Nat.mul_comm]
  have hword := hprint.reindex_mem_FP hN ((hN.add (UnaryFn.const 1)).pow_const K)
  exact mem_FP_comp (targetPairCode_mem_FP b hlen hword) quarterCode_mem_FP

private theorem targetDyadicPair_cast' {d L L' : ℕ} (b : ℕ) (h : L = L')
    (a : Fin L' → Bool) :
    targetDyadicPair (d := d) b (fun r : Fin L => a (r.cast h)) = targetDyadicPair b a := by
  subst L'
  rfl

/-- The bits of the hard word as a table indexed by `Fin (2 ^ ell)`. -/
def shnpTable (word : ℕ → List Bool) (hlen : ∀ m, (word m).length = m) (ell : ℕ) :
    Fin (2 ^ ell) → Bool :=
  fun r => (word (2 ^ ell)).get (r.cast (hlen _).symm)

/-- The table lists the bits of the hard word. -/
theorem ofFn_shnpTable (word : ℕ → List Bool) (hlen : ∀ m, (word m).length = m) (ell : ℕ) :
    List.ofFn (shnpTable word hlen ell) = word (2 ^ ell) := by
  apply List.ext_get (by simp [hlen])
  intro i h₁ h₂
  simp [shnpTable]

private theorem shnpSelect_spec_length (b : Polynomial ℕ) {word : ℕ → List Bool}
    (hlen : ∀ m, (word m).length = m) {D : ℕ} (hD : 0 < D) (z : List Bool) (hn : 2 ≤ z.length)
    (hb : Nat.clog 2 (100 * z.length) + 4 ≤ b.eval z.length) :
    shnpSelect b word D z =
      (targetDyadicPair (d := coordinateDimension z.length) (b.eval z.length)
        (shnpTable word hlen (D * Nat.clog 2 z.length))).quarter.code := by
  have hell : 0 < D * Nat.clog 2 z.length :=
    Nat.mul_pos hD (Nat.clog_pos (by decide) (by omega))
  have hL : 2 ≤ (word (shnpWordLength D z.length)).length := by
    rw [hlen]
    exact Nat.pow_le_pow_right Nat.zero_lt_two hell
  unfold shnpSelect
  rw [targetPairCode_spec b (fun z => z.length) (fun z => word (shnpWordLength D z.length)) z
      hn hL hb,
    quarterCode_code]
  exact congrArg (fun p : TargetDyadicPair (coordinateDimension z.length) => p.quarter.code)
    (targetDyadicPair_cast' (b.eval z.length) (hlen (shnpWordLength D z.length))
      (shnpTable word hlen (D * Nat.clog 2 z.length)))

/-- At every rank `n ≥ 2` the selector writes the quarter-radius pair of the hard table. -/
theorem shnpSelect_spec (b : Polynomial ℕ) {word : ℕ → List Bool}
    (hlen : ∀ m, (word m).length = m) {D : ℕ} (hD : 0 < D) {n : ℕ} (hn : 2 ≤ n)
    (hb : Nat.clog 2 (100 * n) + 4 ≤ b.eval n) :
    shnpSelect b word D (unaryList n) =
      (targetDyadicPair (d := coordinateDimension n) (b.eval n)
        (shnpTable word hlen (D * Nat.clog 2 n))).quarter.code := by
  have hz : (unaryList n).length = n := List.length_replicate
  have h := shnpSelect_spec_length b hlen hD (unaryList n) (hz.symm ▸ hn) (hz.symm ▸ hb)
  rw [hz] at h
  exact h

end Sandwich
