import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.QuotientCircuit
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.BroadcastFamily

/-! # Fixed-degree integer Cramer numerator bank -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Independent replacement determinants, one per coefficient. -/
abbrev squarefreeQuotientDeterminantBank (q size a b : ℕ) : LayerSchedule :=
  broadcastFamily (quotientDeterminantSchedule q size a b) (2 ^ q)

/-- Read only active coefficient words from the determinant bank. -/
def squarefreeFixedQuotientRoute (q size a b w : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let i := w / n
  if i < a - b + 1 then
    .copy (i * (quotientDeterminantSchedule q size a b 0).width + w % n)
  else .constant false

/-- Pack Cramer numerators consecutively, with zeroes beyond the quotient degree. -/
abbrev squarefreeFixedQuotientSchedule (q size a b : ℕ) : LayerSchedule :=
  (squarefreeQuotientDeterminantBank q size a b).routeInto
    (bitSource (2 ^ q * 2 ^ q)) (squarefreeFixedQuotientRoute q size a b)

/-- All degree choices use the same literal boundary. -/
theorem squarefreeFixedQuotient_literals (q size a b : ℕ) :
    (squarefreeFixedQuotientSchedule q size a b).literalCount = 2 * (2 ^ q * 2 ^ q) := rfl

/-- The maximum of the routed register widths is independent of both degrees. -/
theorem squarefreeFixedQuotient_width (q size a b : ℕ) :
    let W := 2 ^ q * 2 ^ q
    let D := (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q size).width
    (squarefreeFixedQuotientSchedule q size a b).width =
      max (max (2 * W) (2 ^ q * max (2 * W) D)) W := rfl

/-- The fixed-degree arms all use one common clock. -/
theorem squarefreeFixedQuotient_depth (q size a b : ℕ) :
    (squarefreeFixedQuotientSchedule q size a b).depth =
      3 + (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q size).depth := by
  change (0 + (1 + (0 + (1 + (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q
    size).depth)))) + (1 + 0) = _
  omega
private theorem symbolicSturmQuotient_coeff_past {p r : ℤ[X]} {m n i : ℕ}
    (hi : m - n + 1 ≤ i) : (symbolicSturmQuotient p r m n).coeff i = 0 := by
  rw [symbolicSturmQuotient, finsetSum_coeff]
  exact Finset.sum_eq_zero fun j _ => coeff_monomial_of_ne _ (ne_of_gt (j.isLt.trans_le hi))

/-- The packed prefix is the modular image of the exact integral numerator. -/
theorem squarefreeFixedQuotientSchedule_eval {q size : ℕ} (p r : ℤ[X])
    (hp : p.natDegree + 1 ≤ size) (hr : r.natDegree ≤ p.natDegree)
    (hw : size + 1 ≤ 2 ^ q) (i bit : Fin (2 ^ q)) :
    (squarefreeFixedQuotientSchedule q size p.natDegree r.natDegree).circuit.eval
      (remainderPairBits p r) (polynomialPrefixAddress i bit) =
      modularBit ((symbolicSturmQuotient p r p.natDegree r.natDegree).coeff i.val : Word q)
        bit := by
  let C := quotientDeterminantSchedule q size p.natDegree r.natDegree
  let B := squarefreeQuotientDeterminantBank q size p.natDegree r.natDegree
  let T := bitSource (2 ^ q * 2 ^ q)
  let source := remainderPairBits (q := q) p r
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change T.contents _ 0 (polynomialPrefixAddress i bit).val = _
  rw [bitSource_contents]
  simp only [squarefreeFixedQuotientRoute, polynomialPrefixAddress, block_address_div,
    block_address_mod]
  by_cases hi : i.val < p.natDegree - r.natDegree + 1
  · rw [ite_eq_left hi, AddressedGate.eval]
    have hprefix : 2 ^ q ≤ (C 0).literalCount := by
      change 2 ^ q ≤ 2 * (2 ^ q * 2 ^ q)
      have h := Nat.le_mul_of_pos_left (2 ^ q) (Nat.two_pow_pos q)
      omega
    let j : Fin (C 0).width := bit.castLE (hprefix.trans (C 0).literalCount_le)
    let k : Fin (p.natDegree - r.natDegree + 1) := ⟨i.val, hi⟩
    change B.contents source B.depth (i.val * (C 0).width + j.val) = _
    exact (broadcastFamily_contents (family := C) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) source i j).trans (quotientDeterminantSchedule_numerator p r hp hr hw k bit)
  · rw [ite_eq_right hi, AddressedGate.eval, symbolicSturmQuotient_coeff_past (Nat.le_of_not_gt hi)]
    simp only [Int.cast_zero, modularBit, ZMod.val_zero, Nat.zero_testBit]

/-- The dimensions and each determinant arm are available from compact binary addresses. -/
theorem squarefreeFixedQuotientDirectory {q size a b : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (ha : DirectoryNat a) (hb : DirectoryNat b) :
    LayerDirectory (fun x => squarefreeFixedQuotientSchedule (q x) (size x) (a x) (b x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let C := quotientDeterminantDirectory hq hs ha hb (c 0)
  have B : LayerDirectory (fun x => squarefreeQuotientDeterminantBank (q x) (size x) (a x)
    (b x)) := by
    apply broadcastFamilyDirectory n C
    intro shape block layer wire hf hj hl hw
    exact (quotientDeterminantDirectory (hq.comp hf) (hs.comp hf) (ha.comp hf) (hb.comp hf)
      hj).router
      id_mem_FP hl hw
  apply B.routeInto (LayerDirectory.source (n.mul n))
  intro shape layer wire hf _ hw
  let N := n.comp hf
  let i := hw.div N
  let active := ((ha.comp hf).sub (hb.comp hf)).add (c 1)
  exact .branch (i.lt active) (.copy ((i.mul (C.width.comp hf)).add (hw.mod N)))
    (DirectoryGate.constant false)

end RelativizedClasses
