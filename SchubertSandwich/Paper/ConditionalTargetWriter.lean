import SchubertSandwich.Paper.ConditionalTargetNumeratorRead

/-! # Serializing the hard-table target -/

noncomputable section

namespace Sandwich

open Complexity Encodings RelativizedClasses LinearProgramming

private def targetVectorCode (b : Polynomial ℕ) (rank : List Bool → ℕ)
    (a : List Bool → List Bool) (z : List Bool) : List Bool :=
  pair (unaryList (coordinateDimension (rank z)))
    ((List.range (coordinateDimension (rank z))).flatMap
    fun i => pair (targetNumeratorCode b rank a (pair z (unaryList i))) [])

private theorem targetVectorCode_mem_FP (b : Polynomial ℕ) {rank : List Bool → ℕ}
    (hn : UnaryFn rank) {a : List Bool → List Bool}
    (ha : a ∈ FP) : targetVectorCode b rank a ∈ FP := by
  let d (z : List Bool) := coordinateDimension (rank z)
  let e (z : List Bool) (i : ℕ) := pair (targetNumeratorCode b rank a (pair z (unaryList i))) []
  let arg (w : List Bool) := pair (pairFst w) (unaryList (pairSnd w).length)
  have hdim : UnaryFn d := coordinateDimension_unary hn
  have harg : arg ∈ FP := mem_FP_pair pairFst_mem_FP UnaryFn.index.mem_FP
  have hnum : (targetNumeratorCode b rank a ∘ arg) ∈ FP :=
    mem_FP_comp harg (targetNumeratorCode_mem_FP b hn ha)
  have hitem : (fun w => e (pairFst w) (pairSnd w).length) ∈ FP :=
    mem_FP_pair (a := targetNumeratorCode b rank a ∘ arg) (b := fun _ => []) hnum
      (constFn_mem_FP [])
  have hbody := flatMap_range_mem_FP' (e := e) hdim hitem
  exact mem_FP_pair hdim.mem_FP hbody

private theorem targetVectorCode_spec (b : Polynomial ℕ) (rank : List Bool → ℕ)
    (a : List Bool → List Bool) (z : List Bool) (hn : 2 ≤ rank z) (hL : 2 ≤ (a z).length)
    (hb : Nat.clog 2 (100 * rank z) + 4 ≤ b.eval (rank z)) :
    targetVectorCode b rank a z =
      bitstringListCode (List.ofFn fun i : Fin (coordinateDimension (rank z)) =>
      DataEncode.bitstringEncode ((targetDyadicPair (b.eval (rank z))
        (fun r : Fin (a z).length => (a z).get r)).centerNum i)) := by
  unfold targetVectorCode bitstringListCode bitstringListBody
  simp only [List.length_ofFn, List.flatMap_def, List.map_ofFn]
  congr 1
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < coordinateDimension (rank z) := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
    exact congrArg (fun bits => pair bits [])
      (targetNumeratorCode_spec b rank a z hn hL hb ⟨i, hi'⟩)

/-- The selected table is serialized with unary denominator exponents and binary numerators. -/
def targetPairCode (b : Polynomial ℕ) (rank : List Bool → ℕ)
    (a : List Bool → List Bool) (z : List Bool) : List Bool :=
  let d := coordinateDimension (rank z)
  let L := (a z).length
  pair (pair (unaryList (b.eval (rank z) * (d * L))) (targetVectorCode b rank a z))
    (pair (unaryList (b.eval (rank z) * targetRadiusExponent d L))
      (DataEncode.bitstringEncode (1 : ℕ)))

/-- Both denominator exponents and all coordinates can be emitted in polynomial time. -/
theorem targetPairCode_mem_FP (b : Polynomial ℕ) {rank : List Bool → ℕ}
    (hn : UnaryFn rank) {a : List Bool → List Bool} (ha : a ∈ FP) :
    targetPairCode b rank a ∈ FP := by
  have hd := coordinateDimension_unary hn
  have hL := UnaryFn.length ha
  have hb := polynomial_eval_unary b hn
  have hcenter := hb.mul (hd.mul hL)
  have hrad := hb.mul (((UnaryFn.const 4).mul hd).mul (hL.add (UnaryFn.const 2)))
  exact mem_FP_pair (mem_FP_pair hcenter.mem_FP (targetVectorCode_mem_FP b hn ha))
    (mem_FP_pair hrad.mem_FP (constFn_mem_FP _))

/-- The writer produces the exact canonical dyadic pair used in the target argument. -/
theorem targetPairCode_spec (b : Polynomial ℕ) (rank : List Bool → ℕ)
    (a : List Bool → List Bool) (z : List Bool) (hn : 2 ≤ rank z) (hL : 2 ≤ (a z).length)
    (hb : Nat.clog 2 (100 * rank z) + 4 ≤ b.eval (rank z)) :
    targetPairCode b rank a z =
      (targetDyadicPair (d := coordinateDimension (rank z)) (b.eval (rank z))
        (fun r : Fin (a z).length => (a z).get r)).code := by
  unfold targetPairCode TargetDyadicPair.code
  dsimp only
  rw [targetVectorCode_spec b rank a z hn hL hb]
  rfl

end Sandwich
