import SchubertSandwich.Encodings.PermutationCode

/-!
# Polynomial-time external permutation translation

The parser caps every unary value by the input length or rank. Token iteration, canonical
serialization and permutation validation therefore give one polynomial-time total translation.
-/

noncomputable section

namespace Encodings

open Complexity LinearProgramming
open scoped Classical

/-- The total rank of an external code is polynomial-time in unary. -/
theorem paperRank_unary {code : List Bool → List Bool} (hcode : code ∈ FP) :
    UnaryFn fun z => paperRank (code z) :=
  positiveValueBound_unary ((UnaryFn.length hcode).add (UnaryFn.const 1)) hcode

/-- Every queried external entry is polynomial-time in unary at its rank-dependent cap. -/
theorem paperEntry_unary {code : List Bool → List Bool} {index : List Bool → ℕ}
    (hcode : code ∈ FP) (hindex : UnaryFn index) :
    UnaryFn fun z => paperEntry (code z) (index z) :=
  positiveValueBound_unary ((paperRank_unary hcode).add (UnaryFn.const 1))
    (tokenTail_mem_FP hcode (hindex.add (UnaryFn.const 1)))

/-- Serializing a queried component list in the existing natural-list format is polynomial-time. -/
theorem paperList_encode_mem_FP {code : List Bool → List Bool} {component : List Bool → ℕ}
    (hcode : code ∈ FP) (hcomponent : UnaryFn component) :
    (fun z => DataEncode.bitstringEncode (paperList (code z) (component z))) ∈ FP := by
  have hrank := paperRank_unary hcode
  have hcode1 := mem_FP_comp pairFst_mem_FP hcode
  have hindex := ((hcomponent.comp pairFst_mem_FP).mul
    (hrank.comp pairFst_mem_FP)).add UnaryFn.index
  have hentry := natEncode_mem_FP ((paperEntry_unary hcode1 hindex).sub (UnaryFn.const 1))
  have hbody := flatMap_range_mem_FP'
    (e := fun z i => DataEncode.bitstringEncode
      (paperEntry (code z) (component z * paperRank (code z) + i) - 1)) hrank hentry
  refine mem_FP_of_eq (mem_FP_comp
    (Cobham.appendFn_mem_FP hbody (constFn_mem_FP [true])) (Cobham.cons_mem_FP false)) ?_
  intro z
  rw [paperList, DataEncode.bitstringEncode_list]
  simp only [List.map_map, List.flatMap_def]
  rfl

/-- The sole internal candidate serializer is polynomial-time on every external string. -/
theorem paperTripleCandidate_mem_FP {code : List Bool → List Bool} (hcode : code ∈ FP) :
    (fun z => paperTripleCandidate (code z)) ∈ FP := by
  have h0 := paperList_encode_mem_FP hcode (UnaryFn.const 0)
  have h1 := paperList_encode_mem_FP hcode (UnaryFn.const 1)
  have h2 := paperList_encode_mem_FP hcode (UnaryFn.const 2)
  have hbody := Cobham.appendFn_mem_FP h0 (Cobham.appendFn_mem_FP h1 h2)
  refine mem_FP_of_eq (mem_FP_comp
    (Cobham.appendFn_mem_FP hbody (constFn_mem_FP [true])) (Cobham.cons_mem_FP false)) ?_
  intro z
  rw [paperTripleCandidate, encodeTriple, DataEncode.bitstringEncode_list]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]
  rfl

/-- Complete external-token, range, permutation and exact-end validation is polynomial-time. -/
theorem paperTripleValid_fpPred : FPPred PaperTripleValid := by
  have hlength := UnaryFn.length id_mem_FP
  have hrank := paperRank_unary id_mem_FP
  have hheader := positiveToken_fpPred (hlength.add (UnaryFn.const 1)) id_mem_FP
  have hbound := FPPred.le hrank hlength
  have htail := tokenTail_mem_FP pairFst_mem_FP (UnaryFn.index.add (UnaryFn.const 1))
  have htoken := positiveToken_fpPred
    ((hrank.comp pairFst_mem_FP).add (UnaryFn.const 1)) htail
  have hrange := FPPred.le (paperEntry_unary pairFst_mem_FP UnaryFn.index)
    (hrank.comp pairFst_mem_FP)
  have hentries := FPPred.forall_lt ((UnaryFn.const 3).mul hrank) (htoken.and hrange)
  have hentries' : FPPred fun code => ∀ index < 3 * paperRank code,
      PositiveToken (paperRank code + 1) (tokenTail code (index + 1)) ∧
        paperEntry code index ≤ paperRank code := by
    apply hentries.of_iff
    intro code
    simp only [id_eq, pairFst_pair, pairSnd_pair, List.length_replicate]
  have hend := FPPred.eqString
    (tokenTail_mem_FP id_mem_FP (((UnaryFn.const 3).mul hrank).add (UnaryFn.const 1)))
    (constFn_mem_FP [])
  have hpermutations := validPermutationTriple_fpPred.comp
    (paperTripleCandidate_mem_FP id_mem_FP)
  exact (hheader.and (hbound.and (hentries'.and (hend.and hpermutations)))).of_iff
    fun _ => Iff.rfl

/-- The exact external permutation encoding has one unconditional polynomial-time translation. -/
theorem paperTripleToInternal_mem_FP : paperTripleToInternal ∈ FP := by
  classical
  exact FPPred.ite_mem_FP paperTripleValid_fpPred (paperTripleCandidate_mem_FP id_mem_FP)
    (constFn_mem_FP [])

end Encodings
