import SchubertSandwich.Encodings.BitstringListRead

/-! # Indexed transformations of delimited bitstring tables -/

namespace Encodings

open Complexity LinearProgramming

/-- Transform an encoded table by using both the input index and the entry at that index. -/
def mapBitstringTable (entry : ℕ → List Bool → List Bool) (table : List Bool) : List Bool :=
  let count := (pairFst table).length
  pair (List.replicate count true) ((List.range count).flatMap fun i =>
    pair (entry i (bitstringListAt table i)) [])

/-- The bounded table transformation is polynomial time whenever each indexed entry map is. -/
theorem mapBitstringTable_mem_FP {T : List Bool → List Bool}
    {entry : List Bool → ℕ → List Bool → List Bool}
    (ht : T ∈ FP) (he : (fun z => entry (pairFst z) (pairFst (pairSnd z)).length (pairSnd
      (pairSnd z))) ∈ FP) :
    (fun z => mapBitstringTable (entry z) (T z)) ∈ FP := by
  have hc := UnaryFn.length (mem_FP_comp ht pairFst_mem_FP)
  have hread := bitstringListAt_mem_FP (mem_FP_comp pairFst_mem_FP ht) UnaryFn.index
  have hentry := mem_FP_comp (mem_FP_pair pairFst_mem_FP (mem_FP_pair pairSnd_mem_FP hread)) he
  have hmap : (fun y => entry (pairFst y) (pairSnd y).length
    (bitstringListAt (T (pairFst y)) (pairSnd y).length)) ∈ FP := by
    refine mem_FP_of_eq hentry fun x => ?_
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair]
  exact mem_FP_pair hc.mem_FP (flatMap_range_mem_FP'
    (e := fun z i => pair (entry z i (bitstringListAt (T z) i)) []) hc
    (mem_FP_pair hmap (constFn_mem_FP [])))

/-- The delimited table follows the original input order under a bounded transformation. -/
theorem mapBitstringTable_spec (xs : List (List Bool)) (entry : ℕ → List Bool → List Bool) :
    mapBitstringTable entry (bitstringListCode xs) = bitstringListCode (xs.mapIdx entry) := by
  simp only [mapBitstringTable, bitstringListCode, pairFst_pair, List.length_replicate,
    List.length_mapIdx]
  apply congrArg (pair (List.replicate xs.length true))
  have hmap : (List.range xs.length).map (fun i => entry i
      (bitstringListAt (bitstringListCode xs) i)) = xs.mapIdx entry := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hx : i < xs.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_mapIdx]
      rw [bitstringListAt_getElem xs i hx]
  change (List.range xs.length).flatMap (fun i =>
    pair (entry i (bitstringListAt (bitstringListCode xs) i)) []) = bitstringListBody
      (xs.mapIdx entry)
  rw [← hmap, bitstringListBody, List.flatMap_map]

/-- Concatenate encoded lists by joining their bodies and adding their unary counts. -/
def joinBitstringTables (a b : List Bool) : List Bool :=
  pair (pairFst a ++ pairFst b) (pairSnd a ++ pairSnd b)

/-- No table entries need decoding to concatenate two delimited tables. -/
theorem joinBitstringTables_mem_FP {A B : List Bool → List Bool} (ha : A ∈ FP) (hb : B ∈ FP) :
    (fun x => joinBitstringTables (A x) (B x)) ∈ FP :=
  mem_FP_pair (Cobham.appendFn_mem_FP (mem_FP_comp ha pairFst_mem_FP) (mem_FP_comp hb
    pairFst_mem_FP))
    (Cobham.appendFn_mem_FP (mem_FP_comp ha pairSnd_mem_FP) (mem_FP_comp hb pairSnd_mem_FP))

/-- Decoding the joined table gives the concatenated list. -/
theorem joinBitstringTables_spec (a b : List (List Bool)) :
    joinBitstringTables (bitstringListCode a) (bitstringListCode b) = bitstringListCode (a
      ++ b) := by
  simp only [joinBitstringTables, bitstringListCode, pairFst_pair, pairSnd_pair, List.length_append,
    List.replicate_add, bitstringListBody, List.flatMap_append]

end Encodings
