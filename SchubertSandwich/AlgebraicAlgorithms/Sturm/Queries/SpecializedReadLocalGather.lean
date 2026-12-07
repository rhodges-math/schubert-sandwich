import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadSelect

/-! # Select each local factor at three consecutive pivot positions -/

namespace RelativizedClasses

open Complexity

/-- The last tag varies fastest in the local-factor table. -/
def sturmTriplePosition (N u v w : ℕ) : ℕ := (u * N + v) * N + w

private theorem sturmTripleSize (q : ℕ) : 2 ^ (q + q + q) = (2 ^ q * 2 ^ q) * 2 ^ q := by
  rw [pow_add, pow_add]

private theorem sturmTriplePositions {N : ℕ} (u v w : Fin N) :
    (sturmTriplePosition N u.val v.val w.val / N / N = u.val) ∧
    (sturmTriplePosition N u.val v.val w.val / N % N = v.val) ∧
    (sturmTriplePosition N u.val v.val w.val % N = w.val) := by
  let uv : Fin (N * N) := ⟨u.val * N + v.val, block_address_lt u v⟩
  change (((uv.val * N + w.val) / N / N = u.val) ∧
    ((uv.val * N + w.val) / N % N = v.val) ∧ ((uv.val * N + w.val) % N = w.val))
  rw [block_address_div uv w, block_address_mod uv w]
  exact ⟨block_address_div u v, block_address_mod u v, rfl⟩

private theorem sturmTripleWitness (q : ℕ) (u v w : Fin (2 ^ q)) :
    sturmTriplePosition (2 ^ q) u.val v.val w.val < 2 ^ (q + q + q) := by
  rw [sturmTripleSize]
  exact block_address_lt (⟨u.val * 2 ^ q + v.val, block_address_lt u v⟩ :
    Fin (2 ^ q * 2 ^ q)) w

private theorem exists_sturmTriple {q : ℕ} (i : Fin (2 ^ (q + q + q))) :
    ∃ u v w : Fin (2 ^ q), i.val = sturmTriplePosition (2 ^ q) u.val v.val w.val := by
  let j := i.cast (sturmTripleSize q)
  obtain ⟨uv, w, h⟩ := exists_block_address j
  obtain ⟨u, v, huv⟩ := exists_block_address uv
  refine ⟨u, v, w, ?_⟩
  change j.val = _
  rw [h, huv]
  rfl

/-- The three rank masks are read at the positions i, i+1 and i+2. -/
def sturmLocalRankAddress (q base shift wire : ℕ) : ℕ :=
  let N := 2 ^ q
  let term := wire % 2 ^ (q + q + q)
  let index := if shift = 0 then term / N / N else if shift = 1 then term / N % N else term % N
  base + ((wire / 2 ^ (q + q + q) / 2 + shift) * N + index)

/-- Two bits are stored consecutively in each local-factor slot. -/
def sturmLocalValueAddress (q base wire : ℕ) : ℕ :=
  base + (wire % 2 ^ (q + q + q) * 2 + wire / 2 ^ (q + q + q) % 2)

/-- Read the local-factor tags at every ordered pivot triple, in parallel. -/
def sturmLocalGather (S : LayerSchedule) (q rankBase valueBase : ℕ) : LayerSchedule :=
  sturmSelectionSchedule S (q + q + q) (2 ^ q * 2)
    (sturmLocalRankAddress q rankBase 0) (sturmLocalRankAddress q rankBase 1)
    (sturmLocalRankAddress q rankBase 2) (sturmLocalValueAddress q valueBase)

/-- The local factor bit is the column indexed by the three unique selected degree tags. -/
theorem sturmLocalGather_read {S : LayerSchedule} {q rankBase valueBase : ℕ}
    (input : Fin S.literalCount → Bool) (rank u v w : Fin (2 ^ q)) (bit : Fin 2)
    (hLeft : ∀ j : Fin (2 ^ q), S.contents input S.depth (rankBase + (rank.val * 2 ^ q + j.val))
      = decide (j = u))
    (hMiddle : ∀ j : Fin (2 ^ q), S.contents input S.depth (rankBase + ((rank.val + 1) * 2
      ^ q + j.val)) =
      decide (j = v))
    (hRight : ∀ j : Fin (2 ^ q), S.contents input S.depth (rankBase + ((rank.val + 2) * 2 ^
      q + j.val)) =
      decide (j = w)) :
    (sturmLocalGather S q rankBase valueBase).circuit.eval input
      ⟨rank.val * 2 + bit.val, block_address_lt rank bit⟩ =
      S.contents input S.depth (valueBase + (sturmTriplePosition (2 ^ q) u.val v.val w.val * 2
        + bit.val)) := by
  let out : Fin (2 ^ q * 2) := ⟨rank.val * 2 + bit.val, block_address_lt rank bit⟩
  unfold sturmLocalGather
  refine (sturmSelectionSchedule_eval (sturmLocalRankAddress q rankBase 0)
    (sturmLocalRankAddress q rankBase 1) (sturmLocalRankAddress q rankBase 2)
    (sturmLocalValueAddress q valueBase) input out).trans ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have hTest (term : Fin (2 ^ (q + q + q))) (a b c : Fin (2 ^ q))
      (he : term.val = sturmTriplePosition (2 ^ q) a.val b.val c.val) :
      let k := out.val * 2 ^ (q + q + q) + term.val
      S.contents input S.depth (sturmLocalRankAddress q rankBase 0 k) = true ∧
        S.contents input S.depth (sturmLocalRankAddress q rankBase 1 k) = true ∧
        S.contents input S.depth (sturmLocalRankAddress q rankBase 2 k) = true ∧
        S.contents input S.depth (sturmLocalValueAddress q valueBase k) = true ↔
      a = u ∧ b = v ∧ c = w ∧
        S.contents input S.depth (valueBase + (sturmTriplePosition (2 ^ q) a.val b.val c.val
          * 2 + bit.val)) =
          true := by
    intro k
    obtain ⟨ha, hb, hc⟩ := sturmTriplePositions a b c
    dsimp only [k, sturmLocalRankAddress, sturmLocalValueAddress]
    rw [block_address_mod out term, block_address_div out term]
    rw [show out.val / 2 = rank.val from block_address_div rank bit,
      show out.val % 2 = bit.val from block_address_mod rank bit]
    simp only [he, ha, hb, hc, ite_true, ite_false, Nat.reduceEqDiff, Nat.add_zero,
      hLeft a, hMiddle b, hRight c, decide_eq_true_eq]
  constructor
  · rintro ⟨term, ht⟩
    obtain ⟨a, b, c, he⟩ := exists_sturmTriple term
    obtain ⟨rfl, rfl, rfl, result⟩ := (hTest term a b c he).mp ht
    exact result
  · intro h
    let term : Fin (2 ^ (q + q + q)) := ⟨_, sturmTripleWitness q u v w⟩
    exact ⟨term, (hTest term u v w rfl).mpr ⟨rfl, rfl, rfl, h⟩⟩

private theorem sturmLocalRankAddress_directory {q base : List Bool → ℕ}
    (hq : UnaryFn q) (hb : DirectoryNat base) (shift : ℕ) :
    SturmBitAddress (fun x => sturmLocalRankAddress (q x) (base x) shift) := by
  intro shape wire hs hi
  let c := DirectoryNat.constant
  let N := (DirectoryNat.twoPow hq).comp hs
  let T := (DirectoryNat.twoPow ((hq.add hq).add hq)).comp hs
  let term := hi.mod T
  let index := DirectoryNat.branch ((c shift).eq (c 0)) ((term.div N).div N)
    (DirectoryNat.branch ((c shift).eq (c 1)) ((term.div N).mod N) (term.mod N))
  exact (hb.comp hs).add (((((hi.div T).div (c 2)).add (c shift)).mul N).add index)

/-- The circuit that gathers local signs by pivot rank is polynomial-time addressable on the packed
rank and value fields. -/
theorem sturmLocalGatherDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q rankBase valueBase : List Bool → ℕ} (hq : UnaryFn q)
    (hr : DirectoryNat rankBase) (hv : DirectoryNat valueBase) :
    LayerDirectory (fun x => sturmLocalGather (S x) (q x) (rankBase x) (valueBase x)) := by
  unfold sturmLocalGather
  let q3 := (hq.add hq).add hq
  let two := DirectoryNat.constant 2
  apply sturmSelectionScheduleDirectory hS q3 ((DirectoryNat.twoPow hq).mul two)
    (sturmLocalRankAddress_directory hq hr 0) (sturmLocalRankAddress_directory hq hr 1)
    (sturmLocalRankAddress_directory hq hr 2)
  intro shape wire hs hi
  let T := (DirectoryNat.twoPow q3).comp hs
  exact (hv.comp hs).add (((hi.mod T).mul two).add ((hi.div T).mod two))

end RelativizedClasses
