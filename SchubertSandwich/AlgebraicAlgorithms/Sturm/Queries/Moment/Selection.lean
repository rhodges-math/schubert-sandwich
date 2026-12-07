import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Moment.MatchDirectory

/-! # Gather one signed moment word for each candidate row -/

namespace RelativizedClasses

open Complexity

/-- The match table is row-major with query as the low digit. -/
def sturmMomentSelectMatchAddress (q t wire : ℕ) : ℕ :=
  wire / 2 ^ t / 2 ^ q * 2 ^ t + wire % 2 ^ t

/-- Each addressed query word sits in the retained source frame. -/
def sturmMomentSelectValueAddress (q t : ℕ) (E : SturmMomentRegisters) (wire : ℕ) : ℕ :=
  2 ^ q * 2 ^ t + E.wordBit (wire % 2 ^ t) (wire / 2 ^ t % 2 ^ q)

/-- Read the matched word of each row, using zeros for inactive rows. -/
def sturmMomentSelect (S : LayerSchedule) (q t : ℕ) (E : SturmMomentRegisters) : LayerSchedule :=
  let matchAddress := sturmMomentSelectMatchAddress q t
  sturmSelectionSchedule (sturmMomentMatchFrame S q t E) t (2 ^ q * 2 ^ q)
    matchAddress matchAddress matchAddress (sturmMomentSelectValueAddress q t E)

/-- For an active row the selector returns the moment word at its query identifier, and otherwise it
returns zero. -/
theorem sturmMomentSelect_eval {S : LayerSchedule} {q t : ℕ} (E : SturmMomentRegisters)
    (input : Fin S.literalCount → Bool) (active : Fin (2 ^ q) → Bool) (id : Fin (2 ^ q) → Fin
      (2 ^ t))
    (h : SturmMomentKeyReads E (S.contents input S.depth) active id)
    (value : Fin (2 ^ t) → Fin (2 ^ q) → Bool)
    (hWords : ∀ j bit, S.contents input S.depth (E.wordBit j.val bit.val) = value j bit)
    (row bit : Fin (2 ^ q)) :
    (sturmMomentSelect S q t E).circuit.eval input ⟨row.val * 2 ^ q + bit.val,
      block_address_lt row bit⟩ =
      if active row then value (id row) bit else false := by
  let T := sturmMomentMatchFrame S q t E
  let out : Fin (2 ^ q * 2 ^ q) := ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩
  let select := sturmMomentSelectMatchAddress q t
  let word := sturmMomentSelectValueAddress q t E
  refine (sturmSelectionSchedule_eval (S := T) (p := t) select select select word input
    out).trans ?_
  have hMatch (j : Fin (2 ^ t)) :
      T.contents input T.depth (select (out.val * 2 ^ t + j.val)) = decide (active row = true
        ∧ id row = j) := by
    unfold select sturmMomentSelectMatchAddress
    rw [block_address_div out j, block_address_mod out j,
      show out.val / 2 ^ q = row.val from block_address_div row bit]
    exact sturmMomentMatch_read E input active id h row j
  have hVal (j : Fin (2 ^ t)) : T.contents input T.depth (word (out.val * 2 ^ t + j.val))
    = value j bit := by
    unfold word sturmMomentSelectValueAddress
    rw [block_address_div out j, block_address_mod out j,
      show out.val % 2 ^ q = bit.val from block_address_mod row bit]
    exact (sturmMomentMatch_retained (q := q) (t := t) E input _).trans (hWords j bit)
  apply Bool.eq_iff_iff.mpr
  simp only [hMatch, hVal, decide_eq_true_eq]
  by_cases ha : active row = true
  · rw [ite_eq_left ha]
    constructor
    · rintro ⟨j, ⟨_, hj⟩, _, _, hv⟩
      exact hj ▸ hv
    · intro hv
      exact ⟨id row, ⟨ha, rfl⟩, ⟨ha, rfl⟩, ⟨ha, rfl⟩, hv⟩
  · rw [ite_eq_right ha]
    constructor
    · rintro ⟨j, ⟨he, _⟩, _⟩
      exact (ha he).elim
    · exact fun no => (Bool.false_ne_true no).elim

/-- The moment selector has a polynomial-time directory from its packed moment-register
addresses. -/
theorem sturmMomentSelectDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t)
    {E : List Bool → SturmMomentRegisters} (hE : SturmMomentRegisterDirectory E) :
    LayerDirectory (fun x => sturmMomentSelect (S x) (q x) (t x) (E x)) := by
  let n := DirectoryNat.twoPow hq
  let queries := DirectoryNat.twoPow ht
  have hMatch : SturmBitAddress (fun x => sturmMomentSelectMatchAddress (q x) (t x)) := by
    intro shape wire hs hw
    let Q := queries.comp hs
    exact ((((hw.div Q).div (n.comp hs)).mul Q).add (hw.mod Q))
  have hWord : SturmBitAddress (fun x => sturmMomentSelectValueAddress (q x) (t x) (E x)) := by
    intro shape wire hs hw
    let Q := queries.comp hs
    let N := n.comp hs
    exact (N.mul Q).add (hE.wordBit hs (hw.mod Q) ((hw.div Q).mod N))
  exact sturmSelectionScheduleDirectory (sturmMomentMatchDirectory hS hq ht hE) ht (n.mul n)
    hMatch hMatch hMatch hWord

end RelativizedClasses
