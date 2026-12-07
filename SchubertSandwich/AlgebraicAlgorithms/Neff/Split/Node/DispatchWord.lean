import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.DispatchCoreDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.BitTests

/-! # Word dispatch: select `branch k` for a word `k` stored in the input

Slot `j` of the mask tests `word ≠ j` by a balanced disjunction of the bitwise differences and
negates it; the indexed dispatch then returns the result of `branch k`. -/

namespace RelativizedClasses

open Complexity

/-- Slot `j`, bit `b`: bit `b` of the word, negated when bit `b` of `j` is set. -/
def wordNeRoute (q o wire : ℕ) : AddressedGate :=
  if (wire / 2 ^ q).testBit (wire % 2 ^ q) then .neg (o + wire % 2 ^ q) else .copy
    (o + wire % 2 ^ q)

/-- Compare the addressed word with each candidate integer in the dispatch range. -/
abbrev wordNeBank (q L o : ℕ) : LayerSchedule :=
  (bitSource L).routeInto ((balancedDisjunction q).replicate (2 ^ q)) (wordNeRoute q o)

/-- The one-hot slot of the word at offset `o`. -/
abbrev wordMask (q L o : ℕ) : LayerSchedule :=
  (wordNeBank q L o).routeInto (bitSource (2 ^ q)) (fun j => .neg (j * 2 ^ q))

/-- The word dispatch over `branch k`, `k < 2 ^ q`, for the word at offset `o` of the input. -/
abbrev wordDispatch (branch : ℕ → LayerSchedule) (q L o Wb Db R : ℕ) : LayerSchedule :=
  indexedDispatch (wordMask q L o) branch q Wb Db R

/-- Embedding a bounded natural in the modular word preserves its addressed binary bits. -/
theorem nodeModularBit_natCast_of_lt {q k : ℕ} (hk : k < 2 ^ q) (b : Fin (2 ^ q)) :
    modularBit ((k : ℕ) : ZMod (2 ^ (2 ^ q))) b = k.testBit b.val := by
  unfold modularBit
  have hq : 2 ^ q ≤ 2 ^ (2 ^ q) := Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hk.trans_le hq)]

/-- Two integers in the dispatch range differ exactly when some bounded-position bit differs. -/
theorem ne_iff_exists_testBit_ne {q j k : ℕ} (hj : j < 2 ^ q) (hk : k < 2 ^ q) :
    j ≠ k ↔ ∃ b : Fin (2 ^ q), j.testBit b.val ≠ k.testBit b.val := by
  constructor
  · intro hne
    by_contra hall
    simp only [not_exists, ne_eq, not_not] at hall
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 2 ^ q
    · exact hall ⟨i, hi⟩
    · have hq : 2 ^ q ≤ 2 ^ i :=
        Nat.pow_le_pow_right (by norm_num) (le_trans Nat.lt_two_pow_self.le (not_lt.mp hi))
      rw [Nat.testBit_lt_two_pow (hj.trans_le hq), Nat.testBit_lt_two_pow (hk.trans_le hq)]
  · rintro ⟨b, hb⟩ rfl
    exact hb rfl

private theorem eval_testBit_gate (c : Bool) (x : ℕ) (r : ℕ → Bool) :
    (if c = true then AddressedGate.neg x else AddressedGate.copy x).eval r =
      if c = true then !(r x) else r x := by
  cases c <;> rfl

section

variable {q L o k : ℕ}

/-- The comparison lane reports whether its candidate differs from the stored integer. -/
theorem wordNeBank_flag (ho : o + 2 ^ q ≤ L) (hk : k < 2 ^ q) (input : Fin L → Bool)
    (hin : ∀ b : Fin (2 ^ q), input ⟨o + b.val, by have := b.isLt; omega⟩ =
      modularBit ((k : ℕ) : ZMod (2 ^ (2 ^ q))) b)
    (j : Fin (2 ^ q)) :
    (wordNeBank q L o).contents input (wordNeBank q L o).depth (j.val * 2 ^ q) =
      decide (j.val ≠ k) := by
  have h0 : 0 < 2 ^ q := Nat.two_pow_pos q
  let inputs' : Fin (2 ^ q) → Fin (balancedDisjunction q).literalCount → Bool := fun i b =>
    if i.val.testBit b.val = true then !(k.testBit b.val) else k.testBit b.val
  rw [LayerSchedule.routeInto_contents]
  have hnext : (fun w : Fin ((balancedDisjunction q).replicate (2 ^ q)).literalCount =>
      (wordNeRoute q o w.val).eval ((bitSource L).contents input (bitSource L).depth)) =
      (balancedDisjunction q).packBlocks inputs' := by
    funext w
    unfold wordNeRoute LayerSchedule.packBlocks
    rw [dite_eq_left (show w.val % (balancedDisjunction q).width < (balancedDisjunction
      q).literalCount
      from Nat.mod_lt _ h0), eval_testBit_gate]
    have hb : w.val % 2 ^ q < 2 ^ q := Nat.mod_lt _ h0
    have e : (bitSource L).contents input (bitSource L).depth (o + w.val % 2 ^ q) =
        k.testBit (w.val % 2 ^ q) :=
      (bitSource_contents input ⟨o + w.val % 2 ^ q, by omega⟩).trans
        ((hin ⟨w.val % 2 ^ q, hb⟩).trans (nodeModularBit_natCast_of_lt hk _))
    rw [e]
  rw [hnext]
  have e := LayerSchedule.replicate_contents (balancedDisjunction q) inputs'
    (balancedDisjunction q).depth j ⟨0, h0⟩
  rw [Nat.add_zero] at e
  refine e.trans ?_
  rw [← LayerSchedule.eval_eq_contents (balancedDisjunction q) _ ⟨0, Nat.one_pos⟩,
    show (⟨0, Nat.one_pos⟩ : Fin (balancedDisjunction q).resultCount) = 0 from rfl,
    balancedDisjunction_eval]
  congr 1
  refine propext ((?_ : _ ↔ _).trans (ne_iff_exists_testBit_ne j.isLt hk).symm)
  refine exists_congr fun b => ?_
  simp only [inputs']
  cases j.val.testBit b.val <;> cases k.testBit b.val <;> decide

/-- The selector marks exactly the candidate equal to the input word. -/
theorem wordMask_onehot (ho : o + 2 ^ q ≤ L) (hk : k < 2 ^ q) (input : Fin L → Bool)
    (hin : ∀ b : Fin (2 ^ q), input ⟨o + b.val, by have := b.isLt; omega⟩ =
      modularBit ((k : ℕ) : ZMod (2 ^ (2 ^ q))) b)
    (j : Fin (2 ^ q)) :
    (wordMask q L o).contents input (wordMask q L o).depth j.val = true ↔ j = ⟨k, hk⟩ := by
  rw [LayerSchedule.routeInto_contents]
  refine (Eq.congr_left (bitSource_contents _ j)).trans ?_
  rw [AddressedGate.eval, wordNeBank_flag ho hk input hin j]
  simp only [ne_eq, decide_not, Bool.not_not, decide_eq_true_eq]
  exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩

/-- **Word dispatch.** If the input holds the word `k < 2 ^ q` at offset `o`, the dispatch
returns the result bits of `branch k`. -/
theorem wordDispatch_contents (branch : ℕ → LayerSchedule) (Wb Db R : ℕ)
    (hL : ∀ j, j < 2 ^ q → (branch j).literalCount = L)
    (hR : ∀ j, j < 2 ^ q → (branch j).resultCount = R)
    (hW : ∀ j, j < 2 ^ q → (branch j).width ≤ Wb)
    (hD : ∀ j, j < 2 ^ q → (branch j).depth ≤ Db)
    (ho : o + 2 ^ q ≤ L) (hk : k < 2 ^ q) (input : Fin L → Bool)
    (hin : ∀ b : Fin (2 ^ q), input ⟨o + b.val, by have := b.isLt; omega⟩ =
      modularBit ((k : ℕ) : ZMod (2 ^ (2 ^ q))) b)
    (b : ℕ) (hb : b < R) :
    (wordDispatch branch q L o Wb Db R).contents input (wordDispatch branch q L o Wb Db R).depth b =
      (branch k).contents (fun i => input (Fin.cast (hL k hk) i)) (branch k).depth b :=
  indexedDispatch_contents (wordMask q L o) branch q Wb Db R rfl hL hR hW hD input ⟨k, hk⟩
    (wordMask_onehot ho hk input hin) b hb

end

section

variable {q L o : List Bool → ℕ}

/-- The integer equality mask has a uniform connection directory. -/
theorem wordMask_directory (hq : UnaryFn q) (hL : DirectoryNat L) (ho : DirectoryNat o) :
    LayerDirectory (fun x => wordMask (q x) (L x) (o x)) := by
  have hbank : LayerDirectory (fun x => wordNeBank (q x) (L x) (o x)) := by
    refine (LayerDirectory.source hL).routeInto
      ((balancedDisjunctionDirectory hq).replicate (DirectoryNat.twoPow hq)) ?_
    intro shape layer wire hf _ hw
    let N := (DirectoryNat.twoPow hq).comp hf
    let O := ho.comp hf
    exact DirectoryGate.branch (DirectoryNat.testBit (hw.div N) (hw.mod N))
      (DirectoryGate.neg (O.add (hw.mod N))) (DirectoryGate.copy (O.add (hw.mod N)))
  refine hbank.routeInto (LayerDirectory.source (DirectoryNat.twoPow hq)) ?_
  intro shape layer wire hf _ hw
  exact DirectoryGate.neg (hw.mul ((DirectoryNat.twoPow hq).comp hf))

/-- Comparing all candidate words takes depth `q + 2`. -/
theorem wordMask_depth (q L o : ℕ) : (wordMask q L o).depth = q + 2 := by
  change (0 + (1 + q)) + (1 + 0) = _
  omega

/-- The integer equality mask has depth computable in unary from the word exponent. -/
theorem wordMask_depth_unary (hq : UnaryFn q) :
    UnaryFn (fun x => (wordMask (q x) (L x) (o x)).depth) :=
  (hq.add (UnaryFn.const 2)).of_eq (fun x => (wordMask_depth (q x) (L x) (o x)).symm)

/-- **Directory of the word dispatch.** -/
theorem wordDispatch_directory {branch : List Bool → ℕ → LayerSchedule} {Wb Db R : List Bool → ℕ}
    (hbranch : ∀ {shape : List Bool → List Bool} {block : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat block → LayerDirectory (fun x => branch (shape x) (block x)))
    (hq : UnaryFn q) (hL : DirectoryNat L) (ho : DirectoryNat o)
    (hWb : DirectoryNat Wb) (hDb : DirectoryNat Db) (hR : DirectoryNat R) :
    LayerDirectory (fun x => wordDispatch (branch x) (q x) (L x) (o x) (Wb x) (Db x) (R x)) :=
  indexedDispatch_directory (wordMask_directory hq hL ho) hbranch hq hWb hDb hR

/-- **Unary depth of the word dispatch.** -/
theorem wordDispatch_depth_unary {branch : List Bool → ℕ → LayerSchedule} {Wb Db R : List Bool → ℕ}
    (hq : UnaryFn q) (hDb : UnaryFn Db) (hD : ∀ x d, d < 2 ^ q x → (branch x d).depth ≤ Db x) :
    UnaryFn (fun x => (wordDispatch (branch x) (q x) (L x) (o x) (Wb x) (Db x) (R x)).depth) :=
  indexedDispatch_depth_unary (arm := branch) (wordMask_depth_unary hq) hq hDb
    (fun x => hD x 0 (Nat.two_pow_pos (q x)))

end

end RelativizedClasses
