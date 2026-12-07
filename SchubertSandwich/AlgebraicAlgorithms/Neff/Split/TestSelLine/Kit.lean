import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelLine.Bounds
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.LeafFrame
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Sum
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerLayout
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Subtract
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordZero
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.Disjunction
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.AdderDirectory

/-! # Tests selection, line gadgets: small schedule kit

* `gateLayer S n route`: one layer of gates on the results of `S`;
* `selBlockRoute`: feed the packed inputs of a replicated schedule block by block;
* `selWordSumRoute`: feed `wordSumSchedule q` summand by summand;
* `orWord S offset q`: some bit of a word of `S` is set;
* `flagBank S offset q`: per word `j < 2 ^ q` of a plane of `S`, some bit is set.
-/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-! ## One layer of gates -/

/-- One layer of gates on the results of `S`. -/
abbrev gateLayer (S : LayerSchedule) (n : ℕ) (route : ℕ → AddressedGate) : LayerSchedule :=
  S.routeInto (bitSource n) route

/-- Each appended gate evaluates on the previous schedule's terminal registers. -/
theorem gateLayer_contents (S : LayerSchedule) (n : ℕ) (route : ℕ → AddressedGate)
    (input : Fin S.literalCount → Bool) {i : ℕ} (hi : i < n) :
    (gateLayer S n route).contents input (gateLayer S n route).depth i =
      (route i).eval (S.contents input S.depth) := by
  rw [LayerSchedule.routeInto_contents]
  exact bitSource_contents _ ⟨i, hi⟩

/-- The extended schedule has a uniform directory from its source and router. -/
theorem gateLayerDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {n : List Bool → ℕ} (hn : DirectoryNat n) {route : List Bool → ℕ → AddressedGate}
    (hr : DirectoryRouter (fun shape _ wire => route shape wire)) :
    LayerDirectory (fun x => gateLayer (S x) (n x) (route x)) :=
  hS.routeInto (LayerDirectory.source hn) hr

/-! ## Block routes -/

/-- Packed input wire of a replicated schedule, from a gate per `(block, literal)`. -/
def selBlockRoute (width literals : ℕ) (g : ℕ → ℕ → AddressedGate) (wire : ℕ) : AddressedGate :=
  if wire % width < literals then g (wire / width) (wire % width) else .constant false

/-- Routing each block independently gives the packed input for the replicated schedule. -/
theorem selBlockRoute_pack (s : LayerSchedule) {blocks : ℕ} (g : ℕ → ℕ → AddressedGate)
    (read : ℕ → Bool) :
    (fun w : Fin (blocks * s.width) => (selBlockRoute s.width s.literalCount g w.val).eval read) =
      s.packBlocks (fun b i => (g b.val i.val).eval read) := by
  funext w
  unfold selBlockRoute LayerSchedule.packBlocks
  by_cases h : w.val % s.width < s.literalCount
  · simp only [h, ↓reduceIte, ↓reduceDIte]
  · simp only [h, ↓reduceIte, ↓reduceDIte, AddressedGate.eval]

/-- Each block of a replicated schedule runs on its corresponding routed input. -/
theorem replicate_selBlockRoute (s : LayerSchedule) {blocks : ℕ} (g : ℕ → ℕ → AddressedGate)
    (read : ℕ → Bool) (b : Fin blocks) (j : Fin s.width) :
    (s.replicate blocks).contents
        (fun w => (selBlockRoute s.width s.literalCount g w.val).eval read)
        (s.replicate blocks).depth (b.val * s.width + j.val) =
      s.contents (fun i => (g b.val i.val).eval read) s.depth j.val := by
  rw [selBlockRoute_pack s g read]
  exact s.replicate_contents _ _ b j

/-- Uniform block inputs give a directory for the shared block router. -/
theorem selBlockRoute_directory {width literals : List Bool → ℕ} (hw : DirectoryNat width)
    (hl : DirectoryNat literals) {g : List Bool → ℕ → ℕ → AddressedGate}
    (hg : ∀ {shape : List Bool → List Bool} {b i : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat b → DirectoryNat i → DirectoryGate (fun x => g (shape x) (b x) (i x))) :
    DirectoryRouter (fun shape _ wire => selBlockRoute (width shape) (literals shape)
      (g shape) wire) := by
  intro shape layer wire hs _ hwire
  let W := hw.comp hs
  exact .branch ((hwire.mod W).lt (hl.comp hs)) (hg hs (hwire.div W) (hwire.mod W))
    (DirectoryGate.constant false)

/-! ## Feeding a word sum -/

/-- Input wire of `wordSumSchedule q` from a gate per `(summand, bit)`. -/
def selWordSumRoute (q : ℕ) (g : ℕ → ℕ → AddressedGate) : ℕ → AddressedGate :=
  selBlockRoute (carryAdderSchedule q).width (carryAdderSchedule q).literalCount
    (fun b i => if i < 2 ^ q then g b i else .constant false)

/-- The routed operands pack the modular words expected by the word sum. -/
theorem selWordSumRoute_inputs {q : ℕ} (g : ℕ → ℕ → AddressedGate) (read : ℕ → Bool)
    (values : ℕ → Word q)
    (hg : ∀ b : Fin (2 ^ q), ∀ i : Fin (2 ^ q), (g b.val i.val).eval read = modularBit
      (values b.val) i) :
    (fun w : Fin (wordSumSchedule q).literalCount => (selWordSumRoute q g w.val).eval read) =
      wordSumInputs values := by
  have h := selBlockRoute_pack (blocks := 2 ^ q) (carryAdderSchedule q)
    (fun b i => if i < 2 ^ q then g b i else .constant false) read
  unfold selWordSumRoute
  refine h.trans ?_
  unfold wordSumInputs
  congr 1
  funext b i
  unfold carryInputs
  by_cases hi : i.val < 2 ^ q
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
    exact hg b ⟨i.val, hi⟩
  · simp only [hi, ↓reduceIte, ↓reduceDIte, AddressedGate.eval]

/-- The word-sum circuit writes the modular bits of the sum of its routed words. -/
theorem selWordSum_routed {q : ℕ} (g : ℕ → ℕ → AddressedGate) (read : ℕ → Bool)
    (values : ℕ → Word q)
    (hg : ∀ b : Fin (2 ^ q), ∀ i : Fin (2 ^ q), (g b.val i.val).eval read = modularBit
      (values b.val) i)
    (i : Fin (2 ^ q)) :
    (wordSumSchedule q).contents (fun w => (selWordSumRoute q g w.val).eval read)
      (wordSumSchedule q).depth i.val = modularBit (∑ j ∈ Finset.range (2 ^ q), values j) i := by
  rw [selWordSumRoute_inputs g read values hg]
  have hr : (2 ^ q : ℕ) ≤ (wordSumSchedule q).resultCount := by
    change 2 ^ q ≤ (carryAdderSchedule q).resultCount
    rfl
  rw [← wordSumSchedule_eval values i]
  exact ((wordSumSchedule q).eval_eq_contents _ (i.castLE hr)).symm

/-! ## Disjunctions of words -/

/-- Some bit of the word at `offset` of `S` is set. -/
abbrev orWord (S : LayerSchedule) (offset q : ℕ) : LayerSchedule :=
  S.routeInto (balancedDisjunction q) (fun i => .copy (offset + i))

/-- The result is true exactly when the addressed source word has some set bit. -/
theorem orWord_contents (S : LayerSchedule) (offset q : ℕ) (input : Fin S.literalCount → Bool) :
    (orWord S offset q).contents input (orWord S offset q).depth 0 =
      decide (∃ i : Fin (2 ^ q), S.contents input S.depth (offset + i.val) = true) := by
  rw [LayerSchedule.routeInto_contents]
  rw [← (balancedDisjunction q).eval_eq_contents _ ⟨0, Nat.one_pos⟩]
  exact balancedDisjunction_eval _

/-- Per word `j < count` (stride `stride`) at `offset` of `S`: some bit is set (result `j * 2 ^
q`). -/
abbrev flagBank (S : LayerSchedule) (offset stride q count : ℕ) : LayerSchedule :=
  S.routeInto ((balancedDisjunction q).replicate count)
    (selBlockRoute (2 ^ q) (2 ^ q) (fun b i => .copy (offset + (b * stride + i))))

/-- Each flag indicates a set bit in its own source word. -/
theorem flagBank_contents (S : LayerSchedule) (offset stride q count : ℕ)
    (input : Fin S.literalCount → Bool) (j : Fin count) :
    (flagBank S offset stride q count).contents input (flagBank S offset stride q count).depth
        (j.val * 2 ^ q) =
      decide (∃ i : Fin (2 ^ q), S.contents input S.depth (offset + (j.val * stride + i.val))
        = true) := by
  rw [LayerSchedule.routeInto_contents]
  have h := replicate_selBlockRoute (balancedDisjunction q)
    (fun b i => .copy (offset + (b * stride + i))) (S.contents input S.depth) j
    ⟨0, Nat.two_pow_pos q⟩
  rw [Nat.add_zero] at h
  refine h.trans ?_
  rw [← (balancedDisjunction q).eval_eq_contents _ ⟨0, Nat.one_pos⟩]
  exact balancedDisjunction_eval _

/-- The strided flag bank has a uniform directory from its source and indexing fields. -/
theorem flagBankDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {offset stride count : List Bool → ℕ} (ho : DirectoryNat offset) (hst : DirectoryNat stride)
    (hc : DirectoryNat count) {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => flagBank (S x) (offset x) (stride x) (q x) (count x)) := by
  let n := DirectoryNat.twoPow hq
  refine hS.routeInto ((balancedDisjunctionDirectory hq).replicate hc) ?_
  apply selBlockRoute_directory n n
  intro shape b i hs hb hi
  exact .copy ((ho.comp hs).add ((hb.mul (hst.comp hs)).add hi))

/-- The disjunction of the bits of a fitting word is its nonzero test. -/
theorem decide_exists_word {q : ℕ} {x : ℤ} (hx : signedWordFits (2 ^ q) x) {f : Fin (2 ^ q) → Bool}
    (hf : ∀ i, f i = modularBit (x : Word q) i) :
    decide (∃ i, f i = true) = decide (x ≠ 0) := by
  simp only [hf]
  exact decide_eq_decide.mpr (exists_modularBit_intCast_iff (Nat.two_pow_pos q) hx)

/-! ## Reading a loaded pair -/

/-- The first plane stores the first polynomial's modular coefficients. -/
theorem pairBits_fst {q : ℕ} (X Y : ℤ[X]) {j b : ℕ} (hj : j < 2 ^ q) (hb : b < 2 ^ q)
    (h : j * 2 ^ q + b < 2 * (2 ^ q * 2 ^ q)) :
    remainderPairBits (q := q) X Y ⟨j * 2 ^ q + b, h⟩ = modularBit ((X.coeff j : ℤ) : Word q) ⟨b,
      hb⟩ := by
  have hlt : j * 2 ^ q + b < 2 ^ q * 2 ^ q := by
    have := block_address_lt (⟨j, hj⟩ : Fin (2 ^ q)) (⟨b, hb⟩ : Fin (2 ^ q))
    exact this
  unfold remainderPairBits carryInputs
  rw [dite_eq_left hlt]
  have e := polynomialPrefixBits_at (X.map (Int.castRingHom (Word q))) ⟨j, hj⟩ ⟨b, hb⟩
  rw [coeff_map] at e
  exact e

/-- The second plane stores the second polynomial's modular coefficients. -/
theorem pairBits_snd {q : ℕ} (X Y : ℤ[X]) {j b : ℕ} (hj : j < 2 ^ q) (hb : b < 2 ^ q)
    (h : 2 ^ q * 2 ^ q + (j * 2 ^ q + b) < 2 * (2 ^ q * 2 ^ q)) :
    remainderPairBits (q := q) X Y ⟨2 ^ q * 2 ^ q + (j * 2 ^ q + b), h⟩ =
      modularBit ((Y.coeff j : ℤ) : Word q) ⟨b, hb⟩ := by
  unfold remainderPairBits carryInputs
  rw [dite_eq_right (by intro hc; dsimp only at hc; omega)]
  have e := polynomialPrefixBits_at (Y.map (Int.castRingHom (Word q))) ⟨j, hj⟩ ⟨b, hb⟩
  rw [coeff_map] at e
  refine Eq.trans ?_ e
  congr 1
  apply Fin.ext
  simp [polynomialPrefixAddress]

end RelativizedClasses
