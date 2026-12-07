import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.ComposedDepth
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.Depth
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.FirstPassingSchedule

/-! # Tests layer: small generic stage combinators for the Sturm core

* `extendWith s t route`: run `t` on routed outputs of `s`, keeping all of `s`'s wires beside it.
* `blockRoute s g`: feed the packed inputs of `s.replicate blocks` from per-block gates `g block
bit`.
* `wordSumRoute q g`: feed `wordSumSchedule q` from gates `g summand bit`.
* parity of a natural number read from bit `0` of its word.
-/

namespace RelativizedClasses

open Complexity

/-! ## Extending a schedule by a computed block -/

/-- Compute `t` from the routed outputs of `s` and keep all wires of `s` at offset `t.width`. -/
abbrev LayerSchedule.extendWith (s t : LayerSchedule) (route : ℕ → AddressedGate) : LayerSchedule :=
  s.routeInto (t.carryAlong s.width) (t.carryRoute route AddressedGate.copy)

/-- The first region of an extension computes the routed second schedule. -/
theorem LayerSchedule.extendWith_core (s t : LayerSchedule) (route : ℕ → AddressedGate)
    (input : Fin s.literalCount → Bool) {k : ℕ} (hk : k < t.width) :
    (s.extendWith t route).contents input (s.extendWith t route).depth k =
      t.contents (fun i => (route i.val).eval (s.contents input s.depth)) t.depth k := by
  rw [LayerSchedule.routeCarryAlong_contents, LayerSchedule.carryAlong_core _ _ _ hk]

/-- The retained region contains the source schedule's terminal registers in order. -/
theorem LayerSchedule.extendWith_kept (s t : LayerSchedule) (route : ℕ → AddressedGate)
    (input : Fin s.literalCount → Bool) {k : ℕ} (hk : k < s.width) :
    (s.extendWith t route).contents input (s.extendWith t route).depth (t.width + k) =
      s.contents input s.depth k := by
  rw [LayerSchedule.routeCarryAlong_contents,
    LayerSchedule.carryAlong_retained _ _ _ le_rfl ⟨k, hk⟩]
  rfl

/-- The extension has room for the new stage and all retained source registers. -/
theorem LayerSchedule.extendWith_width (s t : LayerSchedule) (route : ℕ → AddressedGate) :
    (s.extendWith t route).width = max s.width (t.width + s.width) := rfl

/-- Uniform component stages and routing give a uniform directory for the extension. -/
theorem LayerDirectory.extendWith {s t : List Bool → LayerSchedule} (hs : LayerDirectory s)
    (ht : LayerDirectory t) {route : List Bool → ℕ → AddressedGate}
    (hroute : DirectoryRouter (fun shape _ wire => route shape wire)) :
    LayerDirectory (fun x => (s x).extendWith (t x) (route x)) :=
  hs.routeCarryAlong ht hs.width hroute (fun _ _ hw => .copy hw)

/-- Extending compatible unary-depth stages gives unary-computable depth. -/
theorem extendWithDepth_unary {s t : List Bool → LayerSchedule}
    (hs : UnaryFn (fun x => (s x).depth)) (ht : UnaryFn (fun x => (t x).depth))
    (route : List Bool → ℕ → AddressedGate) :
    UnaryFn (fun x => ((s x).extendWith (t x) (route x)).depth) :=
  routeIntoDepth_unary (B := fun x => (t x).carryAlong (s x).width) hs ht
    (fun x => (t x).carryRoute (route x) AddressedGate.copy)

/-! ## Feeding replicated blocks -/

/-- Packed input wire of a replicated schedule, from a gate per `(block, literal)`. -/
def blockRoute (width literals : ℕ) (g : ℕ → ℕ → AddressedGate) (wire : ℕ) : AddressedGate :=
  if wire % width < literals then g (wire / width) (wire % width) else .constant false

/-- Reading each routed block gives the packed inputs of the corresponding schedule. -/
theorem blockRoute_pack (s : LayerSchedule) {blocks : ℕ} (g : ℕ → ℕ → AddressedGate)
    (read : ℕ → Bool) :
    (fun w : Fin (blocks * s.width) => (blockRoute s.width s.literalCount g w.val).eval read) =
      s.packBlocks (fun b i => (g b.val i.val).eval read) := by
  funext w
  unfold blockRoute LayerSchedule.packBlocks
  by_cases h : w.val % s.width < s.literalCount
  · simp only [h, ↓reduceIte, ↓reduceDIte]
  · simp only [h, ↓reduceIte, ↓reduceDIte, AddressedGate.eval]

/-- Reading a replicated schedule fed by `blockRoute`. -/
theorem replicate_blockRoute (s : LayerSchedule) {blocks : ℕ} (g : ℕ → ℕ → AddressedGate)
    (read : ℕ → Bool) (b : Fin blocks) (j : Fin s.width) :
    (s.replicate blocks).contents
        (fun w => (blockRoute s.width s.literalCount g w.val).eval read)
        (s.replicate blocks).depth (b.val * s.width + j.val) =
      s.contents (fun i => (g b.val i.val).eval read) s.depth j.val := by
  rw [blockRoute_pack s g read]
  exact s.replicate_contents _ _ b j

/-- A uniform directory for each block determines the full packed router. -/
theorem blockRoute_directory {width literals : List Bool → ℕ} (hw : DirectoryNat width)
    (hl : DirectoryNat literals) {g : List Bool → ℕ → ℕ → AddressedGate}
    (hg : ∀ {shape : List Bool → List Bool} {b i : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat b → DirectoryNat i → DirectoryGate (fun x => g (shape x) (b x) (i x))) :
    DirectoryRouter (fun shape _ wire => blockRoute (width shape) (literals shape)
      (g shape) wire) := by
  intro shape layer wire hs _ hwire
  let W := hw.comp hs
  exact .branch ((hwire.mod W).lt (hl.comp hs)) (hg hs (hwire.div W) (hwire.mod W))
    (DirectoryGate.constant false)

/-! ## Feeding a word sum -/

/-- Input wire of `wordSumSchedule q` from a gate per `(summand, bit)`. -/
def wordSumRoute (q : ℕ) (g : ℕ → ℕ → AddressedGate) : ℕ → AddressedGate :=
  blockRoute (carryAdderSchedule q).width (carryAdderSchedule q).literalCount
    (fun b i => if i < 2 ^ q then g b i else .constant false)

/-- Routing a modular operand word per block gives the word-sum input vector. -/
theorem wordSumRoute_inputs {q : ℕ} (g : ℕ → ℕ → AddressedGate) (read : ℕ → Bool)
    (values : ℕ → ZMod (2 ^ (2 ^ q)))
    (hg : ∀ b : Fin (2 ^ q), ∀ i : Fin (2 ^ q), (g b.val i.val).eval read = modularBit
      (values b.val) i) :
    (fun w : Fin (wordSumSchedule q).literalCount => (wordSumRoute q g w.val).eval read) =
      wordSumInputs values := by
  have h := blockRoute_pack (blocks := 2 ^ q) (carryAdderSchedule q)
    (fun b i => if i < 2 ^ q then g b i else .constant false) read
  unfold wordSumRoute
  refine h.trans ?_
  unfold wordSumInputs
  congr 1
  funext b i
  unfold carryInputs
  by_cases hi : i.val < 2 ^ q
  · simp only [hi, ↓reduceIte, ↓reduceDIte]
    exact hg b ⟨i.val, hi⟩
  · simp only [hi, ↓reduceIte, ↓reduceDIte, AddressedGate.eval]

/-- The word sum fed by `wordSumRoute`. -/
theorem wordSum_routed {q : ℕ} (g : ℕ → ℕ → AddressedGate) (read : ℕ → Bool)
    (values : ℕ → ZMod (2 ^ (2 ^ q)))
    (hg : ∀ b : Fin (2 ^ q), ∀ i : Fin (2 ^ q), (g b.val i.val).eval read = modularBit
      (values b.val) i)
    (i : Fin (2 ^ q)) :
    (wordSumSchedule q).contents (fun w => (wordSumRoute q g w.val).eval read)
      (wordSumSchedule q).depth i.val = modularBit (∑ j ∈ Finset.range (2 ^ q), values j) i := by
  rw [wordSumRoute_inputs g read values hg]
  have hr : (2 ^ q : ℕ) ≤ (wordSumSchedule q).resultCount := by
    change 2 ^ q ≤ (carryAdderSchedule q).resultCount
    rfl
  rw [← wordSumSchedule_eval values i]
  exact ((wordSumSchedule q).eval_eq_contents _ (i.castLE hr)).symm

/-! ## Parity from bit zero -/

/-- The least significant bit of a modular natural word records its parity. -/
theorem modularBit_natCast_zero {W : ℕ} (hW : 0 < W) (N : ℕ) :
    modularBit ((N : ℕ) : ZMod (2 ^ W)) ⟨0, hW⟩ = decide (N % 2 = 1) := by
  unfold modularBit
  rw [ZMod.val_natCast, Nat.testBit_zero]
  have h2 : 2 ∣ 2 ^ W := dvd_pow_self 2 hW.ne'
  rw [Nat.mod_mod_of_dvd _ h2]

/-- A one-bit word. -/
theorem modularBit_boolWord {q : ℕ} (c : Bool) (i : Fin (2 ^ q)) :
    modularBit ((if c then 1 else 0 : ℕ) : ZMod (2 ^ (2 ^ q))) i = (c && decide (i.val = 0)) := by
  cases c
  · simp [modularBit]
  · simp only [ite_true, Nat.cast_one, Bool.true_and]
    exact modularBit_one i

end RelativizedClasses
