import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Arms

/-! # Parallel selection by three one-hot address fields -/

namespace RelativizedClasses

open Complexity

/-- An operand address is computed from the compact shape and local request. -/
def SturmBitAddress (addr : List Bool → ℕ → ℕ) : Prop :=
  ∀ {shape : List Bool → List Bool} {wire : List Bool → ℕ},
    shape ∈ FP → DirectoryNat wire → DirectoryNat (fun x => addr (shape x) (wire x))

private def sturmTermPairs (size : ℕ) (left middle right value : ℕ → ℕ) (i : ℕ) : AddressedGate :=
  if i < size then .conj (left i) (middle i)
  else .conj (right (i - size)) (value (i - size))

private abbrev sturmSelectionFrame (S : LayerSchedule) (p bits : ℕ)
    (left middle right value : ℕ → ℕ) : LayerSchedule :=
  let size := bits * 2 ^ p
  S.routeInto (bitSource (2 * size)) (sturmTermPairs size left middle right value)

private abbrev sturmSelectionReduction (S : LayerSchedule) (p bits : ℕ)
    (left middle right value : ℕ → ℕ) : LayerSchedule :=
  (sturmSelectionFrame S p bits left middle right value).routeInto
    ((balancedDisjunction p).replicate bits) (fun i => .conj i (bits * 2 ^ p + i))

/-- Each output bit is a balanced disjunction of conjunctions addressed in the source. -/
def sturmSelectionSchedule (S : LayerSchedule) (p bits : ℕ)
    (left middle right value : ℕ → ℕ) : LayerSchedule :=
  (sturmSelectionReduction S p bits left middle right value).routeInto
    (bitSource bits) (fun i => .copy (i * 2 ^ p))

private def sturmSelectionData {S : LayerSchedule} {p bits : ℕ}
    (left middle right value : ℕ → ℕ) (input : Fin S.literalCount → Bool)
    (out : Fin bits) (term : Fin (2 ^ p)) : Bool :=
  let read := S.contents input S.depth
  let k := out.val * 2 ^ p + term.val
  (read (left k) && read (middle k)) && (read (right k) && read (value k))

private theorem sturmSelectionReduction_inputs {S : LayerSchedule} {p bits : ℕ}
    (left middle right value : ℕ → ℕ) (input : Fin S.literalCount → Bool) :
    let size := bits * 2 ^ p
    let F := sturmSelectionFrame S p bits left middle right value
    (fun i : Fin size => (AddressedGate.conj i.val (size + i.val)).eval (F.contents input
      F.depth)) =
      (balancedDisjunction p).packBlocks (sturmSelectionData left middle right value input) := by
  intro size F
  funext i
  obtain ⟨out, term, hi⟩ := exists_block_address i
  let a : Fin (2 * size) := ⟨i.val, by have := i.isLt; omega⟩
  let b : Fin (2 * size) := ⟨size + i.val, by have := i.isLt; omega⟩
  change (F.contents input F.depth a.val && F.contents input F.depth b.val) = _
  change ((S.routeInto (bitSource (2 * size)) (sturmTermPairs size left middle right
    value)).contents
      input _ a.val && (S.routeInto (bitSource (2 * size))
        (sturmTermPairs size left middle right value)).contents input _ b.val) = _
  rw [LayerSchedule.routeInto_contents, bitSource_contents (i := a), bitSource_contents (i := b)]
  have ha : i.val < size := i.isLt
  have hb : ¬ size + i.val < size := by omega
  dsimp only [a, b]
  simp only [sturmTermPairs, ite_eq_left ha, ite_eq_right hb, AddressedGate.eval,
    Nat.add_sub_cancel_left]
  simp only [LayerSchedule.packBlocks, hi, block_address_div out term, block_address_mod out term,
    dite_eq_left term.isLt, sturmSelectionData]

/-- A selected term contributes exactly the bit at its source address. -/
theorem sturmSelectionSchedule_eval {S : LayerSchedule} {p bits : ℕ}
    (left middle right value : ℕ → ℕ) (input : Fin S.literalCount → Bool) (out : Fin bits) :
    let read := S.contents input S.depth
    (sturmSelectionSchedule S p bits left middle right value).circuit.eval input out =
      decide (∃ term : Fin (2 ^ p), let k := out.val * 2 ^ p + term.val
        read (left k) = true ∧ read (middle k) = true ∧ read (right k) = true ∧ read (value k)
          = true) := by
  intro read
  unfold sturmSelectionSchedule
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents,
    bitSource_contents (i := out), AddressedGate.eval]
  change (sturmSelectionReduction S p bits left middle right value).contents input _
    (out.val * 2 ^ p + (⟨0, Nat.two_pow_pos p⟩ : Fin (2 ^ p)).val) = _
  unfold sturmSelectionReduction
  rw [LayerSchedule.routeInto_contents, sturmSelectionReduction_inputs,
    (balancedDisjunction p).replicate_contents _ _ out ⟨0, Nat.two_pow_pos _⟩]
  change (balancedDisjunction p).contents _ _ ((0 : Fin 1).val) = _
  rw [← (balancedDisjunction p).eval_eq_contents _ (0 : Fin 1), balancedDisjunction_eval]
  simp only [sturmSelectionData, Bool.and_eq_true, and_assoc]
  rfl

/-- The schedule selecting a value by the three degree tests has a polynomial-time directory. -/
theorem sturmSelectionScheduleDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {p bits : List Bool → ℕ} (hp : UnaryFn p) (hb : DirectoryNat bits)
    {left middle right value : List Bool → ℕ → ℕ}
    (hl : SturmBitAddress left) (hm : SturmBitAddress middle)
    (hr : SturmBitAddress right) (hv : SturmBitAddress value) :
    LayerDirectory (fun x => sturmSelectionSchedule (S x) (p x) (bits x)
      (left x) (middle x) (right x) (value x)) := by
  let n := DirectoryNat.twoPow hp
  let size := hb.mul n
  have hFirst : LayerDirectory (fun x => sturmSelectionFrame (S x) (p x) (bits x)
      (left x) (middle x) (right x) (value x)) := by
    apply hS.routeInto (LayerDirectory.source ((DirectoryNat.constant 2).mul size))
    intro shape layer wire hShape _ hWire
    let total := size.comp hShape
    let i := hWire.sub total
    exact .branch (hWire.lt total) (.conj (hl hShape hWire) (hm hShape hWire))
      (.conj (hr hShape i) (hv hShape i))
  have hSecond : LayerDirectory (fun x => sturmSelectionReduction (S x) (p x) (bits x)
      (left x) (middle x) (right x) (value x)) :=
    hFirst.routeInto ((balancedDisjunctionDirectory hp).replicate hb)
      (fun hs _ hi => .conj hi ((size.comp hs).add hi))
  exact hSecond.routeInto (LayerDirectory.source hb) (fun hs _ hi => .copy (hi.mul (n.comp hs)))

end RelativizedClasses
