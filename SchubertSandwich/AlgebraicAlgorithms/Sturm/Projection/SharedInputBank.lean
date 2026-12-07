import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Product.Arms

/-! # Replicate a register input and combine word bits with balanced disjunction -/

namespace RelativizedClasses

open Complexity

/-- The separate circuits read the same source registers with zero padding. -/
def sturmSharedInputRoute (sourceWidth workerWidth wire : ℕ) : AddressedGate :=
  let i := wire % workerWidth
  if i < sourceWidth then .copy i else .constant false

/-- Run an indexed family of circuits in parallel, all fed from the same source registers. -/
def sturmSharedInputBank (S : LayerSchedule) (count : ℕ) (worker : ℕ → LayerSchedule)
    : LayerSchedule :=
  S.routeInto (parallelScheduleFamily worker count (worker 0).width (worker 0).depth)
    (sturmSharedInputRoute S.width (worker 0).width)

private theorem sturmSharedInputBank_arguments (S : LayerSchedule) (count : ℕ) (worker : ℕ
    → LayerSchedule)
    (hLiteral : ∀ j, (worker j).literalCount = S.width) (input : Fin S.literalCount → Bool) :
    (fun i : Fin (count * (worker 0).width) =>
      (sturmSharedInputRoute S.width (worker 0).width i.val).eval (S.contents input S.depth)) =
      parallelScheduleInputs (family := worker) (fun (_ : Fin count) j => S.contents input
        S.depth j.val) := by
  let read := S.contents input S.depth
  have hWorker (j i : ℕ) :
      (worker j).contents (fun k => read k.val) 0 i = if i < S.width then read i else false := by
    rw [LayerSchedule.contents]
    by_cases hi : i < S.width
    · rw [dite_eq_left (show i < (worker j).literalCount by rwa [hLiteral]), ite_eq_left hi]
    · rw [dite_eq_right (show ¬ i < (worker j).literalCount by rwa [hLiteral]), ite_eq_right hi]
  funext i
  unfold sturmSharedInputRoute parallelScheduleInputs
  dsimp only
  rw [hWorker]
  by_cases hi : i.val % (worker 0).width < S.width
  · rw [ite_eq_left hi, ite_eq_left hi, AddressedGate.eval]
  · rw [ite_eq_right hi, ite_eq_right hi, AddressedGate.eval]

/-- With common circuit dimensions, a bank register reads the selected circuit on the original
source literals. -/
theorem sturmSharedInputBank_read (S : LayerSchedule) {count : ℕ} (worker : ℕ → LayerSchedule)
    (hLiteral : ∀ j, (worker j).literalCount = S.width)
    (hWidth : ∀ j : Fin count, (worker j.val).width = (worker 0).width)
    (hDepth : ∀ j : Fin count, (worker j.val).depth = (worker 0).depth)
    (input : Fin S.literalCount → Bool) (slot : Fin count) (bit : Fin (worker
      slot.val).resultCount) :
    let T := sturmSharedInputBank S count worker
    T.contents input T.depth (slot.val * (worker 0).width + bit.val) =
      (worker slot.val).circuit.eval (fun i => S.contents input S.depth i.val) bit := by
  intro T
  have he := LayerSchedule.routeInto_contents S
    (parallelScheduleFamily worker count (worker 0).width (worker 0).depth)
    (sturmSharedInputRoute S.width (worker 0).width) input
  change T.contents input T.depth = _ at he
  rw [sturmSharedInputBank_arguments S count worker hLiteral input] at he
  rw [he]
  let j := bit.castLE ((worker slot.val).resultCount_le.trans (hWidth slot).le)
  refine (parallelScheduleFamily_contents hWidth hDepth _ (worker 0).depth slot j).trans ?_
  rw [← hDepth slot]
  exact ((worker slot.val).eval_eq_contents _ bit).symm

/-- The shared-input schedule has a polynomial-time directory from the family of circuit
directories. -/
theorem sturmSharedInputBankDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {worker : List Bool → ℕ → LayerSchedule} {count : List Bool → ℕ} (hc : DirectoryNat count)
    (h0 : LayerDirectory (fun x => worker x 0))
    (hWorker : ∀ {shape : List Bool → List Bool} {slot : List Bool → ℕ},
      shape ∈ FP → DirectoryNat slot → LayerDirectory (fun x => worker (shape x) (slot x))) :
    LayerDirectory (fun x => sturmSharedInputBank (S x) (count x) (worker x)) := by
  have hBank : LayerDirectory
      (fun x => parallelScheduleFamily (worker x) (count x) (worker x 0).width (worker x
        0).depth) := by
    refine parallelScheduleFamilyDirectory hc h0.width h0.depth ?_
    intro shape block layer wire hs hb hl hi
    exact (hWorker hs hb).router id_mem_FP hl hi
  apply hS.routeInto hBank
  intro shape layer wire hs _ hi
  let i := hi.mod (h0.width.comp hs)
  exact .branch (i.lt (hS.width.comp hs)) (.copy i) (DirectoryGate.constant false)

private def sturmWordDisjunctionRoute (p : ℕ) (addr : ℕ → ℕ → ℕ) (wire : ℕ) : AddressedGate :=
  .copy (addr (wire / 2 ^ p) (wire % 2 ^ p))

private abbrev sturmWordDisjunctionFrame (S : LayerSchedule) (p bits : ℕ) (addr : ℕ → ℕ → ℕ)
    : LayerSchedule :=
  S.routeInto ((balancedDisjunction p).replicate bits) (sturmWordDisjunctionRoute p addr)

/-- Reduce each addressed bit plane by a padded balanced disjunction. -/
def sturmWordDisjunction (S : LayerSchedule) (p bits : ℕ) (addr : ℕ → ℕ → ℕ) : LayerSchedule :=
  (sturmWordDisjunctionFrame S p bits addr).routeInto (bitSource bits) (fun i => .copy (i * 2 ^ p))

/-- Each result bit is true exactly when one of the addressed source bits for that position is
true. -/
theorem sturmWordDisjunction_eval (S : LayerSchedule) (p bits : ℕ) (addr : ℕ → ℕ → ℕ)
    (input : Fin S.literalCount → Bool) (bit : Fin bits) :
    (sturmWordDisjunction S p bits addr).circuit.eval input bit =
      decide (∃ i : Fin (2 ^ p), S.contents input S.depth (addr bit.val i.val) = true) := by
  let V := balancedDisjunction p
  let G := sturmWordDisjunctionFrame S p bits addr
  let args := fun b : Fin bits => fun i : Fin V.literalCount => S.contents input S.depth
    (addr b.val i.val)
  have hLoad : (fun i : Fin (V.replicate bits).literalCount =>
      (sturmWordDisjunctionRoute p addr i.val).eval (S.contents input S.depth)) = V.packBlocks
        args := by
    funext i
    obtain ⟨b, j, hi⟩ := exists_block_address i
    have hDiv : i.val / 2 ^ p = b.val := by rw [hi]; exact block_address_div b j
    have hMod : i.val % 2 ^ p = j.val := by rw [hi]; exact block_address_mod b j
    rw [sturmWordDisjunctionRoute, hDiv, hMod, AddressedGate.eval]
    simp only [LayerSchedule.packBlocks, hi, block_address_div b j, block_address_mod b j,
      dite_eq_left (show j.val < V.literalCount from j.isLt), args]
  have hCore := LayerSchedule.routeInto_contents S (V.replicate bits) (sturmWordDisjunctionRoute
    p addr) input
  change G.contents input G.depth = _ at hCore
  rw [hLoad] at hCore
  refine ((sturmWordDisjunction S p bits addr).eval_eq_contents input bit).trans ?_
  have hOut := LayerSchedule.routeInto_contents G (bitSource bits) (fun i => .copy
    (i * 2 ^ p)) input
  refine (congrFun hOut bit.val).trans ?_
  rw [bitSource_contents (i := bit), AddressedGate.eval, hCore]
  let zero : Fin V.width := ⟨0, Nat.two_pow_pos _⟩
  change (V.replicate bits).contents (V.packBlocks args) V.depth (bit.val * V.width + zero.val) = _
  rw [V.replicate_contents args V.depth bit zero]
  exact (V.eval_eq_contents (args bit) (0 : Fin 1)).symm.trans (balancedDisjunction_eval (args bit))

/-- A bitwise disjunction across addressed words has a polynomial-time directory from the input
routing. -/
theorem sturmWordDisjunctionDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {p bits : List Bool → ℕ} (hp : UnaryFn p) (hb : DirectoryNat bits)
    {addr : List Bool → ℕ → ℕ → ℕ}
    (ha : ∀ {shape : List Bool → List Bool} {b i : List Bool → ℕ},
      shape ∈ FP → DirectoryNat b → DirectoryNat i → DirectoryNat (fun x => addr (shape x)
        (b x) (i x))) :
    LayerDirectory (fun x => sturmWordDisjunction (S x) (p x) (bits x) (addr x)) := by
  let n := DirectoryNat.twoPow hp
  have hFrame : LayerDirectory (fun x => sturmWordDisjunctionFrame (S x) (p x) (bits x)
    (addr x)) := by
    apply hS.routeInto ((balancedDisjunctionDirectory hp).replicate hb)
    intro shape layer wire hs _ hw
    let N := n.comp hs
    exact .copy (ha hs (hw.div N) (hw.mod N))
  exact hFrame.routeInto (LayerDirectory.source hb) (fun hs _ hw => .copy (hw.mul (n.comp hs)))

end RelativizedClasses
