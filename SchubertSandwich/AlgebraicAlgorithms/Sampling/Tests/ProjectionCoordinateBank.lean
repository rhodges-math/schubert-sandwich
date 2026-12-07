import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectionCoordinateWorker
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleFamilyInputAt

/-! # All projected chart coefficients from one determinant bank -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The parallel family of projection circuits for all coordinate slots. -/
abbrev projectionCoordinateFamily (q n count base outer inner lift direction : ℕ) : LayerSchedule :=
  let family := projectionCoordinateWorker q n count base outer inner lift direction
  parallelScheduleFamily family (n + 1) (family 0).width (family 0).depth

/-- Each block receives the same original resultant, with padding outside its literal prefix. -/
def projectionCoordinateBankRoute (q count stride width wire : ℕ) : AddressedGate :=
  let bit := wire % width
  if bit < 2 ^ q * 2 ^ q then coefficientPrefixRoute q count stride bit else .constant false

/-- Route the already computed polynomial to the independent coordinate circuits. -/
abbrev projectionCoordinateBank (S : LayerSchedule) (q n count base outer inner lift direction
    stride : ℕ) :
    LayerSchedule :=
  let W := projectionCoordinateWorker q n count base outer inner lift direction 0
  S.routeInto (projectionCoordinateFamily q n count base outer inner lift direction)
    (projectionCoordinateBankRoute q count stride W.width)

/-- The source coefficient directory induces a directory for all projected coordinate outputs. -/
theorem projectionCoordinateBank_directory {S : List Bool → LayerSchedule}
    {q n count base outer inner lift direction stride : List Bool → ℕ} (hS : LayerDirectory S)
    (hq : UnaryFn q) (hn : UnaryFn n) (hc : DirectoryNat count) (hb : DirectoryNat base)
    (ho : DirectoryNat outer) (hi : DirectoryNat inner) (hl : DirectoryNat lift)
    (ha : DirectoryNat direction) (hs : DirectoryNat stride) :
    LayerDirectory (fun x => projectionCoordinateBank (S x) (q x) (n x) (count x) (base x)
      (outer x) (inner x) (lift x) (direction x) (stride x)) := by
  let zero := projectionCoordinateWorker_directory hq hn hc hb ho hi hl ha (DirectoryNat.constant 0)
  let N := DirectoryNat.twoPow hq
  apply hS.routeInto (parallelScheduleFamilyDirectory (DirectoryNat.ofUnary (hn.add (.const 1)))
    zero.width zero.depth ?_)
  · intro shape layer wire hshape _ hwire
    let i := hwire.mod (zero.width.comp hshape)
    exact .branch (i.lt ((N.mul N).comp hshape))
      (coefficientPrefixRoute_directory (hq.comp hshape) (hc.comp hshape) (hs.comp hshape) i)
      (.constant false)
  · intro shape block layer wire ht hblock hLayer hwire
    exact (projectionCoordinateWorker_directory (hq.comp ht) (hn.comp ht) (hc.comp ht) (hb.comp ht)
      (ho.comp ht) (hi.comp ht) (hl.comp ht) (ha.comp ht) hblock).router id_mem_FP hLayer hwire

/-- The coordinate block returns the flattened coefficient bits of the selected coordinate
projection. -/
theorem projectionCoordinateBank_read {q n vars base : ℕ} (hb : 1 < base)
    (p : MvPolynomial (Fin vars) ℤ) (hp : p.totalDegree < base)
    (outer inner lift direction stride : ℕ) (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hRead : ∀ (e : Fin vars →₀ ℕ), (∀ i, e i < base) → ∀ bit : Fin (2 ^ q),
      S.contents input S.depth (radixExponent base e * stride + bit.val) = modularBit (p.coeff
        e : Word q) bit)
    (slot : Fin (n + 1)) :
    let family := projectionCoordinateWorker q n (base ^ vars) base outer inner lift direction
    let C := projectionCoordinateBank S q n (base ^ vars) base outer inner lift direction stride
    ∀ i : Fin (family 0).width,
      C.contents input C.depth (slot.val * (family 0).width + i.val) =
        (family slot.val).contents (polynomialPrefixBits (radixWordPolynomial base p))
          (family slot.val).depth i.val := by
  intro family C i
  let F := projectionCoordinateFamily q n (base ^ vars) base outer inner lift direction
  let instr := projectionCoordinateBankRoute q (base ^ vars) stride (family 0).width
  let args (j : Fin (n + 1)) : Fin (family j.val).literalCount → Bool :=
    polynomialPrefixBits (radixWordPolynomial base p)
  have hw (j : Fin (n + 1)) : (family j.val).width = (family 0).width :=
    projectionCoordinateWorker_width q n (base ^ vars) base outer inner lift direction j.val
  have hd (j : Fin (n + 1)) : (family j.val).depth = (family 0).depth :=
    projectionCoordinateWorker_depth q n (base ^ vars) base outer inner lift direction j.val
  have hl (j : Fin (n + 1)) : (family j.val).literalCount = 2 ^ q * 2 ^ q := rfl
  have hInput : (fun bit : Fin F.literalCount => (instr bit.val).eval (S.contents input S.depth)) =
      parallelScheduleInputs (width := (family 0).width) args := by
    funext bit
    obtain ⟨j, k, hbit⟩ := exists_block_address (show Fin ((n + 1) * (family 0).width) from bit)
    have he : bit = ⟨j.val * (family 0).width + k.val, block_address_lt j k⟩ := Fin.ext hbit
    rw [he, parallelScheduleInputs_at hw hd]
    simp only [instr, projectionCoordinateBankRoute, block_address_mod]
    by_cases hk : k.val < 2 ^ q * 2 ^ q
    · have hk' : k.val < (family j.val).literalCount := (hl j).symm ▸ hk
      rw [ite_eq_left hk, LayerSchedule.contents, dite_eq_left hk']
      exact coefficientPrefixRoute_eval hb p hp stride (S.contents input S.depth) hRead ⟨k.val, hk⟩
    · have hk' : ¬ k.val < (family j.val).literalCount := fun h => hk (hl j ▸ h)
      rw [ite_eq_right hk, AddressedGate.eval, LayerSchedule.contents, dite_eq_right hk']
  change (S.routeInto F instr).contents input (S.routeInto F instr).depth _ = _
  rw [LayerSchedule.routeInto_contents, hInput]
  exact parallelScheduleFamily_contents hw hd args (family 0).depth slot i

end RelativizedClasses
