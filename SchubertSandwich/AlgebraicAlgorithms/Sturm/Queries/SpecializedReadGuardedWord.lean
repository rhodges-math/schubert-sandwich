import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadProductDifference
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadEndpointWord

/-! # The two degree guards enable the specialized query word -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev sturmGuardedEndpointFrame (S : LayerSchedule) (q : ℕ) (E : SturmEndpointRegisters)
    (leftGuard rightGuard : ℕ) : LayerSchedule :=
  let T := sturmProductDifference (bitSource S.width) q E
  S.routeInto (T.carryAlong 1)
    (T.carryRoute AddressedGate.copy (fun _ => .conj leftGuard rightGuard))

/-- Return zero when either polynomial degree differs from this branch tag. -/
def sturmGuardedEndpointWord (S : LayerSchedule) (q : ℕ) (E : SturmEndpointRegisters)
    (leftGuard rightGuard : ℕ) : LayerSchedule :=
  let T := sturmProductDifference (bitSource S.width) q E
  (sturmGuardedEndpointFrame S q E leftGuard rightGuard).routeInto (bitSource (2 ^ q))
    (fun i => .conj i T.width)

/-- Invalid branches contribute zero; a valid branch returns the signed variation word. -/
theorem sturmGuardedEndpointWord_eval {S : LayerSchedule} {q : ℕ} (E : SturmEndpointRegisters)
    (leftGuard rightGuard : ℕ) (input : Fin S.literalCount → Bool)
    (degrees : List ℕ) (left right : SignType) (factor : ℕ → SignType)
    (h : let read := S.contents input S.depth
      (read leftGuard && read rightGuard) = true →
        SturmEndpointRegisterReads (q := q) E read degrees left right factor)
    (i : Fin (2 ^ q)) :
    let read := S.contents input S.depth
    (sturmGuardedEndpointWord S q E leftGuard rightGuard).circuit.eval input i =
      if read leftGuard && read rightGuard then modularBit
        ((↑(signVariation (List.ofFn (sturmEndpointFeed (N := 2 ^ q) degrees left right
          factor true))) -
          ↑(signVariation (List.ofFn (sturmEndpointFeed (N := 2 ^ q) degrees left right factor
            false))) : ℤ) :
            ZMod (2 ^ (2 ^ q))) i
      else false := by
  intro read
  let T := sturmProductDifference (bitSource S.width) q E
  let core : Fin T.literalCount → Bool := fun w => read w.val
  let guard := read leftGuard && read rightGuard
  let held : Fin 1 → Bool := fun _ => guard
  have hc : (bitSource S.width).contents core 0 = read := by
    funext j
    by_cases hj : j < S.width
    · exact bitSource_contents core ⟨j, hj⟩
    · exact (contents_zero_outside (bitSource S.width) core 0 j hj).trans
        (contents_zero_outside S input S.depth j hj).symm
  refine ((sturmGuardedEndpointWord S q E leftGuard rightGuard).eval_eq_contents input i).trans ?_
  let F := sturmGuardedEndpointFrame S q E leftGuard rightGuard
  have hOuter := LayerSchedule.routeInto_contents F (bitSource (2 ^ q))
    (fun j => .conj j T.width) input
  refine (congrFun hOuter i.val).trans ?_
  rw [bitSource_contents (i := i), AddressedGate.eval]
  have hFrame : F.contents input F.depth =
      (T.carryAlong 1).contents (T.carryInputs core held) T.depth :=
    LayerSchedule.routeCarryAlong_contents S T 1 AddressedGate.copy (fun _ => .conj leftGuard
      rightGuard) input
  rw [hFrame]
  change ((T.carryAlong 1).contents (T.carryInputs core held) T.depth i.val &&
    (T.carryAlong 1).contents (T.carryInputs core held) T.depth (T.width + (0 : Fin 1).val)) = _
  rw [T.carryAlong_retained _ _ le_rfl (0 : Fin 1)]
  change (_ && guard) = (if guard then _ else false)
  cases hg : guard
  · simp only [Bool.and_false, Bool.false_eq_true, ite_false]
  · have ht : SturmEndpointRegisterReads (q := q) E ((bitSource S.width).contents core 0) degrees
      left right factor :=
      hc ▸ h hg
    rw [Bool.and_true, ite_eq_left (show true = true from rfl),
      T.carryAlong_core _ _ (i.isLt.trans_le T.resultCount_le)]
    exact (T.eval_eq_contents core i).symm.trans
      (sturmProductDifference_eval (S := bitSource S.width) E core degrees left right factor ht i)

/-- The endpoint variation word with its degree guards has a polynomial-time directory. -/
theorem sturmGuardedEndpointWordDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q : List Bool → ℕ} (hq : UnaryFn q) {E : List Bool → SturmEndpointRegisters}
    (hi : SturmBitAddress (fun x => (E x).initial)) (hp : SturmBitAddress (fun x => (E x).parity))
    (hf : SturmBitAddress (fun x => (E x).factors)) (ha : SturmBitAddress (fun x => (E x).active))
    {left right : List Bool → ℕ} (hl : DirectoryNat left) (hr : DirectoryNat right) :
    LayerDirectory (fun x => sturmGuardedEndpointWord (S x) (q x) (E x) (left x) (right x)) := by
  let T := sturmProductDifferenceDirectory (LayerDirectory.source hS.width) hq hi hp hf ha
  have H : LayerDirectory (fun x => sturmGuardedEndpointFrame (S x) (q x) (E x) (left x)
    (right x)) :=
    hS.routeCarryAlong T (DirectoryNat.constant 1) (fun _ _ hw => .copy hw)
      (fun hs _ _ => .conj (hl.comp hs) (hr.comp hs))
  exact H.routeInto (LayerDirectory.source (DirectoryNat.twoPow hq))
    (fun hs _ hw => .conj hw (T.width.comp hs))

end RelativizedClasses
