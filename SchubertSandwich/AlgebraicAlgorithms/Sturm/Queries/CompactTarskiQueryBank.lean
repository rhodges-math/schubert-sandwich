import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.CompactTarskiDispatch
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.QueryWordFrame

/-! # Store compact degree queries as contiguous wide signed words -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- Word boundaries in the old workspaces are independent of the output word width. -/
def compactTarskiQueryRoute (e q stride wire : ℕ) : AddressedGate :=
  .copy (wire / 2 ^ q * stride + compactTarskiBit e (wire % 2 ^ q))

/-- Gather `2^t` query words into consecutive blocks of `2^q` bits, sign-extending each compact
word. -/
def sturmCompactQueryWordBank (S : LayerSchedule) (e q t base : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) : LayerSchedule :=
  let stride := (sturmDegreeDispatch (bitSource S.width) e base (columns 0)).width
  (sturmQueryWordBank S e t base columns).routeInto (bitSource (2 ^ t * 2 ^ q))
    (compactTarskiQueryRoute e q stride)

/-- The word at `query * 2^q` represents the determinant Tarski query when the endpoint signs and
degree bounds hold. -/
theorem sturmCompactQueryWordBank_tarskiRead {R : Type*} [CommRing R] (f : R →+* ℝ) (a g
    : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hg : f g.denominator ≠ 0) (hp : a.specialize f ≠ 0)
    (S : LayerSchedule) (e q t base : ℕ) (columns : ℕ → ℕ → SturmEndpointColumns)
    (input : Fin S.literalCount → Bool) (query : Fin (2 ^ t)) (bit : Fin (2 ^ q)) :
    let p := a.specialize f
    let test := g.specialize f
    let tags := SymbolicSturmRow.tarskiTags p test
    let left := a.tarskiFirst g tags
    let right := a.tarskiSecond g tags
    let T := sturmCompactQueryWordBank S e q t base columns
    (∀ arm : Fin (2 ^ (e + e)), SturmEndpointSignReads f left right (arm.val / 2 ^ e)
      (arm.val % 2 ^ e)
      (2 ^ e) (columns query.val arm.val) (S.contents input S.depth) base) →
    (left.specialize f).natDegree < 2 ^ e → (right.specialize f).natDegree < 2 ^ e →
    T.contents input T.depth (query.val * 2 ^ q + bit.val) =
      modularBit (determinantRealQuery p test : ZMod (2 ^ (2 ^ q))) bit := by
  intro p test tags left right T h hLeft hRight
  let W := sturmQueryWordBank S e t base columns
  let stride := (sturmDegreeDispatch (bitSource S.width) e base (columns 0)).width
  let i : Fin (2 ^ t * 2 ^ q) := ⟨query.val * 2 ^ q + bit.val, block_address_lt query bit⟩
  let j : Fin (2 ^ e) := ⟨compactTarskiBit e bit.val,
    (Nat.min_le_right _ _).trans_lt (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)⟩
  have hRoute := LayerSchedule.routeInto_contents W (bitSource (2 ^ t * 2 ^ q))
    (compactTarskiQueryRoute e q stride) input
  refine (congrFun hRoute i.val).trans ((bitSource_contents _ i).trans ?_)
  have hd : i.val / 2 ^ q = query.val := block_address_div query bit
  have hm : i.val % 2 ^ q = bit.val := block_address_mod query bit
  rw [compactTarskiQueryRoute, hd, hm, AddressedGate.eval]
  have hWord := sturmQueryWordBank_tarskiRead f a g ha hg hp S e t base columns input query
    j h hLeft hRight
  have hFit := compactTarskiWord_fits f a g ha hg hp e hLeft
  exact hWord.trans (modularBit_signedExtend (Nat.two_pow_pos e) hFit bit).symm

/-- Compute query-word addresses from the separate workspace stride and signed output word
length. -/
theorem sturmCompactQueryWordBankDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {e q t base : List Bool → ℕ} (he : UnaryFn e) (hq : UnaryFn q) (ht : UnaryFn t)
    (hbase : DirectoryNat base) {columns : List Bool → ℕ → ℕ → SturmEndpointColumns}
    (hC : SturmIndexedQueryColumns columns) :
    LayerDirectory (fun x => sturmCompactQueryWordBank (S x) (e x) (q x) (t x) (base x)
      (columns x)) := by
  let W := sturmQueryWordBankDirectory hS he ht hbase hC
  let width := DirectoryNat.twoPow hq
  let sign := (DirectoryNat.twoPow he).sub (.constant 1)
  have stride : DirectoryNat (fun x => (sturmDegreeDispatch (bitSource (S x).width) (e x) (base x)
      (columns x 0)).width) :=
    (sturmDegreeDispatchDirectory (LayerDirectory.source hS.width) he hbase
      (fun hs ha => hC hs (.constant 0) ha)).width
  apply W.routeInto (LayerDirectory.source ((DirectoryNat.twoPow ht).mul width))
  intro shape layer wire hs _ hw
  let n := width.comp hs
  exact .copy (((hw.div n).mul (stride.comp hs)).add ((hw.mod n).min (sign.comp hs)))

/-- Gathering the compact signed answers adds one layer. -/
theorem sturmCompactQueryWordBank_depth (S : LayerSchedule) (e q t base : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) :
    (sturmCompactQueryWordBank S e q t base columns).depth =
      (sturmQueryWordBank S e t base columns).depth + 1 := rfl

/-- The bank fits both the degree-dispatch workspaces and the contiguous `2^t * 2^q` output bits. -/
theorem sturmCompactQueryWordBank_width (S : LayerSchedule) (e q t base : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) :
    (sturmCompactQueryWordBank S e q t base columns).width =
      max (sturmQueryWordBank S e t base columns).width (2 ^ t * 2 ^ q) := rfl

end RelativizedClasses
