import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.OriginalGramEntries

/-! # Packed transpose and Sylvester operands for the Gram characteristic pencil -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev W (q : ℕ) := 2 ^ q * 2 ^ q

/-- A padded square carries one prefix per matrix entry. -/
def originalGramSquareGate (q m n : ℕ) (a b : SturmRowPrefixLayout) (transpose : Bool)
    (wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let entry := wire / W q
  let row := entry / N
  let col := entry % N
  if row < m + n ∧ col < m + n then
    if transpose then originalGramEntryGate m n a b col row (wire % W q)
    else originalGramEntryGate m n a b row col (wire % W q)
  else .constant false

/-- The gate loading the square-padded Sylvester matrix or its transpose is polynomial-time
addressable. -/
theorem originalGramSquareGate_directory {q m n wire : List Bool → ℕ}
    {a b : List Bool → SturmRowPrefixLayout} (hq : UnaryFn q)
    (hm : DirectoryNat m) (hn : DirectoryNat n)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b)
    (transpose : Bool) (hi : DirectoryNat wire) :
    DirectoryGate (fun x => originalGramSquareGate (q x) (m x) (n x) (a x) (b x) transpose
      (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let entry := hi.div W
  let r := entry.div N
  let c := entry.mod N
  let size := hm.add hn
  let bit := hi.mod W
  cases transpose
  · exact .branch ((r.lt size).and (c.lt size))
      (originalGramEntryGate_directory hm hn ha hb r c bit) (.constant false)
  · exact .branch ((r.lt size).and (c.lt size))
      (originalGramEntryGate_directory hm hn ha hb c r bit) (.constant false)

/-- The Gram product reads the transpose followed by the original square. -/
def originalGramInputGate (q m n : ℕ) (a b : SturmRowPrefixLayout) (wire : ℕ) : AddressedGate :=
  let size := W q * W q
  if wire < size then originalGramSquareGate q m n a b true wire
  else originalGramSquareGate q m n a b false (wire - size)

/-- Load the original Sylvester coefficient rows and compute the characteristic pencil of their Gram
matrix. -/
def originalGramSchedule (S : LayerSchedule) (q m n base count width : ℕ)
    (a b : SturmRowPrefixLayout) : LayerSchedule :=
  S.routeInto (sylvesterGramPencilSchedule q (m + n) base count width)
    (originalGramInputGate q m n a b)

/-- The original Gram pencil schedule has a polynomial-time directory given its two row layouts. -/
theorem originalGramSchedule_directory {S : List Bool → LayerSchedule}
    {q m n base count width : List Bool → ℕ} {a b : List Bool → SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q)
    (hm : DirectoryNat m) (hn : DirectoryNat n) (hBase : DirectoryNat base)
    (hc : DirectoryNat count) (hw : DirectoryNat width)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => originalGramSchedule (S x) (q x) (m x) (n x) (base x)
      (count x) (width x) (a x) (b x)) := by
  apply hS.routeInto (sylvesterGramPencilDirectory hq (hm.add hn) hBase hc hw)
  intro shape layer wire hs _ hi
  let N := DirectoryNat.twoPow (hq.comp hs)
  let W := N.mul N
  let size := W.mul W
  exact .branch (hi.lt size)
    (originalGramSquareGate_directory (hq.comp hs) (hm.comp hs) (hn.comp hs) (ha.comp hs)
      (hb.comp hs) true hi)
    (originalGramSquareGate_directory (hq.comp hs) (hm.comp hs) (hn.comp hs) (ha.comp hs)
      (hb.comp hs)
      false (hi.sub size))

end RelativizedClasses
