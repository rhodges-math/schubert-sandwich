import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.HasseDerivativeFactorial
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DivisionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionSeparated

/-! # Divide dense signed coefficient words by the shared factorial -/

namespace RelativizedClasses

open Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Keep the ordinary derivative coefficients while computing the common divisor. -/
abbrev hasseFactorialFrame (source : LayerSchedule) (q order : ℕ)
    (numerator : ℕ → AddressedGate) : LayerSchedule :=
  let F := factorialWordSchedule q order
  source.routeInto (F.carryAlong (2 ^ q * 2 ^ q))
    (F.carryRoute (fun _ => .constant false) numerator)

/-- Send each divider its own numerator and the single shared factorial. -/
def hasseDivisionRoute (q order width wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let W := (parallelDivisionSchedule q width).width
  let degree := wire / W
  let bit := wire % W
  if bit < n then .copy ((factorialWordSchedule q order).width + (degree * n + bit))
  else if bit < 2 * n then .copy (bit - n)
  else .constant false

/-- Normalize all numerator words in parallel. -/
abbrev hasseDivisionBank (source : LayerSchedule) (q order width : ℕ)
    (numerator : ℕ → AddressedGate) : LayerSchedule :=
  (hasseFactorialFrame source q order numerator).routeInto
    ((parallelDivisionSchedule q width).replicate (2 ^ q)) (hasseDivisionRoute q order width)

/-- Pack the quotients into the standard dense coefficient row. -/
def hasseQuotientGather (q width wire : ℕ) : AddressedGate :=
  .copy (wire / 2 ^ q * (parallelDivisionSchedule q width).width + wire % 2 ^ q)

/-- Produce the dense words for the coefficientwise exact signed quotients. -/
abbrev hasseNormalizationSchedule (source : LayerSchedule) (q order width : ℕ)
    (numerator : ℕ → AddressedGate) : LayerSchedule :=
  (hasseDivisionBank source q order width numerator).routeInto
    (bitSource (2 ^ q * 2 ^ q)) (hasseQuotientGather q width)

/-- Replication changes the width, while each degree uses the same divider depth. -/
theorem hasseNormalizationSchedule_size (source : LayerSchedule) (q order width : ℕ)
    (numerator : ℕ → AddressedGate) :
    let F := factorialWordSchedule q order
    let D := parallelDivisionSchedule q width
    let H := hasseNormalizationSchedule source q order width numerator
    H.literalCount = source.literalCount ∧ H.resultCount = 2 ^ q * 2 ^ q ∧
    H.depth = ((source.depth + (1 + F.depth)) + (1 + D.depth)) + 1 ∧
    H.width = max (max (max source.width (F.width + 2 ^ q * 2 ^ q)) (2 ^ q * D.width))
      (2 ^ q * 2 ^ q) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem hasseFactorialFrame_contents {source : LayerSchedule} {q order : ℕ}
    {numerator : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (a : Fin (2 ^ q) → ℤ) (hOrder : order ≤ 2 ^ q)
    (hNum : ∀ d b : Fin (2 ^ q),
      (numerator (polynomialPrefixAddress d b).val).eval (source.contents input source.depth) =
        modularBit (a d : Word q) b) :
    let F := factorialWordSchedule q order
    let S := hasseFactorialFrame source q order numerator
    let read := S.contents input S.depth
    (∀ b : Fin (2 ^ q), read b.val = modularBit (order.factorial : Word q) b) ∧
    ∀ d b : Fin (2 ^ q), read (F.width + (polynomialPrefixAddress d b).val) =
      modularBit (a d : Word q) b := by
  let F := factorialWordSchedule q order
  let sourceRead := source.contents input source.depth
  let side := fun j : Fin (2 ^ q * 2 ^ q) => (numerator j.val).eval sourceRead
  let zero := fun _ : Fin F.literalCount => false
  change (∀ b : Fin (2 ^ q), (hasseFactorialFrame source q order numerator).contents input
    (hasseFactorialFrame source q order numerator).depth b.val = _) ∧ _
  rw [LayerSchedule.routeCarryAlong_contents]
  constructor
  · intro b
    refine (F.carryAlong_core zero side (b.isLt.trans_le F.resultCount_le)).trans ?_
    exact (F.eval_eq_contents zero b).symm.trans (factorialWordSchedule_eval hOrder zero b)
  · intro d b
    exact (F.carryAlong_retained zero side le_rfl (polynomialPrefixAddress d b)).trans (hNum d b)

private theorem hasseDivisionRoute_pack {source : LayerSchedule} {q order width : ℕ}
    {numerator : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (a : Fin (2 ^ q) → ℤ) (hOrder : order ≤ 2 ^ q)
    (hNum : ∀ d b : Fin (2 ^ q),
      (numerator (polynomialPrefixAddress d b).val).eval (source.contents input source.depth) =
        modularBit (a d : Word q) b) :
    let P := parallelDivisionSchedule q width
    let F := hasseFactorialFrame source q order numerator
    (fun i : Fin (P.replicate (2 ^ q)).literalCount =>
      (hasseDivisionRoute q order width i.val).eval (F.contents input F.depth)) =
      P.packBlocks (fun d => carryInputs (modularBit (a d : Word q))
        (modularBit (order.factorial : Word q))) := by
  intro P F
  obtain ⟨hDen, hNumerator⟩ := hasseFactorialFrame_contents input a hOrder hNum
  funext i
  obtain ⟨d, b, hi⟩ := exists_block_address i
  have hDiv : i.val / P.width = d.val := by rw [hi]; exact block_address_div d b
  have hMod : i.val % P.width = b.val := by rw [hi]; exact block_address_mod d b
  have hRoute : hasseDivisionRoute q order width i.val =
      if b.val < 2 ^ q then .copy ((factorialWordSchedule q order).width + (d.val * 2 ^ q + b.val))
      else if b.val < 2 * 2 ^ q then .copy (b.val - 2 ^ q) else .constant false := by
    change (if i.val % P.width < 2 ^ q then AddressedGate.copy
      ((factorialWordSchedule q order).width + (i.val / P.width * 2 ^ q + i.val % P.width))
      else if i.val % P.width < 2 * 2 ^ q then .copy (i.val % P.width - 2 ^ q)
      else .constant false) = _
    rw [hDiv, hMod]
  rw [hRoute]
  simp only [LayerSchedule.packBlocks, hDiv, hMod]
  change _ = if h : b.val < 2 * 2 ^ q then
    carryInputs (modularBit (a d : Word q)) (modularBit (order.factorial : Word q)) ⟨b.val, h⟩
    else false
  by_cases hb : b.val < 2 ^ q
  · have hTwo : b.val < 2 * 2 ^ q := by omega
    rw [ite_eq_left hb, AddressedGate.eval, dite_eq_left hTwo, carryInputs, dite_eq_left hb]
    exact hNumerator d ⟨b.val, hb⟩
  · rw [ite_eq_right hb]
    by_cases hTwo : b.val < 2 * 2 ^ q
    · rw [ite_eq_left hTwo, AddressedGate.eval, dite_eq_left hTwo, carryInputs, dite_eq_right hb]
      exact hDen ⟨b.val - 2 ^ q, by omega⟩
    · rw [ite_eq_right hTwo, AddressedGate.eval, dite_eq_right hTwo]

/-- The normalized word agrees with Euclidean signed division by the exact factorial. -/
theorem hasseNormalizationSchedule_eval {source : LayerSchedule} {q order width : ℕ}
    {numerator : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (a : Fin (2 ^ q) → ℤ) (hOrder : order ≤ 2 ^ q)
    (hNum : ∀ d b : Fin (2 ^ q),
      (numerator (polynomialPrefixAddress d b).val).eval (source.contents input source.depth) =
        modularBit (a d : Word q) b)
    (hCapacity : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (hFactorial : order.factorial ≤ 2 ^ width) (hMagnitude : ∀ d, |(a d : ℝ)| ≤ 2 ^ width)
    (d b : Fin (2 ^ q)) :
    (hasseNormalizationSchedule source q order width numerator).circuit.eval input
      (polynomialPrefixAddress d b) =
      modularBit ((a d / (order.factorial : ℤ) : ℤ) : Word q) b := by
  let P := parallelDivisionSchedule q width
  let bit := b.castLE P.resultCount_le
  let args (j : Fin (2 ^ q)) : Fin P.literalCount → Bool :=
    carryInputs (modularBit (a j : Word q)) (modularBit (order.factorial : Word q))
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    polynomialPrefixAddress, hasseQuotientGather, block_address_div d b, block_address_mod d b,
    AddressedGate.eval, LayerSchedule.routeInto_contents, hasseDivisionRoute_pack input a
      hOrder hNum]
  change (P.replicate (2 ^ q)).contents (P.packBlocks args) P.depth
    (d.val * P.width + bit.val) = _
  refine (P.replicate_contents args P.depth d bit).trans ((P.eval_eq_contents (args d)
    b).symm.trans ?_)
  simpa only [args, Int.cast_natCast] using
    parallelDivisionSchedule_eval hCapacity (a d) (order.factorial : ℤ)
      (by exact_mod_cast Nat.factorial_pos order)
      (by simpa only [Int.natAbs_natCast] using hFactorial) (hMagnitude d) b

/-- Both routing layers and the factorial carry have compact bank addresses. -/
theorem hasseNormalizationSchedule_directory {source : List Bool → LayerSchedule}
    (hs : LayerDirectory source) {q order width : List Bool → ℕ}
    (hq : UnaryFn q) (ho : DirectoryNat order) (hw : DirectoryNat width)
    {numerator : List Bool → ℕ → AddressedGate}
    (hn : DirectoryRouter fun x _ i => numerator x i) :
    LayerDirectory (fun x => hasseNormalizationSchedule (source x) (q x) (order x) (width x)
      (numerator x)) := by
  let N := DirectoryNat.twoPow hq
  let cells := N.mul N
  let factorial := factorialWordSchedule_directory hq ho
  let frame := hs.routeCarryAlong (core := fun _ _ => .constant false) factorial cells
    (fun _ _ _ => DirectoryGate.constant false) hn
  let division := parallelDivisionDirectory hq hw
  have bank : LayerDirectory (fun x => hasseDivisionBank (source x) (q x) (order x) (width x)
      (numerator x)) := by
    apply frame.routeInto (division.replicate N)
    intro packet _ wire hp _ hi
    let n := N.comp hp
    let w := division.width.comp hp
    let bit := hi.mod w
    let degree := hi.div w
    exact .branch (bit.lt n) (.copy ((factorial.width.comp hp).add ((degree.mul n).add bit)))
      (.branch (bit.lt ((DirectoryNat.constant 2).mul n)) (.copy (bit.sub n))
        (DirectoryGate.constant false))
  apply bank.routeInto (LayerDirectory.source cells)
  intro packet _ wire hp _ hi
  let n := N.comp hp
  exact .copy (((hi.div n).mul (division.width.comp hp)).add (hi.mod n))

end RelativizedClasses
