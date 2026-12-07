import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.AugmentedUnflatten

/-! # A coefficient-prefix Sturm row for each prepared chart polynomial -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial Polynomial

/-- Route all coefficient prefixes and put the constant denominator one last. -/
def sturmUnflattenRowRoute (q base vars count offset wire : ℕ) : AddressedGate :=
  let W := 2 ^ q * 2 ^ q
  if wire / W < count then sturmUnflattenGate q base vars offset (wire / W) (wire % W)
  else .constant (decide (wire % W = 0))

/-- Read a flattened polynomial as a packed row of coefficient blocks and carry the original
source. -/
abbrev sturmUnflattenRow (source : LayerSchedule) (q base vars count offset : ℕ) : LayerSchedule :=
  let T := bitSource ((count + 1) * (2 ^ q * 2 ^ q))
  source.routeInto (T.carryAlong source.width)
    (T.carryRoute (sturmUnflattenRowRoute q base vars count offset) AddressedGate.copy)

/-- The polynomial unflattening schedule has a polynomial-time directory from the radix, variable
count and source offset. -/
theorem sturmUnflattenRow_directory {source : List Bool → LayerSchedule}
    (hs : LayerDirectory source) {q base vars count offset : List Bool → ℕ}
    (hq : UnaryFn q) (hb : DirectoryNat base) (hv : UnaryFn vars)
    (hc : DirectoryNat count) (ho : DirectoryNat offset) :
    LayerDirectory (fun x => sturmUnflattenRow (source x) (q x) (base x) (vars x) (count x)
      (offset x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  apply hs.routeCarryAlong (LayerDirectory.source ((hc.add (.constant 1)).mul W)) hs.width
  · intro shape layer wire hp _ hi
    let w := W.comp hp
    let k := hi.div w
    let bit := hi.mod w
    exact .branch (k.lt (hc.comp hp))
      (sturmUnflattenGate_directory (hq.comp hp) (hb.comp hp) (hv.comp hp) (ho.comp hp) k bit)
      (.test (bit.eq (.constant 0)))
  · intro shape layer wire _ _ hi
    exact .copy hi

/-- The source registers are preserved after the unflattened packed coefficient prefix. -/
theorem sturmUnflattenRow_retained {source : LayerSchedule} {q base vars count offset : ℕ}
    (input : Fin source.literalCount → Bool) (i : ℕ) :
    let S := sturmUnflattenRow source q base vars count offset
    S.contents input S.depth ((count + 1) * (2 ^ q * 2 ^ q) + i) = source.contents input
      source.depth i :=
  sturmCarryAll_retained source _ (sturmUnflattenRowRoute q base vars count offset) input i

/-- The Sturm row starts algebraically as the input polynomial with denominator one. -/
theorem sturmUnflattenRow_reads {source : LayerSchedule} {q base vars count offset : ℕ}
    (hb : 1 < base) (hRoom : base ^ (vars + 1) ≤ 2 ^ q)
    (p : Polynomial (MvPolynomial (Fin vars) ℤ)) (hp : (flattenUnivariate vars p).totalDegree
      < base)
    (hd : p.natDegree < base) (hc : ∀ i, (p.coeff i).totalDegree < base)
    (input : Fin source.literalCount → Bool)
    (hRead : ∀ bit : Fin (2 ^ q * 2 ^ q), source.contents input source.depth (offset + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base (flattenUnivariate vars p)) bit) :
    let S := sturmUnflattenRow source q base vars count offset
    (SturmRowPrefixLayout.packed q count 0).Reads q base count (S.contents input S.depth)
      (SymbolicSturmRow.ofPolynomial p) := by
  intro S
  let W := 2 ^ q * 2 ^ q
  let T := bitSource ((count + 1) * W)
  let route := sturmUnflattenRowRoute q base vars count offset
  let read := source.contents input source.depth
  have hCore (i : Fin T.literalCount) : S.contents input S.depth i.val = (route i.val).eval
    read := by
    change (source.routeInto (T.carryAlong source.width) (T.carryRoute route .copy)).contents
      input _ i.val = _
    rw [LayerSchedule.routeCarryAlong_contents, LayerSchedule.carryAlong_core _ _ _ i.isLt,
      bitSource_contents _ i]
  constructor
  · intro k b
    let i : Fin T.literalCount := ⟨k.val * W + b.val, block_address_lt (k.castLE (Nat.le_succ _)) b⟩
    change S.contents input S.depth (0 + k.val * W + b.val) =
      polynomialPrefixBits (radixWordPolynomial base (p.coeff k.val)) b
    rw [Nat.zero_add, hCore i]
    have hdiv : i.val / W = k.val := block_address_div (k.castLE (Nat.le_succ _)) b
    have hmod : i.val % W = b.val := block_address_mod (k.castLE (Nat.le_succ _)) b
    change (if i.val / W < count then sturmUnflattenGate q base vars offset (i.val / W) (i.val % W)
      else .constant (decide (i.val % W = 0))).eval read = _
    rw [hdiv, hmod, ite_eq_left k.isLt]
    exact sturmUnflattenGate_read hb hRoom p hp hd hc read hRead k.val b
  · intro b
    let k : Fin (count + 1) := ⟨count, Nat.lt_succ_self _⟩
    let i : Fin T.literalCount := ⟨count * W + b.val, block_address_lt k b⟩
    change S.contents input S.depth (0 + count * W + b.val) =
      polynomialPrefixBits (radixWordPolynomial base (1 : MvPolynomial (Fin vars) ℤ)) b
    rw [Nat.zero_add, hCore i, sturmPrefix_one]
    have hdiv : i.val / W = count := block_address_div k b
    have hmod : i.val % W = b.val := block_address_mod k b
    change (if i.val / W < count then sturmUnflattenGate q base vars offset (i.val / W) (i.val % W)
      else .constant (decide (i.val % W = 0))).eval read = _
    rw [hdiv, hmod, ite_eq_right (Nat.lt_irrefl _)]
    rfl

end RelativizedClasses
