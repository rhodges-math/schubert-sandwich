import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.PortsSign
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Capacity
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Projection

/-! # Form one positive-denominator coordinate polynomial record -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Keep the source coefficients before the signed first multiplicity layer. -/
abbrev neffProjectionSignedFrame (q size degree width : ℕ) : LayerSchedule :=
  (bitSource (2 ^ q * 2 ^ q)).parallelPair (integerMultiplicityLayerSchedule q size degree 1 width)

/-- Copy the signed numerator row or the original leading coefficient into the polarity bank. -/
def neffProjectionNormalizeLoad (q degree wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let width := (signedNegationFrame q).width
  let row := wire / width
  let bit := wire % width
  if bit < n then
    if row < n then .copy (n*n + (row*n + bit))
    else .copy (degree*n + bit)
  else .constant false

/-- The output contains the positive-scale numerator prefix and then its denominator word. -/
def neffProjectionNormalizeSchedule (q size degree width : ℕ) : LayerSchedule :=
  (neffProjectionSignedFrame q size degree width).routeInto (projectionSignCorrectionSchedule q)
    (neffProjectionNormalizeLoad q degree)

/-- The polarity bank takes all coefficient words, ending with the original leading coefficient. -/
def neffProjectionSignedWords {q : ℕ} (p G : ℤ[X]) (j : Fin (2 ^ q + 1)) : Word q :=
  if j.val < 2 ^ q then (G.coeff j.val : Word q) else (p.leadingCoeff : Word q)

private theorem neffProjectionNormalizeLoad_pack {q degree : ℕ} (p G : ℤ[X])
    (hpd : p.natDegree = degree) (hd : degree < 2 ^ q) (read : ℕ → Bool)
    (src : ∀ i : Fin (2 ^ q*2 ^ q), read i.val =
      polynomialPrefixBits (p.map (Int.castRingHom (Word q))) i)
    (sgn : ∀ i : Fin (2 ^ q*2 ^ q), read (2 ^ q*2 ^ q + i.val) =
      polynomialPrefixBits (G.map (Int.castRingHom (Word q))) i) :
    let S := signedNegationFrame q
    let n := 2 ^ q
    (fun w : Fin ((n+1)*S.width) => (neffProjectionNormalizeLoad q degree w.val).eval read) =
      S.packBlocks (fun j => modularBit (neffProjectionSignedWords p G j)) := by
  intro S n
  funext w
  obtain ⟨r,b,e⟩ := exists_block_address w
  have hdiv : w.val / S.width = r.val := e ▸ block_address_div r b
  have hmod : w.val % S.width = b.val := e ▸ block_address_mod r b
  have hw : w = ⟨r.val * S.width + b.val, block_address_lt r b⟩ := Fin.ext e
  change (if w.val%S.width < n then
      if w.val/S.width < n then .copy (n*n + (w.val/S.width*n + w.val%S.width))
      else .copy (degree*n + w.val%S.width) else AddressedGate.constant false).eval read = _
  rw [hdiv,hmod]
  conv_rhs =>
    rw [hw]
    simp only [LayerSchedule.packBlocks, block_address_div r b, block_address_mod r b]
  change (if b.val<n then if r.val<n then .copy (n*n + (r.val*n+b.val))
    else .copy (degree*n+b.val) else AddressedGate.constant false).eval read =
    if h : b.val<n then modularBit (neffProjectionSignedWords p G r) ⟨b.val,h⟩ else false
  by_cases hb : b.val < n
  · rw [ite_eq_left hb, dite_eq_left hb]
    let bit : Fin n := ⟨b.val,hb⟩
    by_cases hr : r.val < n
    · rw [ite_eq_left hr, AddressedGate.eval]
      let i : Fin n := ⟨r.val,hr⟩
      change read (n*n + (polynomialPrefixAddress i bit).val) =
        modularBit (neffProjectionSignedWords p G r) bit
      rw [sgn (polynomialPrefixAddress i bit), polynomialPrefixBits_at, coeff_map,
        neffProjectionSignedWords, ite_eq_left hr]
      rfl
    · rw [ite_eq_right hr, AddressedGate.eval]
      let i : Fin n := ⟨degree,hd⟩
      change read (polynomialPrefixAddress i bit).val = modularBit (neffProjectionSignedWords
        p G r) bit
      rw [src (polynomialPrefixAddress i bit), polynomialPrefixBits_at, coeff_map,
        show i.val = degree from rfl, ← hpd, coeff_natDegree, neffProjectionSignedWords,
          ite_eq_right hr]
      rfl
  · rw [ite_eq_right hb, dite_eq_right hb, AddressedGate.eval]

private theorem neffProjectionSignedFrame_read {q size degree bits : ℕ}
    (hcap : integerMultiplicityCapacity size degree bits < 2 ^ q)
    (hs : degree+degree ≤ size) (hsize : degree+1 ≤ size)
    {p : ℤ[X]} (hp : p ≠ 0) (hpd : p.natDegree = degree) (hk : 1 ≤ degree)
    (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ)^bits) :
    let width := integerMultiplicityScaleBits size degree bits
    let S := neffProjectionSignedFrame q size degree width
    let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
    let G := integralDerivativeLayer p 1
    (∀ i : Fin (2 ^ q*2 ^ q), S.contents input S.depth i.val = input i) ∧
    (∀ i : Fin (2 ^ q*2 ^ q), S.contents input S.depth (2 ^ q*2 ^ q+i.val) =
      polynomialPrefixBits (G.map (Int.castRingHom (Word q))) i) := by
  intro width S input G
  let A := bitSource (2 ^ q*2 ^ q)
  let B := integerMultiplicityLayerSchedule q size degree 1 width
  constructor
  · intro i
    let j : Fin S.resultCount := i.castLE (Nat.le_add_right _ B.resultCount)
    change S.contents input S.depth j.val = input i
    rw [← S.eval_eq_contents input j, A.parallelPair_left (b := B) rfl input i,
      A.eval_eq_contents, bitSource_contents]
  · intro i
    let j : Fin S.resultCount := ⟨A.resultCount+i.val, Nat.add_lt_add_left i.isLt A.resultCount⟩
    change S.contents input S.depth j.val = _
    rw [← S.eval_eq_contents input j, A.parallelPair_right (b := B) rfl input i]
    exact integerMultiplicityLayer_eval (q := q) (size := size) (degree := degree)
      (k := 1) (bits := bits) hcap hs hsize hp hpd hk hc i

private theorem neffProjectionNormalize_run {q size degree bits : ℕ}
    (hcap : integerMultiplicityCapacity size degree bits < 2 ^ q)
    (hs : degree+degree ≤ size) (hsize : degree+1 ≤ size) (hd : degree < 2 ^ q)
    {p : ℤ[X]} (hp : p ≠ 0) (hpd : p.natDegree = degree) (hk : 1 ≤ degree)
    (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ)^bits) (row : Fin (2 ^ q+1)) (b : Fin (2 ^ q)) :
    let width := integerMultiplicityScaleBits size degree bits
    let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
    let G := integralDerivativeLayer p 1
    let S := neffProjectionNormalizeSchedule q size degree width
    let N := signedNegationFrame q
    let i : Fin ((2 ^ q+1)*2 ^ q) := ⟨row.val*2 ^ q+b.val,block_address_lt row b⟩
    S.contents input S.depth i.val =
      (projectionSignCorrectionSchedule q).circuit.eval
        (N.packBlocks (fun j => modularBit (neffProjectionSignedWords p G j))) i := by
  intro width input G S N i
  let F := neffProjectionSignedFrame q size degree width
  let Q := projectionSignCorrectionSchedule q
  let read := F.contents input F.depth
  obtain ⟨first, second⟩ := neffProjectionSignedFrame_read hcap hs hsize hp hpd hk hc
  have loaded := neffProjectionNormalizeLoad_pack (q := q) p G hpd hd read first second
  have eq := LayerSchedule.eval_routeInto (source := F) (target := Q)
    (neffProjectionNormalizeLoad q degree) input _ loaded i
  exact (S.eval_eq_contents input i).symm.trans eq

private theorem neffProjectionSignedWords_last {q : ℕ} (p G : ℤ[X]) :
    neffProjectionSignedWords p G (Fin.last (2 ^ q)) = (p.leadingCoeff : Word q) := by
  rw [neffProjectionSignedWords, Fin.val_last, ite_eq_right (Nat.lt_irrefl _)]

/-- The leading bank holds the exact positive-scale integer projection numerator. -/
theorem neffProjectionNormalize_numerator {q size degree bits : ℕ}
    (hcap : integerMultiplicityCapacity size degree bits < 2 ^ q)
    (hs : degree+degree ≤ size) (hsize : degree+1 ≤ size) (hd : degree < 2 ^ q)
    {p : ℤ[X]} (hp : p ≠ 0) (hpd : p.natDegree = degree) (hk : 1 ≤ degree)
    (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ)^bits) (hf : signedWordFits (2 ^ q) p.leadingCoeff)
    (a b : Fin (2 ^ q)) :
    let S := neffProjectionNormalizeSchedule q size degree (integerMultiplicityScaleBits
      size degree bits)
    let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
    S.contents input S.depth (a.val*2 ^ q+b.val) =
      modularBit ((neffProjectionSplitNumerator p).coeff a.val : Word q) b := by
  intro S input
  let n := 2 ^ q
  let row := a.castLE (Nat.le_succ n)
  have run := neffProjectionNormalize_run hcap hs hsize hd hp hpd hk hc row b
  change S.contents input S.depth (row.val*n+b.val) = _
  have hrow : row.val < 2 ^ q := a.isLt
  have adjusted := projectionSignCorrectionSchedule_eval (q := q)
    (neffProjectionSignedWords (q := q) p (integralDerivativeLayer p 1)) row b
  refine run.trans (adjusted.trans ?_)
  rw [neffProjectionSignedWords_last, modularBit_sign_width (Nat.two_pow_pos q) hf,
    neffProjectionSignedWords, ite_eq_left hrow, show row.val = a.val from rfl,
    neffSplitNumerator_eq_integralLayer hp]
  by_cases h : p.leadingCoeff < 0
  · simp only [h, decide_true, ite_true, coeff_neg, Int.cast_neg]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]

/-- The suffix is the magnitude of the nonzero original leading coefficient. -/
theorem neffProjectionNormalize_denominator {q size degree bits : ℕ}
    (hcap : integerMultiplicityCapacity size degree bits < 2 ^ q)
    (hs : degree+degree ≤ size) (hsize : degree+1 ≤ size) (hd : degree < 2 ^ q)
    {p : ℤ[X]} (hp : p ≠ 0) (hpd : p.natDegree = degree) (hk : 1 ≤ degree)
    (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ)^bits) (hf : signedWordFits (2 ^ q) p.leadingCoeff)
    (b : Fin (2 ^ q)) :
    let S := neffProjectionNormalizeSchedule q size degree (integerMultiplicityScaleBits
      size degree bits)
    let input := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
    S.contents input S.depth (2 ^ q*2 ^ q+b.val) =
      p.leadingCoeff.natAbs.testBit b.val := by
  intro S input
  rw [← modularBit_natCast p.leadingCoeff.natAbs b]
  let row := Fin.last (2 ^ q)
  have run := neffProjectionNormalize_run hcap hs hsize hd hp hpd hk hc row b
  change S.contents input S.depth (row.val*2 ^ q+b.val) = _
  have adjusted := projectionSignCorrectionSchedule_eval (q := q)
    (neffProjectionSignedWords (q := q) p (integralDerivativeLayer p 1)) row b
  refine run.trans (adjusted.trans ?_)
  rw [neffProjectionSignedWords_last, modularBit_sign_width (Nat.two_pow_pos q) hf]
  by_cases h : p.leadingCoeff < 0
  · have he : -(p.leadingCoeff : Word q) = (p.leadingCoeff.natAbs : Word q) := by
      rw [← Int.cast_neg, ← Int.natAbs_neg p.leadingCoeff, ← Int.cast_natCast,
        Int.natAbs_of_nonneg (by omega)]
    simp only [h, decide_true, ite_true, he]
  · have he : (p.leadingCoeff : Word q) = (p.leadingCoeff.natAbs : Word q) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
    simp only [h, decide_false, Bool.false_eq_true, ite_false, he]

end RelativizedClasses
