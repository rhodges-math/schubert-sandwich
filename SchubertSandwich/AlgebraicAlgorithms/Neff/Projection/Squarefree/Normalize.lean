import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Leading
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.IntegralLayerNormalization
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.MatrixWords

/-! # Integral normalization of an exact squarefree Cramer prefix -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Read the numerator's leading word and retain both coefficient arrays. -/
abbrev squarefreeNormalizeLeadingFrame (q : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let L := squarefreeLeadingWordSchedule q
  (bitSource (2 * (n*n))).routeInto (L.carryAlong (2 * (n*n)))
    (L.carryRoute (fun w => .copy (n*n + w)) AddressedGate.copy)

/-- One arm takes the original leading coefficient, a numerator word, and the numerator's leading
word. -/
def squarefreeNormalizeScaleRoute (q width degree w : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let a := n * n
  let l := (squarefreeLeadingWordSchedule q).width
  let s := (integralScaleSchedule q width).width
  let i := w / s
  let j := w % s
  if j < n then .copy (l + (degree * n + j))
  else if j < 2 * n then .copy (l + a + (i * n + (j - n)))
  else if j < 2 * n + n then .copy (j - 2 * n)
  else .constant false

/-- Independent exact divisions restore the integral scale of all coefficients concurrently. -/
abbrev squarefreeNormalizeScaleBank (q width degree : ℕ) : LayerSchedule :=
  (squarefreeNormalizeLeadingFrame q).routeInto ((integralScaleSchedule q width).replicate (2 ^ q))
    (squarefreeNormalizeScaleRoute q width degree)

/-- Gather the leading coefficient word of each scaling arm. -/
def squarefreeNormalizeRead (q width w : ℕ) : AddressedGate :=
  let n := 2 ^ q
  .copy ((w / n) * (integralScaleSchedule q width).width + w % n)

/-- The result uses the original polynomial leading coefficient as the common scale. -/
abbrev squarefreeNormalizeSchedule (q width degree : ℕ) : LayerSchedule :=
  (squarefreeNormalizeScaleBank q width degree).routeInto (bitSource (2 ^ q * 2 ^ q))
    (squarefreeNormalizeRead q width)

private theorem squarefreeNormalizeLeadingFrame_read {q : ℕ} (p N : ℤ[X]) :
    let n := 2 ^ q
    let L := squarefreeLeadingWordSchedule q
    let S := squarefreeNormalizeLeadingFrame q
    let input := remainderPairBits p N
    (∀ b : Fin n, S.contents input S.depth b.val =
      L.circuit.eval (polynomialPrefixBits (N.map (Int.castRingHom (Word q)))) b) ∧
    (∀ w : Fin (2 * (n*n)), S.contents input S.depth (L.width + w.val) = input w) := by
  intro n L S input
  let X := bitSource (2 * (n*n))
  let raw := polynomialPrefixBits (N.map (Int.castRingHom (Word q)))
  let src := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
  have hcore : (fun i : Fin L.literalCount => (AddressedGate.copy (n*n + i.val)).eval
      (X.contents input 0)) = raw := funext (bitSource_carryInputs_second src raw)
  have hretain : (fun i : Fin (2 * (n*n)) => (AddressedGate.copy i.val).eval
      (X.contents input 0)) = input := funext (bitSource_contents input)
  rw [X.routeCarryAlong_contents L (2 * (n*n)) (fun w => .copy (n*n + w))
    AddressedGate.copy input, hcore, hretain]
  exact ⟨fun b => (L.carryAlong_core _ _ (b.isLt.trans_le L.resultCount_le)).trans
      (L.eval_eq_contents raw b).symm,
    fun w => L.carryAlong_retained _ _ le_rfl w⟩

private theorem squarefreeNormalizeScaleBank_load {q width : ℕ} (p N : ℤ[X])
    (hdegree : p.natDegree < 2 ^ q) (hN : N ≠ 0) (hNd : N.natDegree < 2 ^ q)
    (hfit : signedWordFits (2 ^ q) N.leadingCoeff) :
    let S := integralScaleSchedule q width
    let F := squarefreeNormalizeLeadingFrame q
    let args := fun i : Fin (2 ^ q) => integralScaleInputs (q := q) p.leadingCoeff (N.coeff
      i.val) N.leadingCoeff
    (fun w : Fin (2 ^ q * S.width) =>
      (squarefreeNormalizeScaleRoute q width p.natDegree w.val).eval (F.contents (remainderPairBits
        p N) F.depth)) =
      S.packBlocks args := by
  intro S F args
  let n := 2 ^ q
  let a := n*n
  let L := squarefreeLeadingWordSchedule q
  let raw := polynomialPrefixBits (N.map (Int.castRingHom (Word q)))
  let src := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
  let d : Fin n := ⟨p.natDegree, hdegree⟩
  obtain ⟨hcore, hsave⟩ := squarefreeNormalizeLeadingFrame_read (q := q) p N
  funext w
  obtain ⟨i, j, e⟩ := exists_block_address w
  have ew : w = ⟨i.val * S.width + j.val, block_address_lt i j⟩ := Fin.ext e
  rw [ew]
  have hroute :
      squarefreeNormalizeScaleRoute q width p.natDegree (i.val * S.width + j.val) =
      (if j.val < n then .copy (L.width + (p.natDegree * n + j.val))
      else if j.val < 2*n then .copy (L.width + a + (i.val * n + (j.val-n)))
      else if j.val < 2*n+n then .copy (j.val - 2*n) else AddressedGate.constant false) := by
    let w := i.val * S.width + j.val
    change (if w % S.width < n then .copy (L.width + (p.natDegree * n + w % S.width))
      else if w % S.width < 2*n then .copy (L.width + a + (w / S.width * n + (w % S.width - n)))
      else if w % S.width < 2*n+n then .copy (w % S.width - 2*n) else AddressedGate.constant
        false) = _
    have hm : w % S.width = j.val := block_address_mod i j
    have hd : w / S.width = i.val := block_address_div i j
    rw [hm, hd]
  rw [hroute]
  simp only [LayerSchedule.packBlocks, block_address_div i j, block_address_mod i j]
  change (if j.val < n then .copy (L.width + (p.natDegree * n + j.val))
    else if j.val < 2*n then .copy (L.width + a + (i.val * n + (j.val-n)))
    else if j.val < 2*n+n then .copy (j.val - 2*n) else AddressedGate.constant false).eval _ =
    if h : j.val < 2*n+n then args i ⟨j.val, by omega⟩ else false
  by_cases h1 : j.val < n
  · have h3 : j.val < 2*n+n := by omega
    rw [ite_eq_left h1, dite_eq_left h3, AddressedGate.eval]
    let b : Fin n := ⟨j.val, h1⟩
    let k := polynomialPrefixAddress d b
    let r : Fin (2*a) := k.castLE (Nat.le_mul_of_pos_left a (by decide))
    change F.contents (remainderPairBits p N) F.depth (L.width + r.val) = _
    rw [hsave r]
    have h := bitSource_carryInputs_first src raw k
    change (bitSource (2*a)).contents (carryInputs src raw) 0 r.val = src k at h
    rw [bitSource_contents (carryInputs src raw) r] at h
    change carryInputs src raw r = _
    rw [h]
    change polynomialPrefixBits (p.map (Int.castRingHom (Word q))) (polynomialPrefixAddress d b) = _
    rw [polynomialPrefixBits_at, coeff_map]
    have hd : d.val = p.natDegree := rfl
    rw [hd, coeff_natDegree]
    change modularBit (p.leadingCoeff : Word q) b =
      (bitSource (2*n)).carryInputs
        (carryInputs (modularBit (p.leadingCoeff : Word q)) (modularBit (N.coeff i.val : Word q)))
        (modularBit (N.leadingCoeff : Word q)) ⟨j.val, by omega⟩
    rw [LayerSchedule.carryInputs, dite_eq_left (show j.val < 2*n by omega)]
    change _ = (bitSource (2*n)).contents (carryInputs _ _) 0 b.val
    exact (bitSource_carryInputs_first _ _ b).symm
  · rw [ite_eq_right h1]
    by_cases h2 : j.val < 2*n
    · have h3 : j.val < 2*n+n := by omega
      rw [ite_eq_left h2, dite_eq_left h3, AddressedGate.eval]
      let b : Fin n := ⟨j.val-n, by omega⟩
      let k := polynomialPrefixAddress i b
      let r : Fin (2*a) := ⟨a + k.val, by have hk : k.val < a := k.isLt; omega⟩
      rw [Nat.add_assoc L.width a]
      change F.contents (remainderPairBits p N) F.depth (L.width + r.val) = _
      rw [hsave r]
      have h := bitSource_carryInputs_second src raw k
      change (bitSource (2*a)).contents (carryInputs src raw) 0 r.val = raw k at h
      rw [bitSource_contents (carryInputs src raw) r] at h
      change carryInputs src raw r = _
      rw [h]
      change polynomialPrefixBits (N.map (Int.castRingHom (Word q))) (polynomialPrefixAddress
        i b) = _
      rw [polynomialPrefixBits_at, coeff_map]
      change modularBit (N.coeff i.val : Word q) b =
        (bitSource (2*n)).carryInputs
          (carryInputs (modularBit (p.leadingCoeff : Word q)) (modularBit (N.coeff i.val : Word q)))
          (modularBit (N.leadingCoeff : Word q)) ⟨j.val, by omega⟩
      rw [LayerSchedule.carryInputs, dite_eq_left h2]
      change _ = (bitSource (2*n)).contents (carryInputs _ _) 0 j.val
      have e : j.val = n + b.val := by change j.val = n + (j.val-n); omega
      rw [e]
      exact (bitSource_carryInputs_second _ _ b).symm
    · rw [ite_eq_right h2]
      by_cases h3 : j.val < 2*n+n
      · rw [ite_eq_left h3, dite_eq_left h3, AddressedGate.eval]
        let b : Fin n := ⟨j.val-2*n, by omega⟩
        rw [show j.val - 2*n = b.val from rfl, hcore b, squarefreeLeadingWordSchedule_eval
          hN hfit hNd]
        change modularBit (N.leadingCoeff : Word q) b =
          (bitSource (2*n)).carryInputs
            (carryInputs (modularBit (p.leadingCoeff : Word q)) (modularBit (N.coeff i.val
              : Word q)))
            (modularBit (N.leadingCoeff : Word q)) ⟨j.val, h3⟩
        rw [LayerSchedule.carryInputs, dite_eq_right h2]
      · rw [ite_eq_right h3, dite_eq_right h3, AddressedGate.eval]

/-- Given the exact coefficient equations, every finite output address returns the integral
scale. -/
theorem squarefreeNormalizeSchedule_eval {q width : ℕ} {p N R : ℤ[X]}
    (hp : p.natDegree < 2 ^ q) (hN : N.leadingCoeff ≠ 0) (hNd : N.natDegree < 2 ^ q)
    (hfit : signedWordFits (2 ^ q) N.leadingCoeff) (hmag : N.leadingCoeff.natAbs ≤ 2 ^ width)
    (hc : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (hmul : ∀ i, |((p.leadingCoeff * N.coeff i : ℤ) : ℝ)| ≤ (2 : ℝ) ^ width)
    (he : ∀ i, N.leadingCoeff * R.coeff i = p.leadingCoeff * N.coeff i)
    (i bit : Fin (2 ^ q)) :
    (squarefreeNormalizeSchedule q width p.natDegree).circuit.eval (remainderPairBits p N)
      (polynomialPrefixAddress i bit) = modularBit (R.coeff i.val : Word q) bit := by
  let S := integralScaleSchedule q width
  let B := squarefreeNormalizeScaleBank q width p.natDegree
  let args := fun i : Fin (2 ^ q) => integralScaleInputs (q := q) p.leadingCoeff (N.coeff i.val)
    N.leadingCoeff
  let b : Fin S.width := bit.castLE S.resultCount_le
  let input := remainderPairBits (q := q) p N
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  simp only [squarefreeNormalizeRead, polynomialPrefixAddress, block_address_div, block_address_mod,
    AddressedGate.eval]
  change B.contents input B.depth (i.val * S.width + b.val) = _
  rw [LayerSchedule.routeInto_contents, squarefreeNormalizeScaleBank_load p N hp
    (leadingCoeff_ne_zero.mp hN) hNd hfit, S.replicate_contents args S.depth i b]
  change S.contents (args i) S.depth bit.val = _
  rw [← S.eval_eq_contents (args i) bit]
  exact integralScaleCoefficient_of_reconstruct hc hN he i.val bit hmag hfit (hmul i.val)

/-- The packed row and scaling schedules retain compact directories. -/
theorem squarefreeNormalizeDirectory {q width degree : List Bool → ℕ} (hq : UnaryFn q)
    (hw : DirectoryNat width) (hd : DirectoryNat degree) :
    LayerDirectory (fun x => squarefreeNormalizeSchedule (q x) (width x) (degree x)) := by
  let n := DirectoryNat.twoPow hq
  let a := n.mul n
  let c := DirectoryNat.constant
  let two := (c 2).mul a
  let L := squarefreeLeadingWordDirectory hq
  let S := integralScaleDirectory hq hw
  have F : LayerDirectory (fun x => squarefreeNormalizeLeadingFrame (q x)) := by
    apply (LayerDirectory.source two).routeCarryAlong L two
    · intro shape layer wire hf hl hi
      exact .copy ((a.comp hf).add hi)
    · intro shape layer wire hf hl hi
      exact .copy hi
  have B : LayerDirectory (fun x => squarefreeNormalizeScaleBank (q x) (width x) (degree x)) := by
    apply F.routeInto (S.replicate n)
    intro shape layer wire hf hl hi
    let N := n.comp hf
    let A := a.comp hf
    let l := L.width.comp hf
    let s := S.width.comp hf
    let i := hi.div s
    let j := hi.mod s
    let twoN := (c 2).mul N
    let threeN := twoN.add N
    exact .branch (j.lt N) (.copy (l.add (((hd.comp hf).mul N).add j)))
      (.branch (j.lt twoN) (.copy ((l.add A).add ((i.mul N).add (j.sub N))))
        (.branch (j.lt threeN) (.copy (j.sub twoN)) (DirectoryGate.constant false)))
  apply B.routeInto (LayerDirectory.source a)
  intro shape layer wire hf hl hi
  let N := n.comp hf
  exact .copy (((hi.div N).mul (S.width.comp hf)).add (hi.mod N))

end RelativizedClasses
