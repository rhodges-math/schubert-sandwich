import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdScheduleRouting
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdTree

/-! # The selected modular common-factor computation on nonzero polynomial pairs -/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem gcdDegreePairArm_width (q size j : ℕ) :
    (gcdDegreePairArm q size j).width = (gcdDegreePairArm q size 0).width := rfl

private theorem gcdDegreePairArm_depth (q size j : ℕ) :
    (gcdDegreePairArm q size j).depth = (gcdDegreePairArm q size 0).depth := rfl

private theorem gcdDegreePairArm_literals (q size j : ℕ) :
    (gcdDegreePairArm q size j).literalCount = 2 * (2 ^ q * 2 ^ q) := rfl

private theorem gcdDegreePairBank_read {q size : ℕ}
    (input : Fin (2 * (2 ^ q * 2 ^ q)) → Bool) (j : Fin (2 ^ (q + q)))
    (i : Fin (gcdDegreePairArm q size 0).width) :
    let E := gcdDegreePairBank q size
    let S := gcdDegreePairArm q size j.val
    E.contents input E.depth (j.val * (gcdDegreePairArm q size 0).width + i.val) =
      S.contents input S.depth i.val := by
  intro E S
  let family := gcdDegreePairArm q size
  have hl (k : Fin (2 ^ (q + q))) : (family k.val).literalCount = (family 0).literalCount :=
    (gcdDegreePairArm_literals q size k.val).trans (gcdDegreePairArm_literals q size 0).symm
  have hw (k : Fin (2 ^ (q + q))) : (family k.val).width = (family 0).width :=
    gcdDegreePairArm_width q size k.val
  have hd (k : Fin (2 ^ (q + q))) : (family k.val).depth = (family 0).depth :=
    gcdDegreePairArm_depth q size k.val
  have run := broadcastFamily_contents (family := family) (blocks := 2 ^ (q + q)) hl hw hd input j i
  have hi : input ∘ Fin.cast (hl j) = input := by funext k; rfl
  rw [hi] at run
  exact run.trans (congrArg (fun depth => S.contents input depth i.val) (hd j).symm)

private theorem gcdDegreePairJoinedFrame_oneHot {q size bits : ℕ}
    {p r : ℤ[X]} (hp : p ≠ 0) (hr : r ≠ 0)
    (ha : p.natDegree < 2 ^ q) (hb : r.natDegree < 2 ^ q)
    (hw : bits + 1 < 2 ^ q)
    (hpBits : |p.leadingCoeff| ≤ (2 : ℤ) ^ bits)
    (hrBits : |r.leadingCoeff| ≤ (2 : ℤ) ^ bits) (j : Fin (2 ^ (q + q))) :
    let S := gcdDegreePairJoinedFrame q size
    let input := remainderPairBits p r
    S.contents input S.depth j.val = true ↔ j.val = p.natDegree * 2 ^ q + r.natDegree := by
  intro S input
  rw [gcdDegreePairJoinedFrame_flags p r j]
  let j' : Fin (2 ^ q * 2 ^ q) := j.cast (pow_add 2 q q)
  obtain ⟨a, b, he⟩ := exists_block_address j'
  have hl : j.val / 2 ^ q = a.val := he ▸ block_address_div a b
  have hn : j.val % 2 ^ q = b.val := he ▸ block_address_mod a b
  rw [hl, hn]
  have e₁ := pairDegreeMaskSchedule_run p r (0 : Fin 2) a
  have e₂ := pairDegreeMaskSchedule_run p r (1 : Fin 2) b
  have e₁a : (0 : Fin 2).val * (parallelDegreeMask q).width + a.val = a.val := by
    change 0 * (parallelDegreeMask q).width + a.val = _
    rw [zero_mul, zero_add]
  have e₂a : (1 : Fin 2).val * (parallelDegreeMask q).width + b.val =
      (parallelDegreeMask q).width + b.val := by
    change 1 * (parallelDegreeMask q).width + b.val = _
    rw [one_mul]
  have e₁b : (if (0 : Fin 2).val = 0 then p else r) = p := rfl
  have e₂b : (if (1 : Fin 2).val = 0 then p else r) = r := rfl
  change (pairDegreeMaskSchedule q).contents input (pairDegreeMaskSchedule q).depth
    ((0 : Fin 2).val * (parallelDegreeMask q).width + a.val) =
      (parallelDegreeMask q).circuit.eval
        (polynomialPrefixBits ((if (0 : Fin 2).val = 0 then p else r).map (Int.castRingHom
          (Word q)))) a at e₁
  change (pairDegreeMaskSchedule q).contents input (pairDegreeMaskSchedule q).depth
    ((1 : Fin 2).val * (parallelDegreeMask q).width + b.val) =
      (parallelDegreeMask q).circuit.eval
        (polynomialPrefixBits ((if (1 : Fin 2).val = 0 then p else r).map (Int.castRingHom
          (Word q)))) b at e₂
  rw [e₁a, e₁b] at e₁
  rw [e₂a, e₂b] at e₂
  change (pairDegreeMaskSchedule q).contents input (pairDegreeMaskSchedule q).depth a.val =
      (parallelDegreeMask q).circuit.eval (polynomialPrefixBits (p.map (Int.castRingHom
        (Word q)))) a at e₁
  change (pairDegreeMaskSchedule q).contents input (pairDegreeMaskSchedule q).depth
      ((parallelDegreeMask q).width + b.val) =
      (parallelDegreeMask q).circuit.eval (polynomialPrefixBits (r.map (Int.castRingHom
        (Word q)))) b at e₂
  rw [e₁, e₂, parallelIntegerDegreeMask_eval hp (signedWordFits_of_abs_le hw hpBits) ha,
    parallelIntegerDegreeMask_eval hr (signedWordFits_of_abs_le hw hrBits) hb]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h => he.trans (by rw [h.1, h.2]), ?_⟩
  let ap : Fin (2 ^ q) := ⟨p.natDegree, ha⟩
  let br : Fin (2 ^ q) := ⟨r.natDegree, hb⟩
  intro h
  have hh : j'.val = ap.val * 2 ^ q + br.val := h
  exact ⟨hl.symm.trans (hh ▸ block_address_div ap br), hn.symm.trans (hh ▸ block_address_mod ap br)⟩

/-- The common-factor schedule returns the exact unreduced integer polynomial on nonzero inputs. -/
theorem integerGcdSchedule_eval {q size bits : ℕ}
    (hq : 0 < q) (hsize : size + 1 ≤ 2 ^ q)
    (hfit : remainderDeterminantBits size bits + 1 < 2 ^ q)
    (hw : bits + 1 < 2 ^ q) {p r : ℤ[X]} (hp : p ≠ 0) (hr : r ≠ 0)
    (hs : p.natDegree + r.natDegree ≤ size)
    (hpBits : ∀ j, |p.coeff j| ≤ (2 : ℤ) ^ bits) (hrBits : ∀ j, |r.coeff j| ≤ (2 : ℤ) ^ bits)
    (k bit : Fin (2 ^ q)) :
    let S := integerGcdSchedule q size
    S.circuit.eval (remainderPairBits p r) (polynomialPrefixAddress k bit) =
      modularBit ((integerGcdPair p r size).coeff k.val : Word q) bit := by
  intro S
  let n := 2 ^ q
  let G := gcdDegreePairJoinedFrame q size
  let E := gcdDegreePairBank q size
  let C := gcdDegreePairArm q size 0
  let input := remainderPairBits (q := q) p r
  have ha : p.natDegree < n := by change size + 1 ≤ n at hsize; omega
  have hb : r.natDegree < n := by change size + 1 ≤ n at hsize; omega
  let ap : Fin n := ⟨p.natDegree, ha⟩
  let br : Fin n := ⟨r.natDegree, hb⟩
  let chosen : Fin (2 ^ (q + q)) := ⟨ap.val * n + br.val,
    (pow_add 2 q q).symm ▸ block_address_lt ap br⟩
  have hpl : |p.leadingCoeff| ≤ (2 : ℤ) ^ bits := p.coeff_natDegree ▸ hpBits p.natDegree
  have hrl : |r.leadingCoeff| ≤ (2 : ℤ) ^ bits := r.coeff_natDegree ▸ hrBits r.natDegree
  have hm (j : Fin (2 ^ (q + q))) : G.contents input G.depth j.val = true ↔ j = chosen :=
    (gcdDegreePairJoinedFrame_oneHot hp hr ha hb hw hpl hrl j).trans
      (show j.val = chosen.val ↔ j = chosen from Fin.ext_iff.symm)
  let i := polynomialPrefixAddress k bit
  let j := i.castLE C.resultCount_le
  let ix : Fin E.width := ⟨chosen.val * C.width + j.val,
    (block_address_lt chosen j).trans_le (le_max_right _ _)⟩
  have run := maskedBankGather_single (source := G) input id
    (fun slot (w : ℕ) => 2 ^ (q + q) + (slot * C.width + w)) chosen hm i
  change S.contents input S.depth i.val = _ at run
  rw [S.eval_eq_contents input i, run]
  change G.contents input G.depth (2 ^ (q + q) + ix.val) = _
  rw [gcdDegreePairJoinedFrame_keep input ix, gcdDegreePairBank_read input chosen j]
  have h₁ : chosen.val / n = p.natDegree := block_address_div ap br
  have h₂ : chosen.val % n = r.natDegree := block_address_mod ap br
  let A := integerGcdFixedDegrees q size p.natDegree r.natDegree
  change (integerGcdFixedDegrees q size (chosen.val / n) (chosen.val % n)).contents input
    (integerGcdFixedDegrees q size (chosen.val / n) (chosen.val % n)).depth i.val = _
  rw [h₁, h₂, ← A.eval_eq_contents input i, integerGcdPair, ite_eq_right hp]
  exact integerGcdFixedDegrees_eval hq hsize hfit hp hr hs hpBits hrBits k bit

end RelativizedClasses
