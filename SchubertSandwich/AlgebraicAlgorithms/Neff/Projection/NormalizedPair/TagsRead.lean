import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.NormalizedPair.Tags
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.NormalizedPair.DegreeFacts

/-! # Read the normalized projection body and its two exact degree words -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The exact body and degree words of one prepared coordinate polynomial. -/
structure NeffNormalizedCoordinateReads (p : Polynomial ℤ) (q : ℕ) (read : ℕ → Bool) : Prop where
  degree : NeffProjectionObservedDegrees q (neffNormalizedCoordinatePorts q) read p.natDegree
    (neffProjectionFactor p).natDegree
  numerator : ∀ i : Fin (2 ^ q * 2 ^ q),
    read i.val = polynomialPrefixBits ((neffProjectionSplitNumerator p).map (Int.castRingHom
      (Word q))) i
  denominator : ∀ bit : Fin (2 ^ q), read (2 ^ q * 2 ^ q + bit.val) =
    modularBit (p.leadingCoeff.natAbs : Word q) bit

private theorem coordinateTags_contents (source : LayerSchedule) (q rawDegree : ℕ)
    (input : Fin source.literalCount → Bool) (i : Fin (neffNormalizedCoordinatePayload q)) :
    let S := neffNormalizedCoordinateTags source q rawDegree
    let G := parallelDegreeSchedule q
    let body := neffNormalizedCoordinateBody q
    let B := body + 2 ^ q
    S.contents input S.depth i.val =
      if i.val < body then source.contents input source.depth i.val
      else if i.val < B then rawDegree.testBit (i.val - body)
      else if i.val - B < q then
        G.contents (fun j => source.contents input source.depth j.val) G.depth (i.val - B)
      else false := by
  intro S G body B
  let A := source.routeInto (G.carryAlong body) (G.carryRoute .copy .copy)
  let route := neffNormalizedTagRoute q rawDegree G.width
  have hA := LayerSchedule.routeCarryAlong_contents source G body .copy .copy input
  have hOut := congrFun (LayerSchedule.routeInto_contents A (bitSource
    (neffNormalizedCoordinatePayload q))
    route input) i.val
  change S.contents input S.depth i.val = _ at hOut
  rw [hOut, bitSource_contents (i := i)]
  change (neffNormalizedTagRoute q rawDegree G.width i.val).eval (A.contents input A.depth) = _
  unfold neffNormalizedTagRoute
  dsimp only
  by_cases hBody : i.val < body
  · rw [ite_eq_left hBody, ite_eq_left hBody, AddressedGate.eval]
    have h := congrFun hA (G.width + i.val)
    exact h.trans (G.carryAlong_retained _ _ le_rfl ⟨i.val, hBody⟩)
  · rw [ite_eq_right hBody, ite_eq_right hBody]
    by_cases hRaw : i.val < B
    · rw [ite_eq_left hRaw, ite_eq_left hRaw, AddressedGate.eval]
    · rw [ite_eq_right hRaw, ite_eq_right hRaw]
      by_cases hFactor : i.val - B < q
      · rw [ite_eq_left hFactor, ite_eq_left hFactor, AddressedGate.eval]
        have hBound : i.val - B < G.width := hFactor.trans_le G.resultCount_le
        exact (congrFun hA (i.val - B)).trans (G.carryAlong_core _ _ hBound)
      · rw [ite_eq_right hFactor, ite_eq_right hFactor, AddressedGate.eval]

private theorem coordinateTags_degree {q : ℕ} {g : Polynomial ℤ} (hG : g ≠ 0)
    (hFit : signedWordFits (2 ^ q) g.leadingCoeff) (hd : g.natDegree < 2 ^ q) (bit : Fin q) :
    (parallelDegreeSchedule q).circuit.eval (polynomialPrefixBits (g.map (Int.castRingHom
      (Word q)))) bit =
      g.natDegree.testBit bit.val := by
  let P := g.map (Int.castRingHom (Word q))
  have hDegree : P.natDegree = g.natDegree := natDegree_map_word_eq hG hFit
  have hP : P ≠ 0 := by
    intro hZero
    have h := congrArg (fun R : Polynomial (Word q) => R.coeff g.natDegree) hZero
    simp only [P, coeff_map, coeff_natDegree, Int.coe_castRingHom, coeff_zero] at h
    exact (leadingCoeff_ne_zero.mpr hG) ((intCast_word_eq_zero (Nat.two_pow_pos q) hFit).mp h)
  exact (parallelDegreeSchedule_eval P hP (hDegree.symm ▸ hd) bit).trans (by rw [hDegree])

/-- The tag frame has the exact raw and squarefree degrees while preserving all normalized
coefficients. -/
theorem neffNormalizedCoordinateTags_reads {source : LayerSchedule} {q bits : ℕ} {p : Polynomial ℤ}
    (hp : p ≠ 0) (hDeg : p.natDegree < 2 ^ q) (hBits : bits + 1 < 2 ^ q)
    (hCoeff : ∀ i, |(p.coeff i : ℝ)| ≤ (2 : ℝ) ^ bits) (input : Fin source.literalCount → Bool)
    (hNum : ∀ i : Fin (2 ^ q * 2 ^ q), source.contents input source.depth i.val =
      polynomialPrefixBits ((neffProjectionSplitNumerator p).map (Int.castRingHom (Word q))) i)
    (hDen : ∀ bit : Fin (2 ^ q), source.contents input source.depth (2 ^ q * 2 ^ q + bit.val) =
      modularBit (p.leadingCoeff.natAbs : Word q) bit) :
    let S := neffNormalizedCoordinateTags source q p.natDegree
    NeffNormalizedCoordinateReads p q (S.contents input S.depth) := by
  intro S
  let n := 2 ^ q
  let w := n * n
  let body := neffNormalizedCoordinateBody q
  let B := body + n
  let G := parallelDegreeSchedule q
  let g := neffProjectionSplitNumerator p
  have dims := neffNormalizedNumerator_degree_lead hp bits hCoeff
  have hg : g ≠ 0 := dims.1
  have hd : g.natDegree = (neffProjectionFactor p).natDegree := dims.2.1
  have hgd : g.natDegree < n := by
    rw [hd]
    exact (neffNormalizedFactor_degree_le hp).trans_lt hDeg
  have fit : signedWordFits n g.leadingCoeff := by
    have h : |p.leadingCoeff| ≤ (2 : ℤ) ^ bits := by
      rw [← coeff_natDegree]
      exact_mod_cast hCoeff p.natDegree
    rw [dims.2.2, Int.natCast_natAbs]
    exact signedWordFits_of_abs_le hBits (by simpa only [abs_abs] using h)
  have hArgs : (fun j : Fin w => source.contents input source.depth j.val) =
      polynomialPrefixBits (g.map (Int.castRingHom (Word q))) := funext hNum
  have out := coordinateTags_contents source q p.natDegree input
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro bit
    let i : Fin (neffNormalizedCoordinatePayload q) := ⟨body + bit.val, by
      have h := bit.isLt
      change w + n + bit.val < w + 3 * n
      omega⟩
    change S.contents input S.depth i.val = _
    refine (out i).trans ?_
    rw [ite_eq_right (show ¬ i.val < body by exact not_lt_of_ge (Nat.le_add_right _ _)),
      ite_eq_left (show i.val < B by exact Nat.add_lt_add_left bit.isLt _)]
    change p.natDegree.testBit (body + bit.val - body) = _
    rw [Nat.add_sub_cancel_left]
  · intro bit
    let i : Fin (neffNormalizedCoordinatePayload q) := ⟨B + bit.val, by
      have h := bit.isLt
      change w + n + n + bit.val < w + 3 * n
      omega⟩
    have hBase : (neffNormalizedCoordinatePorts q).normalized = B := by
      change w + 2 * n = w + n + n
      omega
    rw [hBase]
    change S.contents input S.depth i.val = _
    refine (out i).trans ?_
    have hB : B ≤ i.val := Nat.le_add_right _ _
    have hBody : body ≤ i.val := (Nat.le_add_right _ _).trans hB
    have hbit : i.val - B = bit.val := Nat.add_sub_cancel_left _ _
    rw [ite_eq_right (not_lt_of_ge hBody), ite_eq_right (not_lt_of_ge hB), hbit, ← hd]
    by_cases h : bit.val < q
    · let j : Fin q := ⟨bit.val, h⟩
      rw [ite_eq_left h]
      change G.contents (fun k : Fin w => source.contents input source.depth k.val) G.depth
        j.val = _
      rw [hArgs, ← G.eval_eq_contents _ j]
      exact coordinateTags_degree hg fit hgd j
    · rw [ite_eq_right h]
      have hHigh : g.natDegree < 2 ^ bit.val :=
        hgd.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))
      exact (Nat.testBit_lt_two_pow hHigh).symm
  · intro bit
    let i := bit.castLE (show w ≤ neffNormalizedCoordinatePayload q from Nat.le_add_right _ _)
    have hi : i.val < body := bit.isLt.trans_le (Nat.le_add_right _ _)
    exact (out i).trans ((ite_eq_left hi).trans (hNum bit))
  · intro bit
    let i : Fin (neffNormalizedCoordinatePayload q) := ⟨w + bit.val,
      (Nat.add_lt_add_left bit.isLt w).trans_le (by change w + n ≤ w + 3 * n; omega)⟩
    have hi : i.val < body := Nat.add_lt_add_left bit.isLt _
    exact (out i).trans ((ite_eq_left hi).trans (hDen bit))

end RelativizedClasses
