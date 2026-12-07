import SchubertSandwich.Paper.ConditionalDecoder.EndpointApproximation
import SchubertSandwich.AlgebraicAlgorithms.Neff.RealRoots.Statement

/-! # Selecting the approximant to the left endpoint in Neff's real-root list -/

namespace Sandwich

open PolynomialSystems RelativizedClasses Set

/-- Changing a dependent width or precision field along an equality preserves the chosen
numerator at the same root index. -/
theorem endpointRootNumerator_congr {p : Polynomial ℤ} (nonzero : p ≠ 0)
    {width width' precision precision' : ℕ}
    (fit : ∀ i, integerMagnitudeWidth (p.coeff i) ≤ width)
    (fit' : ∀ i, integerMagnitudeWidth (p.coeff i) ≤ width')
    (root : Fin p.natDegree) (hw : width = width') (hp : precision = precision') :
    ((endpointRootData p nonzero width precision fit).neffRealNumerators root).1 =
      ((endpointRootData p nonzero width' precision' fit').neffRealNumerators root).1 := by
  subst width'
  subst precision'
  rfl

/-- A real root of an integer polynomial is approximated within `2 ^ (-precision)` by the entry of
Neff's real-root list at some index below the degree. -/
theorem endpointRealRoot_approximation {p : Polynomial ℤ} (hp : p ≠ 0) (w precision : ℕ)
    (hw : ∀ i, integerMagnitudeWidth (p.coeff i) ≤ w) {e : ℝ}
    (he : p.eval₂ (Int.castRingHom ℝ) e = 0) :
    let data := endpointRootData p hp w precision hw
    ∃ i : Fin data.degree,
      |((data.neffRealNumerators i).1 : ℝ) / (2 : ℝ) ^ (precision + 2) - e| ≤
        1 / (2 : ℝ) ^ precision := by
  intro data
  have hpoly := endpointRootData_polynomial p hp w precision hw
  have heval : data.polynomial.IsRoot (e : ℂ) := by
    change data.polynomial.eval (e : ℂ) = 0
    rw [hpoly, Polynomial.eval_map]
    have h := congrArg Complex.ofReal he
    change Complex.ofRealHom (p.eval₂ (Int.castRingHom ℝ) e) = Complex.ofRealHom 0 at h
    rw [Polynomial.hom_eval₂, map_zero] at h
    rw [show Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from
      RingHom.ext_int _ _] at h
    exact h
  obtain ⟨_, ⟨roots, _, hiff, herror⟩, _, _⟩ := data.neffRealNumerators_spec
  obtain ⟨i, hi, hroot⟩ := (hiff e).mp heval
  refine ⟨i, ?_⟩
  have h := herror i hi
  rw [hroot] at h
  exact h

/-- Select a polynomial in the elimination output and an index in Neff's real-root list.
The polynomial and root indices are independent of the later bit request. -/
theorem conditionalEndpointRoot (b d L : ℕ) (output : RealQEOutput) {exponent width : ℕ}
    (bounds : RenegarOutputBounds output (2 ^ exponent) width)
    {J : Set ℝ} (represents : ∀ x, output.holds x ↔ x ∈ J)
    {y a c : ℝ} (ordered : a ≤ c) (component : connectedComponentIn J y = Icc a c) :
    ∃ i : Fin output.flatten.length, i.val.size ≤ exponent ∧
      let p := (output.flatten.get i).polynomial
      ∃ (nonzero : p ≠ 0)
        (fits : ∀ j, integerMagnitudeWidth (p.coeff j) ≤ (width + 1) * 2 ^ exponent),
        let μ := b * d * L + 6
        let data := endpointRootData p nonzero ((width + 1) * 2 ^ exponent) μ fits
        ∃ r : Fin data.degree, r.val.size ≤ exponent ∧
          let e := (data.neffRealNumerators r).1
          |(e : ℝ) / (2 : ℝ) ^ (μ + 2) - sInf (connectedComponentIn J y)| ≤
            1 / (2 : ℝ) ^ (b * d * L + 5) := by
  have hset : {x | output.holds x} = J := Set.ext represents
  obtain ⟨atom, hAtom, nonzero, root⟩ := targetEndpoint_root output ordered (hset.symm ▸ component)
  obtain ⟨i, hget⟩ := List.mem_iff_get.mp hAtom
  subst atom
  let p := (output.flatten.get i).polynomial
  have hi : i.val.size ≤ exponent := Nat.size_le.mpr (i.isLt.trans_le bounds.2.1)
  obtain ⟨degree, widthBound⟩ := bounds.2.2 _ hAtom
  let μ := b * d * L + 6
  obtain ⟨r, error⟩ := endpointRealRoot_approximation nonzero _ μ widthBound root
  have hr : r.val.size ≤ exponent := Nat.size_le.mpr (r.isLt.trans_le degree)
  refine ⟨i, hi, nonzero, widthBound, r, hr, ?_⟩
  dsimp only
  rw [component, csInf_Icc ordered]
  refine error.trans (one_div_le_one_div_of_le (by positivity) ?_)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Sandwich
