import SchubertSandwich.PolynomialSystems.Roadmaps.FirstCoordinateParameter
import SchubertSandwich.PolynomialSystems.Roadmaps.SamplingPolarRelations

/-! # Polar systems over a varying first-coordinate fiber -/

namespace PolynomialSystems

open MvPolynomial Finset

variable {K : Type*} [Field K] {k : ℕ}

/-- After fixing the normalized deformation parameter, the only
varying coefficients come from the first coordinate of the old set. -/
noncomputable def parameterizedPolarLower (p : MvPolynomial (Fin (k + 2)) K) (b M coefficient : K) :
    MvPolynomial (Fin (k + 1)) (Polynomial K) :=
  C (Polynomial.C b) * (∑ i : Fin k, X i.succ ^ 2) - C (Polynomial.C M) +
    C (Polynomial.C coefficient) * firstCoordinateAsParameter p

/-- The lower part of a fiber polar system has coordinate degree
bounded by the larger of two and the old polynomial's degree. -/
theorem totalDegree_parameterizedPolarLower_le (p : MvPolynomial (Fin (k + 2)) K)
    (b M coefficient : K) :
    (parameterizedPolarLower p b M coefficient).totalDegree ≤ max 2 p.totalDegree := by
  have hquad : (∑ i : Fin k, X i.succ ^ 2 : MvPolynomial (Fin (k + 1)) (Polynomial K)).totalDegree ≤
    2 := by
    apply totalDegree_finsetSum_le
    intro i _
    simp
  have hb : (C (Polynomial.C b) *
      (∑ i : Fin k, X i.succ ^ 2 : MvPolynomial (Fin (k + 1)) (Polynomial K))).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hquad)
  have hscaled : (C (Polynomial.C coefficient) * firstCoordinateAsParameter p).totalDegree ≤
    p.totalDegree :=
    (totalDegree_mul _ _).trans (by
      simpa only [totalDegree_C, zero_add] using totalDegree_firstParameter_le p)
  refine (totalDegree_add _ _).trans (max_le ?_ (hscaled.trans (le_max_right _ _)))
  exact (totalDegree_sub _ _).trans (max_le (hb.trans (le_max_left _ _))
    (by simp only [totalDegree_C, Nat.zero_le]))

/-- The degree in the varying first coordinate is bounded by the
total degree of the original polynomial. -/
theorem parameterizedPolarLower_coeffDegreeBound (p : MvPolynomial (Fin (k + 2)) K)
    (b M coefficient : K) : HasCoefficientDegreeBound (parameterizedPolarLower p b M coefficient)
      p.totalDegree := by
  have hquad : HasCoefficientDegreeBound
      (∑ i : Fin k, X i.succ ^ 2 : MvPolynomial (Fin (k + 1)) (Polynomial K)) 0 :=
    HasCoefficientDegreeBound.sum _ _ fun i _ => by
      simpa using (HasCoefficientDegreeBound.X i.succ).pow 2
  have hc (c : K) : HasCoefficientDegreeBound
      (C (Polynomial.C c) : MvPolynomial (Fin (k + 1)) (Polynomial K)) 0 :=
    HasCoefficientDegreeBound.C _ (by simp)
  have h₁ := ((hc b).mul hquad).sub (hc M)
  have h₂ := (hc coefficient).mul (firstParameter_coeffDegreeBound p)
  simpa only [parameterizedPolarLower, Nat.zero_add, max_self, max_eq_right (Nat.zero_le _)]
    using h₁.add h₂

/-- The equation and polar derivatives over a varying coordinate
are one polynomial family. -/
noncomputable def parameterizedPolarRows (p : MvPolynomial (Fin (k + 2)) K) (a b M coefficient : K)
    (d : ℕ) : Fin (k + 1) → MvPolynomial (Fin (k + 1)) (Polynomial K) :=
  let G := C (Polynomial.C a) * (∑ i : Fin (k + 1), X i ^ d) + parameterizedPolarLower p b M
    coefficient
  Fin.cons G (fun i => pderiv i.succ G)

/-- Specializing the fiber parameter gives the normalized polar
pencil in the remaining coordinates. -/
theorem map_parameterizedPolarRows_eq
    {E : Type*} [Field E] (f : K →+* E) (t : E)
    (p : MvPolynomial (Fin (k + 2)) K) (a b M coefficient : K) (d : ℕ) (i : Fin (k + 1)) :
    let g := Polynomial.eval₂RingHom f t
    let P := MvPolynomial.map g (firstCoordinateAsParameter p)
    MvPolynomial.map g (parameterizedPolarRows p a b M coefficient d i) =
      MvPolynomial.map (Polynomial.evalRingHom (f coefficient)) (polarPencilRows P (f a) (f b)
        (f M) d i) := by
  dsimp only
  let g := Polynomial.eval₂RingHom f t
  let P := MvPolynomial.map g (firstCoordinateAsParameter p)
  let s := Polynomial.evalRingHom (f coefficient)
  let G : MvPolynomial (Fin (k + 1)) (Polynomial K) :=
    C (Polynomial.C a) * (∑ i : Fin (k + 1), X i ^ d) + parameterizedPolarLower p b M coefficient
  have hg (c : K) : g (Polynomial.C c) = f c := Polynomial.eval₂_C _ _
  have hs (c : E) : s (Polynomial.C c) = c := Polynomial.eval_C
  have hsc : s.comp Polynomial.C = RingHom.id E := by ext c; exact hs c
  have hS : MvPolynomial.map s (MvPolynomial.map Polynomial.C P) = P := by rw [MvPolynomial.map_map,
    hsc, map_id]
  have he : MvPolynomial.map g G = MvPolynomial.map s (polarPencil P (f a) (f b) (f M) d) := by
    simp only [G, parameterizedPolarLower, polarPencil, polarPencilLower, map_add, map_sub,
      map_mul, map_sum, map_pow, map_C, map_X, hg, hs, hS, show s Polynomial.X =
        f coefficient from Polynomial.eval_X]
    rfl
  refine Fin.cases he (fun j => ?_) i
  change MvPolynomial.map g (pderiv j.succ G) =
    MvPolynomial.map s (pderiv j.succ (polarPencil P (f a) (f b) (f M) d))
  rw [← pderiv_map, ← pderiv_map, he]

/-- Extending the coefficients of a pencil and then evaluating its
parameter agrees with evaluating the original pencil by the
corresponding coefficient homomorphism. -/
theorem map_polarPencilRows_base_change {E : Type*} [Field E] (f : K →+* E) (t : E)
    (p : MvPolynomial (Fin (k + 1)) K) (a b M : K) (d : ℕ) (i : Fin (k + 1)) :
    MvPolynomial.map (Polynomial.eval₂RingHom f t) (polarPencilRows p a b M d i) =
      MvPolynomial.map (Polynomial.evalRingHom t)
        (polarPencilRows (MvPolynomial.map f p) (f a) (f b) (f M) d i) := by
  let g := Polynomial.eval₂RingHom f t
  let h := Polynomial.evalRingHom t
  have hf : g.comp Polynomial.C = f := Polynomial.eval₂RingHom_comp_C f t
  have hh : h.comp Polynomial.C = RingHom.id E := by
    apply RingHom.ext
    intro c
    exact Polynomial.eval_C
  have he : MvPolynomial.map g (polarPencil p a b M d) =
      MvPolynomial.map h (polarPencil (MvPolynomial.map f p) (f a) (f b) (f M) d) := by
    simp only [polarPencil, polarPencilLower, map_add, map_sub, map_mul, map_sum, map_pow,
      map_X, map_C,
      show ∀ c : K, g (Polynomial.C c) = f c from fun c => Polynomial.eval₂_C f t,
      show ∀ c : E, h (Polynomial.C c) = c from fun _ => Polynomial.eval_C,
      show g Polynomial.X = t from Polynomial.eval₂_X f t, show h Polynomial.X =
        t from Polynomial.eval_X,
      MvPolynomial.map_map, hf]
    rw [← RingHom.comp_assoc, hh, RingHom.id_comp]
  refine Fin.cases he (fun j => ?_) i
  change MvPolynomial.map g (pderiv j.succ (polarPencil p a b M d)) =
    MvPolynomial.map h (pderiv j.succ (polarPencil (MvPolynomial.map f p) (f a) (f b) (f M) d))
  rw [← pderiv_map, ← pderiv_map, he]

end PolynomialSystems
