import SchubertSandwich.PolynomialSystems.Elimination.OrderedSturmSquarefree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable

/-! # Distinct root counts from the derivative gcd degree -/

namespace PolynomialSystems

open Polynomial

/-- The distinct complex root count of a nonzero real polynomial is its degree
less the degree of its gcd with the derivative. -/
theorem card_complex_roots_eq_degree_sub_gcd {p : Polynomial ℝ} (hp : p ≠ 0) :
    (p.map Complex.ofRealHom).roots.toFinset.card =
      p.natDegree - (EuclideanDomain.gcd p p.derivative).natDegree := by
  classical
  let f := Complex.ofRealHom
  let P := p.map f
  let g := EuclideanDomain.gcd p p.derivative
  let q := squarefreeQueryPolynomial p
  let Q := q.map f
  have hp' : P ≠ 0 := Polynomial.map_ne_zero hp
  have hg : g ≠ 0 := fun h => hp (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
  have hq : q ≠ 0 := squarefreeQueryPolynomial_ne_zero hp
  have hQ : Q ≠ 0 := Polynomial.map_ne_zero hq
  have hmul : g * q = p := EuclideanDomain.mul_div_cancel' hg (EuclideanDomain.gcd_dvd_left _ _)
  have hDeg : q.natDegree = p.natDegree - g.natDegree := by
    rw [← hmul, natDegree_mul hg hq, Nat.add_sub_cancel_left]
  have hEq : Q = squarefreeQueryPolynomial P := by
    rw [show Q = (squarefreeQueryPolynomial p).map f from rfl, squarefreeQueryPolynomial,
      squarefreeQueryPolynomial, Polynomial.map_div, ← gcd_map, derivative_map]
  have hRoots : P.roots.toFinset = Q.roots.toFinset := by
    ext z
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset, mem_roots hp', mem_roots hQ,
      hEq, isRoot_squarefreeQueryPolynomial_iff hp']
  have hSep : Q.Separable := (separable_squarefreeQueryPolynomial hp).map
  change P.roots.toFinset.card = _
  rw [hRoots, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hSep),
    IsAlgClosed.card_roots_eq_natDegree]
  rw [show Q = q.map f from rfl, natDegree_map_eq_of_injective f.injective, hDeg]

end PolynomialSystems
