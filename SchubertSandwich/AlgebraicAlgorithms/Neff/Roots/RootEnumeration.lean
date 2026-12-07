import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Splitting.ComplexClearance
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.FieldTheory.Separable

/-! # Finite complex root enumeration for the node polynomials -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial ComplexConjugate BigOperators

/-- Enumerate the multiset of complex roots with its intrinsic degree. -/
noncomputable def complexRootEnumeration (p : ℂ[X]) : Fin p.natDegree → ℂ :=
  let roots := p.roots.toList
  let h : roots.length = p.natDegree := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]
  fun i => roots.get (Fin.cast h.symm i)

/-- The enumeration records multiplicities. -/
theorem complexRootEnumeration_multiset (p : ℂ[X]) :
    (List.ofFn (complexRootEnumeration p) : Multiset ℂ) = p.roots := by
  let roots := p.roots.toList
  have h : roots.length = p.natDegree := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]
  have hlist : List.ofFn (complexRootEnumeration p) = roots := by
    change List.ofFn (fun i => roots.get (Fin.cast h.symm i)) = roots
    exact (List.ofFn_congr h roots.get).symm.trans (List.ofFn_get roots)
  rw [hlist, Multiset.coe_toList]

/-- A complex polynomial factors over the enumerated roots. -/
theorem complexRootEnumeration_factor_general (p : ℂ[X]) :
    p = C p.leadingCoeff *
      (Finset.univ : Finset (Fin p.natDegree)).prod (fun i => X - C (complexRootEnumeration
        p i)) := by
  rw [← List.prod_ofFn]
  have h := complexRootEnumeration_multiset p
  nth_rewrite 1 [(IsAlgClosed.splits p).eq_prod_roots]
  rw [← h, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]
  rfl

/-- A monic complex polynomial is the product of the indexed linear factors. -/
theorem complexRootEnumeration_factor {p : ℂ[X]} (hp : p.Monic) :
    p = (Finset.univ : Finset (Fin p.natDegree)).prod (fun i => X - C (complexRootEnumeration
      p i)) := by
  simpa only [hp.leadingCoeff, map_one, one_mul] using complexRootEnumeration_factor_general p

/-- Every entry of the nonzero polynomial's enumeration is a root. -/
theorem complexRootEnumeration_isRoot {p : ℂ[X]} (hp : p ≠ 0) (i : Fin p.natDegree) :
    p.IsRoot (complexRootEnumeration p i) := by
  apply (mem_roots hp).mp
  rw [← complexRootEnumeration_multiset]
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- Each root of a nonzero complex polynomial has an index. -/
theorem exists_complexRootEnumeration_eq {p : ℂ[X]} (hp : p ≠ 0) {z : ℂ} (hz : p.IsRoot z) :
    ∃ i, complexRootEnumeration p i = z := by
  have hm := (mem_roots hp).mpr hz
  rw [← complexRootEnumeration_multiset] at hm
  exact List.mem_ofFn.mp hm

/-- Separable input enumerates the roots without repetition. -/
theorem complexRootEnumeration_injective {p : ℂ[X]} (hp : p.Separable) :
    Function.Injective (complexRootEnumeration p) := by
  classical
  have h := nodup_roots hp
  rw [← complexRootEnumeration_multiset] at h
  exact List.nodup_ofFn.mp h

/-- Complex roots of a real polynomial can be indexed compatibly with conjugation. -/
theorem complexRootEnumeration_reflection {p : ℝ[X]} (hp : p ≠ 0) :
    let q := p.map Complex.ofRealHom
    ∃ f : Fin q.natDegree → Fin q.natDegree,
      ∀ i, complexRootEnumeration q (f i) = conj (complexRootEnumeration q i) := by
  classical
  let q := p.map Complex.ofRealHom
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
  have he (i : Fin q.natDegree) :
      ∃ j, complexRootEnumeration q j = conj (complexRootEnumeration q i) := by
    apply exists_complexRootEnumeration_eq hq
    change (p.map Complex.ofRealHom).eval (conj (complexRootEnumeration q i)) = 0
    rw [eval_realPolynomial_conj]
    have h : q.eval (complexRootEnumeration q i) = 0 := complexRootEnumeration_isRoot hq i
    rw [h, map_zero]
  choose f hf using he
  exact ⟨f, hf⟩

end PolynomialSystems
