import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Pivots
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Fractions
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.PrefixSigns

/-! # Local signed leading-coefficient tests at tagged Sturm degrees -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial BigOperators

namespace SymbolicSturmRow

variable {R : Type*} [CommRing R]

/-- A local multiplier is a single coefficient of the signed remainder of the two
normalized rows. Multiplication by the denominator gives its polynomial sign test. -/
noncomputable def localLeadingTest (a b : SymbolicSturmRow R) (m n : ℕ)
    (degrees : List ℕ) (i : ℕ) : R :=
  let u := degrees.getD i 0
  let v := degrees.getD (i + 1) 0
  let w := degrees.getD (i + 2) 0
  let left := a.normalizedAt b m n u
  let right := a.normalizedAt b m n v
  (left.neg.remainder right u v).coefficientSign w

private theorem leadingRow_at (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    (hp : a.specialize f ≠ 0) (hq : b.specialize f ≠ 0)
    (hdeg : (b.specialize f).natDegree < (a.specialize f).natDegree)
    (hcop : IsCoprime (a.specialize f) (b.specialize f))
    (i : ℕ) (hi : i < (sturmSeq (a.specialize f) (b.specialize f)).length) :
    let p := a.specialize f
    let q := b.specialize f
    let degrees := sturmDegreeList p q
    let r := (sturmSeq p q).getD i 0
    let j := degrees.getD i 0
    let A := a.normalizedAt b p.natDegree q.natDegree j
    r ∈ sturmSeq p q ∧ r.natDegree = j ∧ f A.denominator ≠ 0 ∧ A.specialize f = normalize r := by
  intro p q degrees r j A
  change i < (sturmSeq p q).length at hi
  have hr : r ∈ sturmSeq p q := by
    change (sturmSeq p q).getD i 0 ∈ sturmSeq p q
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  have hdegrees : degrees = (sturmSeq p q).map Polynomial.natDegree :=
    sturmDegreeList_eq hp hq hdeg hcop
  have hD : i < degrees.length := by rw [hdegrees, List.length_map]; exact hi
  have hj : r.natDegree = j := by
    change ((sturmSeq p q).getD i 0).natDegree = degrees.getD i 0
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hD]
    simp only [hdegrees, List.getElem_map]
  have hflag : f (a.pivotTest b p.natDegree q.natDegree j) ≠ 0 :=
    (pivotTest_spec f a b j ha hb).mpr ((sturmDegreeMask_spec hp hq hdeg hcop j).mpr ⟨r, hr, hj⟩)
  obtain ⟨hAZ, hA⟩ := specialize_normalizedAt f a b j ha hb hp hflag
  change A.specialize f = (if j = p.natDegree then normalize p else remainderMonicPolynomial
    p q j) at hA
  refine ⟨hr, hj, hAZ, ?_⟩
  by_cases htop : j = p.natDegree
  · have hRP := sturmSeq_eq_head_of_degree_eq hp hq hdeg hr (hj.trans htop)
    rw [hRP]
    simpa only [htop, ite_true] using hA
  have hrj : r.natDegree ≤ q.natDegree :=
    (sturmSeq_degree_eq_or_le hp hq hr).resolve_left (fun he => htop (hj.symm.trans he))
  have he := remainderMonicPolynomial_eq_normalize hq hdeg hcop hr hrj
  rw [ite_eq_right htop, ← hj, he] at hA
  exact hA

private theorem sturmTripleAt (p q : ℝ[X]) (i : ℕ) (hi : i + 2 < (sturmSeq p q).length) :
    (sturmSeq p q).getD (i + 2) 0 =
      (-((sturmSeq p q).getD i 0)) % (sturmSeq p q).getD (i + 1) 0 := by
  let l := sturmSeq p q
  change i + 2 < l.length at hi
  have h0 : i < l.length := by omega
  have h1 : i + 1 < l.length := by omega
  have h2 : i + 2 < l.length := hi
  have hsplit : l = l.take i ++ (l[i] :: l[i + 1] :: l[i + 2] :: l.drop (i + 3)) := by
    have e := (l.take_append_drop i).symm
    rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1,
      List.drop_eq_getElem_cons h2] at e
    exact e
  simpa only [l, List.getD_eq_getElem _ _ h0, List.getD_eq_getElem _ _ h1,
    List.getD_eq_getElem _ _ h2] using
    (sturmSeq_triple_eq_remainder (l.take i) (l.drop (i + 3)) l[i] l[i + 1] l[i + 2] hsplit)

/-- The local polynomial test gives the exact sign factor used in the two
parity prefix products. -/
theorem localLeadingTest_spec (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    (hp : a.specialize f ≠ 0) (hq : b.specialize f ≠ 0)
    (hdeg : (b.specialize f).natDegree < (a.specialize f).natDegree)
    (hcop : IsCoprime (a.specialize f) (b.specialize f))
    (i : ℕ) (hi : i + 2 < (sturmSeq (a.specialize f) (b.specialize f)).length) :
    let p := a.specialize f
    let q := b.specialize f
    let rows := (sturmSeq p q).map normalize
    SignType.sign (f (a.localLeadingTest b p.natDegree q.natDegree (sturmDegreeList p q) i)) =
      SignType.sign ((-(rows.getD i 0) % rows.getD (i + 1) 0).leadingCoeff) := by
  intro p q rows
  let l := sturmSeq p q
  let degrees := sturmDegreeList p q
  let u := degrees.getD i 0
  let v := degrees.getD (i + 1) 0
  let w := degrees.getD (i + 2) 0
  let left := a.normalizedAt b p.natDegree q.natDegree u
  let right := a.normalizedAt b p.natDegree q.natDegree v
  let x := l.getD i 0
  let y := l.getD (i + 1) 0
  let z := l.getD (i + 2) 0
  let ans := left.neg.remainder right u v
  change i + 2 < l.length at hi
  have hi₀ : i < l.length := by omega
  have hi₁ : i + 1 < l.length := by omega
  obtain ⟨hx, hU, hL, hleft⟩ := leadingRow_at f a b ha hb hp hq hdeg hcop i hi₀
  obtain ⟨hy, hV, hR, hright⟩ := leadingRow_at f a b ha hb hp hq hdeg hcop (i + 1) hi₁
  obtain ⟨_, hW, _, _⟩ := leadingRow_at f a b ha hb hp hq hdeg hcop (i + 2) hi
  change x ∈ l at hx
  change y ∈ l at hy
  change x.natDegree = u at hU
  change y.natDegree = v at hV
  change z.natDegree = w at hW
  change f left.denominator ≠ 0 at hL
  change f right.denominator ≠ 0 at hR
  change left.specialize f = normalize x at hleft
  change right.specialize f = normalize y at hright
  have hx0 := ne_zero_of_mem_sturmSeq hx
  have hy0 := ne_zero_of_mem_sturmSeq hy
  have hneg : left.neg.specialize f ≠ 0 := by
    rw [specialize_neg, hleft, neg_ne_zero]
    exact (monic_normalize hx0).ne_zero
  have hright0 : right.specialize f ≠ 0 := by
    rw [hright]
    exact (monic_normalize hy0).ne_zero
  have hdl : (left.neg.specialize f).natDegree = u := by
    rw [specialize_neg, hleft, natDegree_neg, natDegree_normalize]
    exact hU
  have hdr : (right.specialize f).natDegree = v := by
    rw [hright, natDegree_normalize]
    exact hV
  have hCalc := specialize_remainder f left.neg right hL hR hneg hright0
  dsimp only at hCalc
  rw [hdl, hdr, specialize_neg, hleft, hright] at hCalc
  change f ans.denominator ≠ 0 ∧ ans.specialize f = (-(normalize x)) % normalize y at hCalc
  have hRows (t : ℕ) : rows.getD t 0 = normalize (l.getD t 0) := by
    simpa only [normalize_zero] using l.getD_map (0 : ℝ[X]) normalize (n := t)
  have hz : z = (-x) % y := sturmTripleAt p q i hi
  have hn : ((-(normalize x)) % normalize y).natDegree = w := by
    rw [degree_negMod_normalized hx0 hy0, ← hz]
    exact hW
  change SignType.sign (f (ans.coefficientSign w)) = _
  rw [← sign_specialize_coeff f ans w hCalc.1, hCalc.2, ← hn, coeff_natDegree, hRows, hRows]

end SymbolicSturmRow

end PolynomialSystems
