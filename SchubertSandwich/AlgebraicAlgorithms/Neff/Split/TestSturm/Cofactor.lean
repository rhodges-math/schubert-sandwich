import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.Certificates
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.GeneralSturmMask
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.RemainderCramer

/-! # Tests layer: leading signs of the Sturm rows from one Cramer coordinate

Along the signed remainder chain of a strict pair `(P, Q)`, the second Bezout cofactor `d` of a row
`r` (with predecessor `r'`) satisfies `lc d * lc r' = lc P`. Its normalized top coefficient is a
Cramer coordinate of the monic remainder system at `deg r`. Hence
`C * lc r * lc r' = D * lc P`, with `D` the system determinant and `C` the Cramer determinant at the
coordinate `(deg Q - deg r) + (deg P - deg r')`. This gives every leading sign by a parity prefix.
-/

namespace PolynomialSystems

open Polynomial Matrix RelativizedClasses
open scoped Polynomial BigOperators

section Field

variable {K : Type*} [Field K]

/-- One remainder step updates the second cofactor of the next row by the quotient recurrence. -/
theorem RemainderPair.advance_d {P Q p q : K[X]} (C : RemainderPair P Q p q)
    (hp : p ≠ 0) (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree) :
    (C.advance hp hq hdeg).d = p / q * C.d - C.b := rfl

/-- The second cofactor's leading coefficient times the older remainder's is `lc P`. -/
theorem RemainderPair.advance_leading {P Q p q : K[X]} (C : RemainderPair P Q p q)
    (hp : p ≠ 0) (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree)
    (h : C.d.leadingCoeff * p.leadingCoeff = P.leadingCoeff) :
    (C.advance hp hq hdeg).d.leadingCoeff * q.leadingCoeff = P.leadingCoeff := by
  rw [RemainderPair.advance_d]
  have hqp : q.degree ≤ p.degree := by
    rw [degree_eq_natDegree hp, degree_eq_natDegree hq]
    exact_mod_cast hdeg.le
  have hk : p / q ≠ 0 := by
    rw [Ne, Polynomial.div_eq_zero_iff hq]
    exact not_lt.mpr hqp
  have hlt : C.b.degree < (p / q * C.d).degree := by
    calc C.b.degree < C.d.degree := C.right_growth
      _ ≤ (p / q * C.d).degree := by
        rw [degree_mul]
        exact le_add_of_nonneg_left (zero_le_degree_iff.mpr hk)
  rw [leadingCoeff_sub_of_degree_lt hlt, leadingCoeff_mul, leadingCoeff_div hqp]
  have hq0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  rw [← h]
  field_simp

variable [DecidableEq K]

/-- Every consecutive pair of the signed remainder chain carries a certificate whose second
cofactor has the tracked leading coefficient. -/
theorem sturmSeq_consecutive_cofactor (P Q : K[X]) :
    ∀ (p q : K[X]) (C : RemainderPair P Q p q), (q ≠ 0 → q.natDegree < p.natDegree) →
      C.d.leadingCoeff * p.leadingCoeff = P.leadingCoeff →
      ∀ (pre suf : List K[X]) (r' r : K[X]), sturmSeq p q = pre ++ r' :: r :: suf →
        ∃ D : RemainderPair P Q r' r, D.d.leadingCoeff * r'.leadingCoeff = P.leadingCoeff := by
  intro p q
  induction p, q using sturmSeq.induct
  next q =>
    intro C _ _ pre suf r' r h
    rw [sturmSeq_zero_left] at h
    cases pre <;> simp at h
  next p q hp ih =>
    intro C hdeg hlead pre suf r' r h
    rw [sturmSeq_cons hp] at h
    have hq : q ≠ 0 := by
      intro hz
      rw [hz, EuclideanDomain.mod_zero, sturmSeq_zero_left] at h
      rcases pre with _ | ⟨x, pre⟩
      · simp at h
      · rcases pre with _ | ⟨y, pre⟩ <;> simp at h
    have hd := hdeg hq
    rcases pre with _ | ⟨x, pre⟩
    · rw [sturmSeq_cons hq] at h
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, _⟩ := h
      exact ⟨C, hlead⟩
    · simp only [List.cons_append, List.cons.injEq] at h
      exact ih (C.advance hp hq hd)
        (fun hn => natDegree_lt_natDegree hn (degree_mod_lt (-p) hq))
        (C.advance_leading hp hq hd hlead) pre suf r' r h.2

end Field

section Cramer

variable {K : Type*} [Field K]

/-- A bounded pair solving the monic system gives the Cramer coordinates up to the determinant. -/
theorem remainderSylvester_cramer_natAdd {P Q c d : K[X]} {j : ℕ}
    (_hjP : j < P.natDegree) (_hjQ : j ≤ Q.natDegree)
    (hc : c.degree < (Q.natDegree - j : ℕ)) (hd : d.degree < (P.natDegree - j : ℕ))
    (hm : IsMonicOfDegree (c * P + d * Q) j)
    (hdet : (remainderSylvesterMatrix P Q j).det ≠ 0) (k : Fin (P.natDegree - j)) :
    (remainderSylvesterMatrix P Q j).cramer (fun i => if i.val = 0 then 1 else 0)
        (k.natAdd (Q.natDegree - j)) =
      (remainderSylvesterMatrix P Q j).det * d.coeff k.val := by
  classical
  let M := remainderSylvesterMatrix P Q j
  let B := degreeLT.basisProd K (Q.natDegree - j) (P.natDegree - j)
  let x : degreeLT K (Q.natDegree - j) × degreeLT K (P.natDegree - j) :=
    (⟨c, mem_degreeLT.mpr hc⟩, ⟨d, mem_degreeLT.mpr hd⟩)
  let e : Fin (remainderCoefficientCount P Q j) → K := fun i => if i.val = 0 then 1 else 0
  have hmul : M *ᵥ B.equivFun x = fun i => (c * P + d * Q).coeff (j + i.val) := by
    dsimp only [M, B, remainderSylvesterMatrix]
    rw [Module.Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]
    rfl
  have hsol : M *ᵥ B.equivFun x = e := by
    rw [hmul]
    funext i
    by_cases hi : i.val = 0
    · simp only [e, hi, add_zero, ite_true]
      have h1 := hm.monic.coeff_natDegree
      rwa [hm.natDegree_eq] at h1
    · simp only [e, hi, ite_false]
      apply coeff_eq_zero_of_natDegree_lt
      rw [hm.natDegree_eq]
      omega
  have hcr : M.cramer e = M.det • B.equivFun x := by
    apply Matrix.mulVec_injective_of_det_ne_zero hdet
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hsol]
  have hcoord : B.equivFun x (k.natAdd (Q.natDegree - j)) = d.coeff k.val := by
    simp only [B, degreeLT.basisProd, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
      finSumFinEquiv_symm_apply_natAdd, Module.Basis.prod_repr_inr, degreeLT.basis_repr, x]
  change M.cramer e _ = _
  rw [hcr, Pi.smul_apply, hcoord, smul_eq_mul]

end Cramer

section Integer

private abbrev rat := Int.castRingHom ℚ

/-- The integer Cramer word at the second cofactor's top coordinate. -/
theorem sturmRow_cramer_relation {P Q : ℤ[X]} (hQ : Q ≠ 0) (hdeg : Q.natDegree < P.natDegree)
    (size : ℕ) (hsize : P.natDegree + Q.natDegree ≤ size)
    {pre suf : List ℚ[X]} {r' r : ℚ[X]}
    (h : sturmSeq (P.map rat) (Q.map rat) = pre ++ r' :: r :: suf) :
    let j := r.natDegree
    let active := (Q.natDegree - j) + (P.natDegree - j)
    let k := (Q.natDegree - j) + (P.natDegree - r'.natDegree)
    j ≤ Q.natDegree ∧ j < r'.natDegree ∧ r'.natDegree ≤ P.natDegree ∧
      (integerRemainderFrame P Q j size).det ≠ 0 ∧
      ((remainderCramerWordMatrix P Q j active k size).det : ℚ) * r.leadingCoeff * r'.leadingCoeff =
        ((integerRemainderFrame P Q j size).det : ℚ) * (P.leadingCoeff : ℚ) := by
  intro j active k
  let Pq := P.map rat
  let Qq := Q.map rat
  have inj : Function.Injective rat := Int.cast_injective
  have hPq : Pq ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr (fun hz => by simp [hz] at hdeg)
  have hQq : Qq ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hQ
  have dP : Pq.natDegree = P.natDegree := natDegree_map_eq_of_injective inj P
  have dQ : Qq.natDegree = Q.natDegree := natDegree_map_eq_of_injective inj Q
  have hlt : Qq.natDegree < Pq.natDegree := by rw [dP, dQ]; exact hdeg
  have hr : r ∈ sturmSeq Pq Qq := by rw [h]; simp
  have hr' : r' ∈ sturmSeq Pq Qq := by rw [h]; simp
  have hr0 := ne_zero_of_mem_sturmSeq hr
  have hr'0 := ne_zero_of_mem_sturmSeq hr'
  -- the chain is strictly decreasing
  have hpair := sturmSeq_pairwise_degree Pq Qq (fun _ => hlt)
  rw [h] at hpair
  have hrr' : r.natDegree < r'.natDegree := by
    rw [List.pairwise_append] at hpair
    have := hpair.2.1
    simp only [List.pairwise_cons, List.mem_cons] at this
    exact this.1 r (Or.inl rfl)
  -- `r` is not the head, so its degree is at most `deg Q`
  have hjQ : j ≤ Q.natDegree := by
    rcases sturmSeq_degree_eq_or_le hPq hQq hr with he | he
    · have hr'P := (sturmSeq_degree_eq_or_le hPq hQq hr').elim (fun e => e.le) (fun e =>
        e.trans hlt.le)
      exfalso
      change r.natDegree = Pq.natDegree at he
      omega
    · rw [dQ] at he; exact he
  have hr'P : r'.natDegree ≤ P.natDegree := by
    rcases sturmSeq_degree_eq_or_le hPq hQq hr' with he | he
    · rw [he, dP]
    · rw [← dP]; exact he.trans hlt.le
  have hjQq : j ≤ Qq.natDegree := dQ ▸ hjQ
  have hjPq : j < Pq.natDegree := hjQq.trans_lt hlt
  have hcount : remainderCoefficientCount Pq Qq j ≤ size := by
    unfold remainderCoefficientCount; rw [dP, dQ]; omega
  have hsylv : (remainderSylvesterMatrix Pq Qq j).det ≠ 0 :=
    (remainderDet_ne_zero_iff_sturmDegree hQq hlt hjQq).mpr ⟨r, hr, rfl⟩
  have hframe : (integerRemainderFrame P Q j size).det ≠ 0 :=
    (integerRemainderFrame_det_ne_zero_iff P Q j size hcount).mpr hsylv
  refine ⟨hjQ, hrr', hr'P, hframe, ?_⟩
  -- the certificate for the consecutive pair
  obtain ⟨D, hD⟩ := sturmSeq_consecutive_cofactor Pq Qq Pq Qq (RemainderPair.initial Pq Qq)
    (fun _ => hlt) (by simp [RemainderPair.initial]) pre suf r' r h
  obtain ⟨hcb, hdb⟩ := D.degree_bounds hrr'
  have hcur := D.current
  have hdeg_d : r'.natDegree + D.d.natDegree = Pq.natDegree := D.right_degree
  let lam := r.leadingCoeff
  have hlam : lam ≠ 0 := leadingCoeff_ne_zero.mpr hr0
  let c' := C lam⁻¹ * D.c
  let d' := C lam⁻¹ * D.d
  have hlami : lam⁻¹ ≠ 0 := inv_ne_zero hlam
  have hc' : c'.degree < (Qq.natDegree - j : ℕ) := by
    rw [degree_C_mul hlami]; exact hcb
  have hd' : d'.degree < (Pq.natDegree - j : ℕ) := by
    rw [degree_C_mul hlami]; exact hdb
  have hm : IsMonicOfDegree (c' * Pq + d' * Qq) j := by
    have he : c' * Pq + d' * Qq = r * C lam⁻¹ := by
      rw [← hcur]; simp only [c', d']; ring
    rw [he]
    exact ⟨(natDegree_mul_C hlami).trans rfl, monic_mul_leadingCoeff_inv hr0⟩
  have hkd : D.d.natDegree < Pq.natDegree - j := by omega
  let kk : Fin (Pq.natDegree - j) := ⟨D.d.natDegree, hkd⟩
  have hcr := remainderSylvester_cramer_natAdd hjPq hjQq hc' hd' hm hsylv kk
  have hcoeff : d'.coeff kk.val = lam⁻¹ * D.d.leadingCoeff := by
    simp only [d', kk, coeff_C_mul]
    rfl
  rw [hcoeff] at hcr
  -- the integer Cramer word
  have hactive : remainderCoefficientCount Pq Qq j = active := by
    unfold remainderCoefficientCount; rw [dP, dQ]
  have hkfin : k < remainderCoefficientCount Pq Qq j := by
    rw [hactive]; omega
  have hcol := remainderCramerWordMatrix_column P Q j size hcount ⟨k, hkfin⟩
  have hidx : (⟨k, hkfin⟩ : Fin (remainderCoefficientCount Pq Qq j)) = kk.natAdd
    (Qq.natDegree - j) :=
    Fin.ext (by simp only [Fin.val_natAdd, kk, k, dQ]; omega)
  have hden := integerRemainderFrame_det P Q j size hcount
  have hC : ((remainderCramerWordMatrix P Q j active k size).det : ℚ) =
      (remainderSylvesterMatrix Pq Qq j).det * (lam⁻¹ * D.d.leadingCoeff) := by
    rw [← hcr, ← hidx, ← hactive]
    exact hcol
  rw [hC, hden]
  have hlc : (P.leadingCoeff : ℚ) = Pq.leadingCoeff := by
    simp only [Pq, leadingCoeff_map_of_injective inj]
    rfl
  rw [hlc, ← hD]
  field_simp
  change _ = r.leadingCoeff * _ * _ * (remainderSylvesterMatrix Pq Qq j).det
  ring

end Integer

end PolynomialSystems
