import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.DegreeScan
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Sylvester coefficient matrices for the parallel remainder degree test -/

namespace PolynomialSystems

open Polynomial
open scoped Matrix

variable {K : Type*} [Field K]

/-- The number of bounded coefficients in the pair of unknown multipliers. -/
abbrev remainderCoefficientCount (P Q : Polynomial K) (j : ℕ) : ℕ :=
  (Q.natDegree - j) + (P.natDegree - j)

private noncomputable def remainderCoefficientMap (P Q : Polynomial K) (j : ℕ) :
    (degreeLT K (Q.natDegree - j) × degreeLT K (P.natDegree - j)) →ₗ[K]
      (Fin (remainderCoefficientCount P Q j) → K) where
  toFun x i := ((x.1 : Polynomial K) * P + (x.2 : Polynomial K) * Q).coeff (j + i.val)
  map_add' x y := by
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_mul, coeff_add, Pi.add_apply]
    ac_rfl
  map_smul' k x := by
    funext i
    change ((↑(k • x.1) : Polynomial K) * P + (↑(k • x.2) : Polynomial K) * Q).coeff (j + i.val) =
      k • ((x.1 : Polynomial K) * P + (x.2 : Polynomial K) * Q).coeff (j + i.val)
    simp only [Submodule.coe_smul, smul_mul_assoc, coeff_add, coeff_smul, smul_add]

/-- The square coefficient matrix of the monic remainder equations. -/
noncomputable def remainderSylvesterMatrix (P Q : Polynomial K) (j : ℕ) :
    Matrix (Fin (remainderCoefficientCount P Q j)) (Fin (remainderCoefficientCount P Q j)) K :=
  LinearMap.toMatrix (degreeLT.basisProd K (Q.natDegree - j) (P.natDegree - j))
    (Pi.basisFun K (Fin (remainderCoefficientCount P Q j))) (remainderCoefficientMap P Q j)

/-- In the first block, entries are the shifted coefficients of P. -/
theorem remainderSylvesterMatrix_left (P Q : Polynomial K) (j : ℕ)
    (i : Fin (remainderCoefficientCount P Q j)) (k : Fin (Q.natDegree - j)) :
    remainderSylvesterMatrix P Q j i (k.castAdd (P.natDegree - j)) =
      if k.val ≤ j + i.val then P.coeff (j + i.val - k.val) else 0 := by
  rw [remainderSylvesterMatrix, LinearMap.toMatrix_apply, degreeLT.basisProd_castAdd]
  change ((degreeLT.basis K (Q.natDegree - j) k : Polynomial K) * P + 0 * Q).coeff _ = _
  rw [degreeLT.basis_val, zero_mul, add_zero, coeff_X_pow_mul']

/-- In the second block, entries are the shifted coefficients of Q. -/
theorem remainderSylvesterMatrix_right (P Q : Polynomial K) (j : ℕ)
    (i : Fin (remainderCoefficientCount P Q j)) (k : Fin (P.natDegree - j)) :
    remainderSylvesterMatrix P Q j i (k.natAdd (Q.natDegree - j)) =
      if k.val ≤ j + i.val then Q.coeff (j + i.val - k.val) else 0 := by
  rw [remainderSylvesterMatrix, LinearMap.toMatrix_apply, degreeLT.basisProd_natAdd]
  change (0 * P + (degreeLT.basis K (P.natDegree - j) k : Polynomial K) * Q).coeff _ = _
  rw [degreeLT.basis_val, zero_mul, zero_add, coeff_X_pow_mul']

private theorem degree_mul_lt_of_degree_lt {p q : Polynomial K} {N : ℕ} (h : p.degree < N) :
    (p * q).degree < (N + q.natDegree : ℕ) := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  have hnat := (natDegree_lt_iff_degree_lt hp).mpr h
  apply (natDegree_lt_iff_degree_lt (mul_ne_zero hp hq)).mp
  rw [natDegree_mul hp hq]
  exact Nat.add_lt_add_right hnat _

/-- Every coefficient above the displayed band vanishes by the multiplier bounds. -/
theorem remainderCoefficientMap_degree_lt (P Q : Polynomial K) {j : ℕ}
    (hjP : j ≤ P.natDegree) (hjQ : j ≤ Q.natDegree)
    (x : degreeLT K (Q.natDegree - j) × degreeLT K (P.natDegree - j)) :
    ((x.1 : Polynomial K) * P + (x.2 : Polynomial K) * Q).degree <
      (j + remainderCoefficientCount P Q j : ℕ) := by
  have ha := degree_mul_lt_of_degree_lt (q := P) (mem_degreeLT.mp x.1.property)
  have hb := degree_mul_lt_of_degree_lt (q := Q) (mem_degreeLT.mp x.2.property)
  have hP : Q.natDegree - j + P.natDegree = j + remainderCoefficientCount P Q j := by
    unfold remainderCoefficientCount
    omega
  have hQ : P.natDegree - j + Q.natDegree = j + remainderCoefficientCount P Q j := by
    unfold remainderCoefficientCount
    omega
  rw [hP] at ha
  rw [hQ] at hb
  exact (degree_add_le _ _).trans_lt (max_lt ha hb)

/-- A square linear system has a unique solution at a specified right hand side
exactly when the determinant is nonzero. -/
theorem existsUnique_mulVec_iff_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (b : ι → K) :
    (∃! x, M *ᵥ x = b) ↔ M.det ≠ 0 := by
  constructor
  · rintro ⟨x, hx, huniq⟩ h0
    obtain ⟨z, hz, hMz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have he : M *ᵥ (x + z) = b := by rw [Matrix.mulVec_add, hx, hMz, add_zero]
    have hs : x + z = x := huniq (x + z) he
    exact hz (add_left_cancel (hs.trans (add_zero x).symm))
  · intro h0
    have hunit := (M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr h0)
    obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit b
    refine ⟨x, hx, ?_⟩
    intro y hy
    exact Matrix.mulVec_injective_of_det_ne_zero h0 (hy.trans hx.symm)

private theorem remainderCoefficientMap_eq_iff {P Q : Polynomial K} {j : ℕ}
    (hjP : j < P.natDegree) (hjQ : j ≤ Q.natDegree)
    (x : degreeLT K (Q.natDegree - j) × degreeLT K (P.natDegree - j)) :
    remainderCoefficientMap P Q j x = (fun i => if i.val = 0 then 1 else 0) ↔
      IsMonicOfDegree ((x.1 : Polynomial K) * P + (x.2 : Polynomial K) * Q) j := by
  let f : Polynomial K := (x.1 : Polynomial K) * P + (x.2 : Polynomial K) * Q
  change remainderCoefficientMap P Q j x = (fun i => if i.val = 0 then 1 else 0) ↔
    IsMonicOfDegree f j
  rw [isMonicOfDegree_iff]
  have hcount : 0 < remainderCoefficientCount P Q j := by
    unfold remainderCoefficientCount
    omega
  constructor
  · intro he
    have he' (i : Fin (remainderCoefficientCount P Q j)) :
        f.coeff (j + i.val) = (if i.val = 0 then 1 else 0) := congrFun he i
    have hj : f.coeff j = 1 := by simpa using he' ⟨0, hcount⟩
    refine ⟨?_, hj⟩
    by_contra! hf
    have hne : f ≠ 0 := fun hz => by simp [hz] at hf
    have hdegree := (natDegree_lt_iff_degree_lt hne).mpr
      (remainderCoefficientMap_degree_lt P Q hjP.le hjQ x)
    change f.natDegree < j + remainderCoefficientCount P Q j at hdegree
    let i : Fin (remainderCoefficientCount P Q j) := ⟨f.natDegree - j, by omega⟩
    have hval : j + i.val = f.natDegree := by dsimp [i]; omega
    have hi : i.val ≠ 0 := by dsimp [i]; omega
    have hzero := he' i
    rw [hval, ite_eq_right hi, coeff_natDegree] at hzero
    exact (leadingCoeff_ne_zero.mpr hne) hzero
  · rintro ⟨hdeg, hmonic⟩
    funext i
    change f.coeff (j + i.val) = (if i.val = 0 then 1 else 0)
    by_cases hi : i.val = 0
    · simpa [hi] using hmonic
    · rw [ite_eq_right hi]
      exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem existsUnique_remainderBounds {P Q : Polynomial K} {j : ℕ} :
    (∃! v, RemainderMonicSolution P Q j v) ↔
      ∃! x : degreeLT K (Q.natDegree - j) × degreeLT K (P.natDegree - j),
        IsMonicOfDegree ((x.1 : Polynomial K) * P + (x.2 : Polynomial K) * Q) j := by
  constructor
  · rintro ⟨x, hx, hu⟩
    have xb₁ := mem_degreeLT.mpr hx.1
    have xb₂ := mem_degreeLT.mpr hx.2.1
    refine ⟨(⟨x.1, xb₁⟩, ⟨x.2, xb₂⟩), hx.2.2, ?_⟩
    intro y hy
    have he := hu (y.1.val, y.2.val) ⟨mem_degreeLT.mp y.1.property,
      mem_degreeLT.mp y.2.property, hy⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  · rintro ⟨x, hx, hu⟩
    refine ⟨(x.1, x.2), ⟨mem_degreeLT.mp x.1.property, mem_degreeLT.mp x.2.property, hx⟩, ?_⟩
    intro y hy
    have he := hu (⟨y.1, mem_degreeLT.mpr hy.1⟩, ⟨y.2, mem_degreeLT.mpr hy.2.1⟩) hy.2.2
    exact congrArg (fun z => (z.1.val, z.2.val)) he

/-- The monic degree test is the determinant test on the truncated Sylvester matrix. -/
theorem remainderSylvesterMatrix_det_ne_zero_iff {P Q : Polynomial K} {j : ℕ}
    (hjP : j < P.natDegree) (hjQ : j ≤ Q.natDegree) :
    (remainderSylvesterMatrix P Q j).det ≠ 0 ↔ ∃! v, RemainderMonicSolution P Q j v := by
  let B := degreeLT.basisProd K (Q.natDegree - j) (P.natDegree - j)
  rw [← existsUnique_mulVec_iff_det_ne_zero _ (fun i => if i.val = 0 then 1 else 0),
    existsUnique_remainderBounds]
  symm
  apply B.equivFun.toEquiv.existsUnique_congr
  intro x
  change IsMonicOfDegree ((x.1 : Polynomial K) * P + (x.2 : Polynomial K) * Q) j ↔
    remainderSylvesterMatrix P Q j *ᵥ B.equivFun x = fun i => if i.val = 0 then 1 else 0
  have hm : remainderSylvesterMatrix P Q j *ᵥ B.equivFun x = remainderCoefficientMap P Q j x := by
    dsimp only [B, remainderSylvesterMatrix]
    rw [Module.Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]
    rfl
  rw [hm]
  exact (remainderCoefficientMap_eq_iff hjP hjQ x).symm

/-- A parallel family of these determinant tests locates the signed remainder degrees. -/
theorem coprimeDet_ne_zero_iff_sturmDegree [DecidableEq K]
    {p q : Polynomial K} {j : ℕ} (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree)
    (hcop : IsCoprime p q) (hj : j ≤ q.natDegree) :
    (remainderSylvesterMatrix p q j).det ≠ 0 ↔ ∃ r ∈ sturmSeq p q, r.natDegree = j := by
  have hjp := hj.trans_lt hdeg
  rw [remainderSylvesterMatrix_det_ne_zero_iff hjp hj,
    remainderMonicSolution_iff_sturm_degree hq hdeg hcop hjp]

private noncomputable def remainderCramerMultipliers (P Q : Polynomial K) (j : ℕ) :
    degreeLT K (Q.natDegree - j) × degreeLT K (P.natDegree - j) :=
  let M := remainderSylvesterMatrix P Q j
  let B := degreeLT.basisProd K (Q.natDegree - j) (P.natDegree - j)
  B.equivFun.symm (M.det⁻¹ • M.cramer (fun i => if i.val = 0 then 1 else 0))

private theorem mulVec_invDet_smul_cramer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (e : ι → K) (hdet : M.det ≠ 0) :
    M *ᵥ (M.det⁻¹ • M.cramer e) = e := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private theorem remainderCramerMultipliers_solve (P Q : Polynomial K) (j : ℕ)
    (hdet : (remainderSylvesterMatrix P Q j).det ≠ 0) :
    remainderCoefficientMap P Q j (remainderCramerMultipliers P Q j) =
      fun i => if i.val = 0 then 1 else 0 := by
  let B := degreeLT.basisProd K (Q.natDegree - j) (P.natDegree - j)
  let v := remainderCramerMultipliers P Q j
  let M := remainderSylvesterMatrix P Q j
  let e : Fin (remainderCoefficientCount P Q j) → K := fun i => if i.val = 0 then 1 else 0
  have hvec : B.equivFun v = M.det⁻¹ • M.cramer e := by
    change B.equivFun (B.equivFun.symm (M.det⁻¹ • M.cramer e)) = _
    exact B.equivFun.apply_symm_apply _
  have heval : M *ᵥ B.equivFun v = remainderCoefficientMap P Q j v := by
    dsimp only [M, B, remainderSylvesterMatrix]
    rw [Module.Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]
    rfl
  rw [hvec] at heval
  exact heval.symm.trans (mulVec_invDet_smul_cramer M e hdet)

/-- Cramer's formula for the normalized row at a candidate degree. -/
noncomputable def remainderMonicPolynomial (P Q : Polynomial K) (j : ℕ) : Polynomial K :=
  let v := remainderCramerMultipliers P Q j
  (v.1 : Polynomial K) * P + (v.2 : Polynomial K) * Q

/-- A nonsingular coefficient system gives a monic Cramer row of the candidate degree. -/
theorem remainderMonicPolynomial_isMonicOfDegree {p q : Polynomial K} {j : ℕ}
    (hp : j < p.natDegree) (hq : j ≤ q.natDegree)
    (hdet : (remainderSylvesterMatrix p q j).det ≠ 0) :
    IsMonicOfDegree (remainderMonicPolynomial p q j) j :=
  (remainderCoefficientMap_eq_iff hp hq (remainderCramerMultipliers p q j)).mp
    (remainderCramerMultipliers_solve p q j hdet)

/-- Each Cramer row is a polynomial combination of the input pair. -/
theorem dvd_remainderMonicPolynomial {p q g : Polynomial K} (hp : g ∣ p) (hq : g ∣ q) (j : ℕ) :
    g ∣ remainderMonicPolynomial p q j :=
  dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right hq _)

/-- A nonzero determinant makes the Cramer row the monic normalization of the
signed remainder at that degree. -/
theorem monicRemainder_eq_normalize_of_det_ne [DecidableEq K]
    {p q r : Polynomial K} (hdeg : q.natDegree < p.natDegree)
    (hr : r ∈ sturmSeq p q) (hj : r.natDegree ≤ q.natDegree)
    (hdet : (remainderSylvesterMatrix p q r.natDegree).det ≠ 0) :
    remainderMonicPolynomial p q r.natDegree = normalize r := by
  let j := r.natDegree
  let v := remainderCramerMultipliers p q j
  have hsol := remainderCramerMultipliers_solve p q j hdet
  have hmonic := (remainderCoefficientMap_eq_iff (hj.trans_lt hdeg) hj v).mp hsol
  let pair : Polynomial K × Polynomial K := (v.1, v.2)
  have hpair : RemainderMonicSolution p q j pair :=
    ⟨mem_degreeLT.mp v.1.property, mem_degreeLT.mp v.2.property, hmonic⟩
  change pair.1 * p + pair.2 * q = normalize r
  exact remainderMonicSolution_eq_normalize hdeg hr rfl (hj.trans_lt hdeg) hpair

/-- In a coprime chain the degree test is nonzero at every signed remainder. -/
theorem remainderMonicPolynomial_eq_normalize [DecidableEq K] {p q r : Polynomial K}
    (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree) (hcop : IsCoprime p q)
    (hr : r ∈ sturmSeq p q) (hj : r.natDegree ≤ q.natDegree) :
    remainderMonicPolynomial p q r.natDegree = normalize r :=
  monicRemainder_eq_normalize_of_det_ne hdeg hr hj
    ((coprimeDet_ne_zero_iff_sturmDegree hq hdeg hcop hj).mpr ⟨r, hr, rfl⟩)

end PolynomialSystems
