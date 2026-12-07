import SchubertSandwich.PolynomialSystems.Elimination.PolynomialSyzygy
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Sylvester rank computes the degree of the common factor -/

namespace PolynomialSystems

open Polynomial Matrix

variable {K : Type*} [Field K] [DecidableEq K]

private theorem mul_quotient_mem_degreeLT {g p r : Polynomial K} (hg : g ≠ 0) (hp : p ≠ 0)
    (hgp : g ∣ p) (hr : r ∈ degreeLT K g.natDegree) :
    r * (p / g) ∈ degreeLT K p.natDegree := by
  apply mem_degreeLT.mpr
  by_cases hz : r = 0
  · simp [hz]
  have hEq : g * (p / g) = p := EuclideanDomain.mul_div_cancel' hg hgp
  have hQuot : p / g ≠ 0 := fun h => hp (by rw [← hEq, h, mul_zero])
  have hD := congrArg natDegree hEq
  rw [natDegree_mul hg hQuot] at hD
  have h := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp hr)
  apply (natDegree_lt_iff_degree_lt (mul_ne_zero hz hQuot)).mp
  rw [natDegree_mul hz hQuot, ← hD]
  exact Nat.add_lt_add_right h _

/-- The kernel is isomorphic to the polynomials of degree below the gcd. -/
noncomputable def sylvesterKernelEquiv (p q : Polynomial K) (hp : p ≠ 0) (hq : q ≠ 0) :
    degreeLT K (EuclideanDomain.gcd p q).natDegree ≃ₗ[K]
      LinearMap.ker (sylvesterMap p q le_rfl le_rfl) := by
  let g := EuclideanDomain.gcd p q
  have hg : g ≠ 0 := fun he => hp (zero_dvd_iff.mp (he ▸ EuclideanDomain.gcd_dvd_left _ _))
  let P := p / g
  let Q := q / g
  have hQ : Q ≠ 0 := fun he => hq (by
    rw [← EuclideanDomain.mul_div_cancel' (a := q) hg (EuclideanDomain.gcd_dvd_right p q)]
    change g * Q = 0
    rw [he, mul_zero])
  let M := sylvesterMap p q le_rfl le_rfl
  have hRel (r : degreeLT K g.natDegree) :
      (r : Polynomial K) * Q * p + (-(r : Polynomial K) * P) * q = 0 := by
    have hDeg := mem_degreeLT.mp (mul_quotient_mem_degreeLT hg hq (EuclideanDomain.gcd_dvd_right p
      q) r.property)
    exact (bounded_syzygy_iff hp hq hDeg).mpr ⟨r, ⟨rfl, rfl⟩, fun s hs => by
      apply Subtype.ext
      exact mul_right_cancel₀ hQ hs.1.symm⟩
  let f : degreeLT K g.natDegree →ₗ[K] M.ker :=
    { toFun := fun r => ⟨⟨⟨-(r : Polynomial K) * P, by
          rw [neg_mul, mem_degreeLT, degree_neg]
          exact mem_degreeLT.mp (mul_quotient_mem_degreeLT hg hp (EuclideanDomain.gcd_dvd_left p
            q) r.property)⟩,
        ⟨(r : Polynomial K) * Q,
          mul_quotient_mem_degreeLT hg hq (EuclideanDomain.gcd_dvd_right p q) r.property⟩⟩, by
        apply LinearMap.mem_ker.mpr
        apply Subtype.ext
        change p * ((r : Polynomial K) * Q) + q * (-(r : Polynomial K) * P) = 0
        rw [mul_comm p, mul_comm q]
        exact hRel r⟩
      map_add' := fun r s => by
        apply Subtype.ext
        apply Prod.ext <;> apply Subtype.ext <;>
          simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, neg_add, add_mul]
      map_smul' := fun a r => by
        apply Subtype.ext
        apply Prod.ext <;> apply Subtype.ext
        · change -(a • (r : Polynomial K)) * P = a • (-(r : Polynomial K) * P)
          rw [← smul_neg, smul_mul_assoc]
        · change (a • (r : Polynomial K)) * Q = a • ((r : Polynomial K) * Q)
          rw [smul_mul_assoc] }
  apply LinearEquiv.ofBijective f
  constructor
  · intro r s h
    apply Subtype.ext
    exact mul_right_cancel₀ hQ (congrArg (fun y : M.ker => (y.val.2 : Polynomial K)) h)
  · intro y
    have hY := congrArg Subtype.val (LinearMap.mem_ker.mp y.property)
    change p * (y.val.2 : Polynomial K) + q * (y.val.1 : Polynomial K) = 0 at hY
    rw [mul_comm p, mul_comm q] at hY
    obtain ⟨r, ⟨hRight, hLeft⟩, _⟩ := (bounded_syzygy_iff hp hq (mem_degreeLT.mp
      y.val.2.property)).mp hY
    refine ⟨r, Subtype.ext (Prod.ext (Subtype.ext hLeft.symm) (Subtype.ext hRight.symm))⟩

/-- For two nonzero polynomials, the Sylvester rank loses exactly the degree of the gcd. -/
theorem rank_sylvester_eq_sub_gcdDegree (p q : Polynomial K) (hp : p ≠ 0) (hq : q ≠ 0) :
    (p.sylvester q p.natDegree q.natDegree).rank = p.natDegree + q.natDegree -
      (EuclideanDomain.gcd p q).natDegree := by
  let g := EuclideanDomain.gcd p q
  let M := sylvesterMap p q le_rfl le_rfl
  let b₁ := degreeLT.basisProd K p.natDegree q.natDegree
  let b₂ := degreeLT.basis K (p.natDegree + q.natDegree)
  have hM : M.toMatrix b₁ b₂ = p.sylvester q p.natDegree q.natDegree :=
    toMatrix_sylvesterMap' p q le_rfl le_rfl
  rw [← hM, Matrix.rank_eq_finrank_range_toLin _ b₂ b₁, Matrix.toLin_toMatrix]
  have hKer := (sylvesterKernelEquiv p q hp hq).finrank_eq
  rw [Module.finrank_eq_card_basis (degreeLT.basis K g.natDegree), Fintype.card_fin] at hKer
  have hR := M.finrank_range_add_finrank_ker
  rw [Module.finrank_eq_card_basis b₁, Fintype.card_fin, ← hKer] at hR
  change Module.finrank K (LinearMap.range M) = p.natDegree + q.natDegree - g.natDegree
  omega

end PolynomialSystems
