import SchubertSandwich.PolynomialSystems.SimpleRoots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable

/-! # A separated diagonal family with the full number of simple roots -/

namespace PolynomialSystems

open MvPolynomial

variable {K σ : Type*} [Field K]

/-- The diagonal family is formed from the pure powers, shifted by one common constant. -/
noncomputable def shiftedDiagonalSystem (d : ℕ) (a : K) : σ → MvPolynomial σ K :=
  fun i => X i ^ d - C a

/-- Each zero condition asks for the same power of its respective coordinate. -/
@[simp] theorem aeval_shiftedDiagonalSystem (d : ℕ) (a : K) (x : σ → K) (i : σ) :
    aeval x (shiftedDiagonalSystem d a i) = x i ^ d - a := by simp [shiftedDiagonalSystem]

variable [Fintype σ]

/-- A nonzero diagonal shift has exactly `d` roots per coordinate. -/
theorem card_shifted_diagonal_roots [CharZero K] [IsAlgClosed K] {d : ℕ}
    (hd : 0 < d) {a : K} (ha : a ≠ 0) :
    Nat.card {x : σ → K | ∀ i, aeval x (shiftedDiagonalSystem d a i) = 0} = d ^ Fintype.card σ := by
  classical
  let p : Polynomial K := Polynomial.X ^ d - Polynomial.C a
  let roots := p.roots.toFinset
  have hp : p ≠ 0 := by
    intro h
    have hdeg : p.natDegree = d := Polynomial.natDegree_X_pow_sub_C
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hsep : p.Separable := Polynomial.separable_X_pow_sub_C a
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)) ha
  have hk : roots.card = d := by
    dsimp only [roots]
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    exact Polynomial.natDegree_X_pow_sub_C
  have hroot {v : K} : v ∈ roots ↔ v ^ d = a := by
    simp [roots, p, Polynomial.mem_roots hp, Polynomial.IsRoot, sub_eq_zero]
  let e : {x : σ → K | ∀ i, aeval x (shiftedDiagonalSystem d a i) = 0} ≃ (σ → roots) :=
    { toFun := fun x i => ⟨x.val i, hroot.mpr (sub_eq_zero.mp (by simpa using x.property i))⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i => by
        simpa using sub_eq_zero.mpr (hroot.mp (x i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, hk]

/-- A zero of the shifted diagonal equations is simple at every nonzero shift. -/
theorem shifted_diagonal_root_simple {d : ℕ} (hd : 0 < d) {a : ℂ} (ha : a ≠ 0) (x : σ → ℂ)
    (hx : ∀ i, aeval x (shiftedDiagonalSystem d a i) = 0) :
    IsSimpleRoot (shiftedDiagonalSystem d a) x := by
  classical
  refine ⟨hx, ?_⟩
  have hJac : systemJacobian (shiftedDiagonalSystem d a) x =
      Matrix.diagonal (fun i => (d : ℂ) * x i ^ (d - 1)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [systemJacobian, shiftedDiagonalSystem]
    · simp [systemJacobian, shiftedDiagonalSystem, h]
  rw [hJac, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hxi : x i ≠ 0 := by
    intro hz
    have hp : x i ^ d = a := sub_eq_zero.mp (by simpa using hx i)
    rw [hz, zero_pow hd.ne'] at hp
    exact ha hp.symm
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ hxi)

end PolynomialSystems
