import SchubertSandwich.SchubertIntersections.Coefficient
import SchubertSandwich.FlagVarieties.TypeA.Permutations.MonkCovers

/-! # Common generic parameters for the two endpoint families -/

noncomputable section

namespace SchubertIntersections

open Schubert.FinPermutation
open scoped BigOperators Classical

/-- A cover of the second index gives a balanced triple of Schubert indices. -/
theorem monkSecond_balanced {n : ℕ} {cut : Fin (n - 1)} {u v w y : Equiv.Perm (Fin n)}
    (hdegree : length w = length u + length v + 1) (hy : MonkCover cut v y) :
    length w = length u + length y := by
  have h := hy.length
  omega

/-- A predecessor of the third index gives a balanced triple of Schubert indices. -/
theorem monkThird_balanced {n : ℕ} {cut : Fin (n - 1)} {u v w z : Equiv.Perm (Fin n)}
    (hdegree : length w = length u + length v + 1) (hz : MonkCover cut z w) :
    length z = length u + length v := by
  have h := hz.length
  omega

/-- The same translates avoid the exceptional locus of every balanced endpoint component. -/
def monkEndpointGood {n : ℕ} (cut : Fin (n - 1)) (u v w : Equiv.Perm (Fin n))
    (hdegree : length w = length u + length v + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  (∀ y (hy : MonkCover cut v y),
    gh ∉ exceptionalParameters (u.trans Fin.revPerm) (y.trans Fin.revPerm) w
      (balanced_schubertCell_lengths u y w (monkSecond_balanced hdegree hy))) ∧
  ∀ z (hz : MonkCover cut z w),
    gh ∉ exceptionalParameters (u.trans Fin.revPerm) (v.trans Fin.revPerm) z
      (balanced_schubertCell_lengths u v z (monkThird_balanced hdegree hz))

private theorem exists_commonParameterOpen {n : ℕ} {ι : Type*} [Fintype ι]
    (G : ι → Set (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ))
    (hG : ∀ i, ∃ p : MvPolynomial (MatrixPairIndex n) ℂ, p ≠ 0 ∧ polynomialParameterOpen p ⊆ G i) :
    ∃ q : MvPolynomial (MatrixPairIndex n) ℂ,
      q ≠ 0 ∧ ∀ gh ∈ polynomialParameterOpen q, ∀ i, gh ∈ G i := by
  choose p hp hinc using hG
  refine ⟨∏ i, p i, Finset.prod_ne_zero_iff.mpr (fun i _ => hp i), ?_⟩
  intro gh hgh i
  apply hinc i
  change MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) (∏ j, p j) ≠ 0 at hgh
  rw [map_prod] at hgh
  exact Finset.prod_ne_zero_iff.mp hgh i (Finset.mem_univ i)

/-- One nonzero entry polynomial gives simultaneous regular parameters at both endpoints. -/
theorem exists_monkEndpointPolynomial {n : ℕ} (cut : Fin (n - 1))
    (u v w : Equiv.Perm (Fin n)) (hdegree : length w = length u + length v + 1) :
    ∃ p : MvPolynomial (MatrixPairIndex n) ℂ, p ≠ 0 ∧
      ∀ gh ∈ polynomialParameterOpen p, monkEndpointGood cut u v w hdegree gh := by
  let C₂ := {y : Equiv.Perm (Fin n) // MonkCover cut v y}
  let C₃ := {z : Equiv.Perm (Fin n) // MonkCover cut z w}
  have h₂ (y : C₂) := exists_exceptionalPolynomial (u.trans Fin.revPerm)
    (y.val.trans Fin.revPerm) w
    (balanced_schubertCell_lengths u y.val w (monkSecond_balanced hdegree y.prop))
  have h₃ (z : C₃) := exists_exceptionalPolynomial (u.trans Fin.revPerm)
    (v.trans Fin.revPerm) z.val
    (balanced_schubertCell_lengths u v z.val (monkThird_balanced hdegree z.prop))
  let G₂ (y : C₂) := (exceptionalParameters (u.trans Fin.revPerm) (y.val.trans Fin.revPerm) w
    (balanced_schubertCell_lengths u y.val w (monkSecond_balanced hdegree y.prop)))ᶜ
  let G₃ (z : C₃) := (exceptionalParameters (u.trans Fin.revPerm) (v.trans Fin.revPerm) z.val
    (balanced_schubertCell_lengths u v z.val (monkThird_balanced hdegree z.prop)))ᶜ
  obtain ⟨p, hp, hpg⟩ := exists_commonParameterOpen G₂ (fun y => by
    obtain ⟨p, hp, h⟩ := h₂ y
    exact ⟨p, hp, fun gh hh => h gh hh⟩)
  obtain ⟨q, hq, hqg⟩ := exists_commonParameterOpen G₃ (fun z => by
    obtain ⟨p, hp, h⟩ := h₃ z
    exact ⟨p, hp, fun gh hh => h gh hh⟩)
  refine ⟨p * q, mul_ne_zero hp hq, fun gh hgh => ?_⟩
  change MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) (p * q) ≠ 0 at hgh
  rw [map_mul] at hgh
  exact ⟨fun y hy => hpg gh (mul_ne_zero_iff.mp hgh).1 ⟨y, hy⟩,
    fun z hz => hqg gh (mul_ne_zero_iff.mp hgh).2 ⟨z, hz⟩⟩

/-- The generic parameters may be chosen simultaneously for every cut. -/
theorem exists_allMonkEndpointPolynomial {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) (hdegree : length w = length u + length v + 1) :
    ∃ p : MvPolynomial (MatrixPairIndex n) ℂ, p ≠ 0 ∧
      ∀ gh ∈ polynomialParameterOpen p,
        ∀ cut : Fin (n - 1), monkEndpointGood cut u v w hdegree gh := by
  exact exists_commonParameterOpen
    (fun cut : Fin (n - 1) => {gh | monkEndpointGood cut u v w hdegree gh})
    (fun cut => exists_monkEndpointPolynomial cut u v w hdegree)

end SchubertIntersections
