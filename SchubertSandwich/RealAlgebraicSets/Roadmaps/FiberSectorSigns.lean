import SchubertSandwich.RealAlgebraicSets.Roadmaps.RootSectors
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RootFreeSignIntervals
import SchubertSandwich.PolynomialSystems.Roadmaps.OrderedSturmPolynomialSyntax
import SchubertSandwich.RealAlgebraicSets.Roadmaps.JointRootPrograms

/-! # Polynomial signs on the sectors of a joint root family -/

namespace PolynomialSystems.PolynomialSignTree

open Polynomial MvPolynomial Set RealAlgebraicSets

variable {m : ℕ}

/-- List the polynomial atoms in the sign tree. -/
def atomPolynomials : PolynomialSignTree m → List (MvPolynomial (Fin m) ℤ)
  | .truth _ => []
  | .test _ p => [p]
  | .neg f => f.atomPolynomials
  | .conj f g => f.atomPolynomials ++ g.atomPolynomials
  | .disj f g => f.atomPolynomials ++ g.atomPolynomials

private theorem holds_congr_atoms {K : Type*} [Field K] [LinearOrder K]
    (F : PolynomialSignTree m) (x y : Fin m → K)
    (h : ∀ p ∈ F.atomPolynomials, ∀ s,
      signTestInField s (eval₂ (Int.castRingHom K) x p) ↔
        signTestInField s (eval₂ (Int.castRingHom K) y p)) :
    F.holds x ↔ F.holds y := by
  induction F with
  | truth _ => rfl
  | test s p => exact h p (List.mem_singleton_self _) s
  | neg F hF => exact not_congr (hF h)
  | conj F G hF hG =>
    exact and_congr (hF (fun p hp => h p (List.mem_append_left _ hp)))
      (hG (fun p hp => h p (List.mem_append_right _ hp)))
  | disj F G hF hG =>
    exact or_congr (hF (fun p hp => h p (List.mem_append_left _ hp)))
      (hG (fun p hp => h p (List.mem_append_right _ hp)))

/-- Convert all the sign atoms to bounded polynomials in the first variable. -/
noncomputable def fiberPrograms (F : PolynomialSignTree (m + 1)) (D : ℕ) :
    Fin F.atomPolynomials.length → CoefficientProgram m D :=
  fun i => CoefficientProgram.splitFirstVariable (F.atomPolynomials.get i)

/-- The squarefree polynomial dividing the product of nonzero fiber
polynomials has exactly the roots relevant to the sign tree. -/
noncomputable def jointFiberProgram (F : PolynomialSignTree (m + 1)) (D : ℕ) :
    CoefficientProgram m (D * F.atomPolynomials.length) :=
  (CoefficientProgram.jointRootPolynomial (F.fiberPrograms D)).squarefree

/-- A sign tree is constant in the first coordinate between consecutive
roots of its nonzero fiber atoms. -/
theorem holds_same_on_fiber_sector {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] (hK : HasQuadraticFactors K)
    (F : PolynomialSignTree (m + 1)) {D r : ℕ}
    (hD : ∀ p ∈ F.atomPolynomials, (MvPolynomial.finSuccEquiv ℤ m p).natDegree ≤ D)
    (x : Fin m → K) (R : Fin r → K)
    (hfull : ∀ t, ((F.jointFiberProgram D).polynomial x).IsRoot t → ∃ j, R j = t)
    (a : Fin (r + 1)) {s t : K} (hs : s ∈ rootSector R a) (ht : t ∈ rootSector R a) :
    F.holds (Fin.cons s x) ↔ F.holds (Fin.cons t x) := by
  let q := (F.jointFiberProgram D).polynomial x
  have hq := (CoefficientProgram.jointRootPolynomial_squarefree_spec (F.fiberPrograms D) x).2
  apply F.holds_congr_atoms
  intro p hp test
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
  let P := ((F.fiberPrograms D) i).polynomial x
  have heval (u : K) : P.eval u = eval₂ (Int.castRingHom K) (Fin.cons u x) p := by
    simp only [P, fiberPrograms, hi]
    exact CoefficientProgram.splitFirstVariable_eval p (hD p hp) x u
  rw [← heval s, ← heval t]
  by_cases hP : P = 0
  · simp [hP]
  · apply signTestInField_of_no_root_between hK P s t _ test
    intro u hu huP
    have hsector := (rootSector_ordConnected R a).uIcc_subset hs ht hu
    have hqr : q.IsRoot u := (hq u).mpr ⟨i, hP, huP⟩
    obtain ⟨j, rfl⟩ := hfull u hqr
    exact root_not_mem_sector R a j hsector

end PolynomialSystems.PolynomialSignTree
