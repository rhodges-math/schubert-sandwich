import SchubertSandwich.RelativizedClasses.CircuitIteration.LoopInitialization
import Complexitylib.Classes.P.NormalForm

/-! # Polynomially stored words give a polynomial-space decider -/

namespace RelativizedClasses.CircuitIteration

open Complexity Complexity.TM

/-- A polynomial-time word update that iterates through polynomial-length words until it
reaches a terminal verdict can decide its language in polynomial space. There is no
restriction on the number of iterations or on how its halting index is bounded. -/
theorem wordLoop_mem_PSPACE (language : Language) {G : List Bool → List Bool} (hG : G ∈ FP)
    (lengthBound : Polynomial ℕ)
    (hwords : ∀ x, ∃ (Y : ℕ → List Bool) (last : ℕ) (answer : Bool),
      Y 0 = pair [] x ∧
      (∀ j ≤ last, Y (j + 1) = G (Y j)) ∧
      (∀ j ≤ last + 1, (Y j).length ≤ lengthBound.eval x.length) ∧
      (∀ j < last, ∃ tail, Y (j + 1) = false :: tail) ∧
      Y (last + 1) = finalWord answer ∧ (x ∈ language ↔ answer = true)) :
    language ∈ PSPACE := by
  obtain ⟨k, body, tp, htime⟩ := mem_FP_iff_computesInTime_polynomial.mp hG
  let p : Polynomial ℕ := Polynomial.X + Polynomial.C 4 + lengthBound + 1 + tp.comp lengthBound + 1
  let roundBudget (n : ℕ) :=
    tp.eval (lengthBound.eval n) + 1 + tailBound k (p.eval n) (lengthBound.eval n) + 2
  let S n := wordPrepareBudget k p n + 1 + roundBudget n
  have hpolyT : PolyBound (fun n => tp.eval (lengthBound.eval n)) :=
    (PolyBound.eval (tp.comp lengthBound)).mono
      (fun n => le_of_eq (by rw [Polynomial.eval_comp]))
  have hpolyR : PolyBound roundBudget :=
    ((hpolyT.add (PolyBound.const 1)).add
      (polyBound_tailBound k p _ (PolyBound.eval lengthBound))).add (PolyBound.const 2)
  have hpolyS : PolyBound S :=
    ((wordPrepareBudget_poly k p).add (PolyBound.const 1)).add hpolyR
  have hpEval (n : ℕ) :
      p.eval n = n + 4 + lengthBound.eval n + 1 + tp.eval (lengthBound.eval n) + 1 := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_one]
  have honInput (x : List Bool) :
      ∃ answer, (x ∈ language ↔ answer = true) ∧
        DecidesBitWithin (wordDriver body p) x answer (S x.length) := by
    obtain ⟨Y, last, answer, hseed, hstep, hlength, hcontinue, hfinished, hanswer⟩ := hwords x
    have ht (j : ℕ) (hj : j ≤ last) : tp.eval (Y j).length ≤ tp.eval (lengthBound.eval x.length) :=
      polynomial_eval_mono_nat _ (hlength j (by omega))
    refine ⟨answer, hanswer,
      wordDriver_verified body htime p x Y last (roundBudget x.length) hseed
        (by rw [hpEval]; omega) hstep
        (fun j hj => by rw [hpEval]; have := hlength j hj; omega)
        (fun j hj => by rw [hpEval]; have := ht j hj; omega)
        (fun j hj => ?_) hcontinue answer hfinished⟩
    have htail := tailBound_mono k (p.eval x.length) (hlength (j + 1) (by omega))
    unfold roundBudget
    have htime' := ht j hj
    omega
  have hdec : (wordDriver body p).DecidesInSpace language S := by
    constructor
    · intro x c hr
      obtain ⟨answer, _, h⟩ := honInput x
      exact h.1 c hr
    · intro x
      obtain ⟨answer, ha, _, c, hc, hh, hb⟩ := honInput x
      refine ⟨c, hc, hh, ?_, ?_⟩
      · intro hx
        rw [hb, ha.mp hx]
        rfl
      · intro hx
        have hn : answer = false := by
          cases answer
          · rfl
          · exact (hx (ha.mpr rfl)).elim
        rw [hb, hn]
        rfl
  obtain ⟨degree, hbound⟩ := hpolyS.bigO
  exact Set.mem_iUnion.mpr ⟨degree, _, wordDriver body p, S, hdec, hbound⟩

end RelativizedClasses.CircuitIteration
