import SchubertSandwich.Paper.ConditionalEndpointAtoms
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.Tolerance

/-! # Interpreting the endpoint sign conditions -/

namespace Sandwich

open MvPolynomial PolynomialSystems

variable {ι : Type*} {d : ℕ} (p : TargetRationalProgram ι)

local notation "W" => EndpointSlabWires p d
local notation "A" => TargetSlabAtomLabel p d

private theorem endpointSlabNormal_test (literals : Fin p.size → ℚ) (lo : ι → ℤ)
    (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size) (box : TargetSlab d)
    (τ : ℝ) (full : Bool) (z : W → ℝ)
    (hc : ∀ c, z (.inr (.inr (.inl c))) = c.value box τ) (i : Fin d) (side : Fin 3) :
    0 ≤ eval₂ (Int.castRingHom ℝ) z (endpointSlabAtom p literals lo out Dout box.pivot full
      (.inr (.inl (.inr (.inr (i, side)))))) ↔
      0 ≤ aeval (z ∘ Sum.inl) (targetSlabWeak p (fun j => lo j) box Dout τ
        (.inr (.inr (i, side)))) := by
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun _ => ?_) k) side
  · simp [endpointSlabAtom, targetSlabWeak, hc, EndpointSlabConstant.value]
  · simp only [endpointSlabAtom, targetSlabWeak, Fin.cases_succ, Fin.cases_zero]
    simp [hc, EndpointSlabConstant.value]
  · simp [endpointSlabAtom, targetSlabWeak]

/-- Once the linear constant equations are satisfied, the remaining polynomial tests
give exactly the chart equations, bounds, derivative row and free-output equality. -/
theorem endpointSlabAtom_test (literals : Fin p.size → ℚ)
    (hl : ∀ i r, p.gate i = .constant r → r = literals i)
    (lo : ι → ℤ) (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size)
    (box : TargetSlab d) (τ : ℝ) (full : Bool) (z : W → ℝ)
    (hc : ∀ c, z (.inr (.inr (.inl c))) = c.value box τ) (label : A) :
    (endpointSlabAtomSign p label).holds (eval₂ (Int.castRingHom ℝ) z
      (endpointSlabAtom p literals lo out Dout box.pivot full label)) ↔
      let vals := z ∘ Sum.inl
      match label with
      | .inl ((i, negative), eq) => aeval vals (targetSlabEquations p box out i negative eq) = 0
      | .inr (.inl (.inr (.inl (j, false)))) =>
          z (.inr (.inl j)) = eval vals (targetSlabRow p Dout j)
      | .inr (.inl (.inr (.inl (j, true)))) =>
          z (.inr (.inl j)) ^ 2 ≤ (if full then (d : ℝ) * τ ^ 2 else 0)
      | .inr (.inl weak) => 0 ≤ aeval vals (targetSlabWeak p (fun i => lo i) box Dout τ weak)
      | .inr (.inr _) => z (.inr (.inr (.inr ()))) = targetSlabRawOutput p box out τ vals := by
  dsimp only
  rcases label with ⟨⟨i, negative⟩, gate | (_ | j)⟩ |
    ((⟨j, upper⟩ | (⟨j, upper⟩ | ⟨i, side⟩)) | ⟨⟩)
  · simp only [endpointSlabAtomSign, targetSlabAtomSign, SignTest.holds, endpointSlabAtom,
      eval₂_rename, targetSlabEquations]
    rw [← eval_map, p.integralEquation_spec literals hl, map_mul, eval_C, mul_eq_zero,
      or_iff_right (by exact_mod_cast (p.literalDenominator_pos literals gate).ne'), aeval_eq_eval]
  · cases negative <;>
      simp only [endpointSlabAtomSign, targetSlabAtomSign, SignTest.holds, endpointSlabAtom,
        targetSlabEquations, targetNormalSign, Bool.false_eq_true, ite_false, ite_true, eval₂_sub,
        eval₂_X, eval₂_neg, eval₂_one, map_sub, aeval_X, Function.comp_apply, map_neg, map_one]
  · by_cases h : j = box.pivot
    · simp only [endpointSlabAtomSign, targetSlabAtomSign, SignTest.holds, endpointSlabAtom,
        targetSlabEquations, ite_eq_left h, eval₂_zero, map_zero]
    · simp only [endpointSlabAtomSign, targetSlabAtomSign, SignTest.holds, endpointSlabAtom,
        targetSlabEquations, ite_eq_right h, eval₂_sub, eval₂_add, eval₂_mul, eval₂_X,
        hc, EndpointSlabConstant.value, map_sub, map_add, map_mul, aeval_X, aeval_C,
        Algebra.algebraMap_self_apply, Function.comp_apply]
  · cases upper <;>
      simp only [endpointSlabAtomSign, targetSlabAtomSign, SignTest.holds, endpointSlabAtom,
        targetSlabWeak, Bool.false_eq_true, ite_false, ite_true, eval₂_sub, eval₂_one,
        eval₂_X, eval₂_C, Int.coe_castRingHom, map_sub, map_one, aeval_X, aeval_C,
        Algebra.algebraMap_self_apply, Function.comp_apply]
  · cases upper
    · simp only [endpointSlabAtomSign, SignTest.holds, endpointSlabAtom, Bool.false_eq_true,
        ite_false, eval₂_sub, eval₂_X, eval₂_rename, integralSlabRow_eval, sub_eq_zero]
    · cases full <;>
        simp only [endpointSlabAtomSign, targetSlabAtomSign, SignTest.holds, endpointSlabAtom,
          Bool.false_eq_true, ite_false, ite_true, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C,
          eval₂_X, hc, EndpointSlabConstant.value, Int.coe_castRingHom, Int.cast_natCast,
          Int.cast_zero, zero_mul, sub_nonneg]
  · exact endpointSlabNormal_test p literals lo out Dout box τ full z hc i side
  · simp only [endpointSlabAtomSign, targetSlabAtomSign, SignTest.holds, endpointSlabAtom,
      eval₂_sub, eval₂_add, eval₂_mul, eval₂_X, hc, EndpointSlabConstant.value,
      sub_eq_zero, targetSlabRawOutput, Function.comp_apply]
    exact eq_comm

end Sandwich
