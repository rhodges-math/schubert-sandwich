import SchubertSandwich.Paper.ConditionalBox.BoxParametrization
import SchubertSandwich.Paper.ConditionalBox.ExceptionalNormals
import SchubertSandwich.Paper.ConditionalTargetChartCircuits

/-! # Signed charts and normals near an exceptional polar value -/

noncomputable section

namespace Sandwich

open ConditionalCounting CompactIncidence Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- Close to an exceptional value, choose its polar preimage in a signed
box. An interior preimage supplies the square-root bound on the full chart,
and a boundary preimage supplies a left kernel on a radial face. -/
theorem targetBoxAdmissibleNormal_spec {n : ℕ} (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) {τ : ℝ} {t : Fin d[n] → ℝ}
    (_hτ : 0 < τ) (hnear : NearPolarExceptional u v w bal τ t) :
    ∃ ω : PolarParameterSpace (schubertWords u v w),
      (ω ∉ polarParameterInterior (schubertWords u v w) ∨
        NearSingular (evImPolarDerivative u v w bal ω) τ) ∧
      ∃ (c : TargetChart n) (x : c.Free → ℝ) (hx : x ∈ c.domain),
        targetBoxParam c.negative u v w bal ⟨c.coordinate x, c.coordinate_mem_box hx⟩ = ω ∧
        ‖targetBoxMap c.negative u v w bal (c.coordinate x) - t‖ ≤ τ ∧
        (c.face = none ↔ ω ∈ polarParameterInterior (schubertWords u v w)) ∧
        (∀ f ∈ c.face, c.coordinate x f.1.val = if f.2 then 1 else 0) ∧
        ∃ η, c.AdmissibleNormal (c.map u v w bal) x τ η := by
  obtain ⟨y, hy, hclose⟩ := hnear
  rw [polarExceptionalValues_spec] at hy
  obtain ⟨ω, he, hω⟩ := hy
  obtain ⟨c, x, hx, hval, hface, ⟨m, hm, hlift⟩, hη⟩ :=
    targetChartOfPolarExceptional hn u v w bal ω hω
  refine ⟨ω, hω, c, x, hx, targetBoxParam_eq_of_shift c.negative u v w bal _ ω m hm hlift,
    ?_, hface, ?_, hη⟩
  · rwa [← c.map_eq_boxMap u v w bal x, hval, he]
  · intro f hf
    exact c.coordinate_on_face x (by simpa only [Option.mem_def] using hf)

/-- Polynomial-size rational programs with positive denominators evaluate
the sign-box map and its derivatives on the free coordinates of any face. -/
theorem targetBoxRationalCircuits_spec :
    ∃ C : ℕ, ∀ {n : ℕ}, 2 ≤ n → ∀ (u v w : Equiv.Perm (Fin n))
      (bal : length w = length u + length v) (c : TargetChart n),
      ∃ (p : TargetRationalProgram c.Free)
        (out : Fin d[n] → Fin p.size) (Dout : Fin d[n] → c.Free → Fin p.size),
        p.size ≤ (n + 1) ^ C ∧ p.Valid c.domain ((n + 1) ^ C) ∧
        ∀ x ∈ c.domain,
          (∀ i, p.eval x (out i) = targetBoxMap c.negative u v w bal (c.coordinate x) i) ∧
          ∀ i j, p.eval x (Dout i j) =
            fderiv ℝ (targetBoxMap c.negative u v w bal) (c.coordinate x)
              (Pi.single j.val 1) i := by
  obtain ⟨_, _, C, hC⟩ := targetChartRationalCircuits_spec
  refine ⟨C, fun {n} hn u v w bal c => ?_⟩
  obtain ⟨p, out, Dout, hsize, hvalid, hp⟩ := hC hn u v w bal c
  refine ⟨p, out, Dout, hsize, hvalid, fun x hx => ?_⟩
  obtain ⟨hvalue, hderiv⟩ := hp x hx
  exact ⟨fun i => (hvalue i).trans (congrFun (c.map_eq_boxMap u v w bal x) i),
    fun i j => (hderiv i j).trans (congrFun (c.map_derivative_eq_boxMap u v w bal x j) i)⟩

end Sandwich
