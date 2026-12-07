import SchubertSandwich.Paper.ConditionalEndpointFormulaSize
import SchubertSandwich.Paper.ConditionalEndpointProjection
import SchubertSandwich.Paper.ConditionalEndpointRoot
import SchubertSandwich.Paper.ConditionalDecoder.TargetPhysicalChart
import SchubertSandwich.Paper.ConditionalBox.BoxIntervalTheorem
import SchubertSandwich.Paper.TargetPrefix.Intervals
import SchubertSandwich.AlgebraicAlgorithms.Renegar.UniformComplete

/-! # Bounded indices for the approximant of each projected component -/

namespace Sandwich

open PolynomialSystems RelativizedClasses Schubert.FinPermutation Set

local notation "d[" n "]" => (2 * (n * n))

private theorem endpointIndexWidth_le {n ell geometry power : ℕ} (hn : 2 ≤ n) (hell : 0 < ell)
    (hgeom : geometry ≤ (n + 2) ^ 27) : geometry ^ power ≤ (n + ell) ^ (54 * power) := by
  have hbase : n + 2 ≤ (n + ell) ^ 2 := by
    have h := Nat.mul_le_mul (show n + 1 ≤ n + ell by omega) (show n + 1 ≤ n + ell by omega)
    nlinarith
  calc
    _ ≤ ((n + 2) ^ 27) ^ power := Nat.pow_le_pow_left hgeom power
    _ ≤ (((n + ell) ^ 2) ^ 27) ^ power := Nat.pow_le_pow_left (Nat.pow_le_pow_left hbase 27) power
    _ = _ := by rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc]

/-- For each component, the short polynomial and root indices select the dyadic approximant
with the accuracy required by Lemma 6.27. -/
theorem conditionalEndpointIndices :
    ∃ (geometryPower resourcePower : ℕ) (family : ParallelBitFamily), LogSpaceUniform family ∧
    ∀ {n ell b start : ℕ}, 2 ≤ n → 0 < ell → Nat.clog 2 (100 * n) + 4 ≤ b →
      let L := 2 ^ ell
      1 ≤ start → start ≤ L →
      ∀ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
        (chart : TargetChart n) (table : Fin L → Bool)
        (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)),
        (∃ i, (m i).val = 0) →
        ∀ pivot ∈ (targetScoreOrder (fun i => (m i).val) start).head?,
        let τ := encodedTargetRadius b d[n] L
        let J := (targetPrefixSlab b start table m pivot).admissibleProjection chart
          (chart.map u v w bal) τ
        let width := endpointCoefficientWidth b d[n] L 4
        ∃ (p : TargetRationalProgram chart.Free) (literals : RationalProgramLiterals p)
          (out : Fin d[n] → Fin p.size) (Dout : Fin d[n] → chart.Free → Fin p.size)
          (output : RealQEOutput),
          let source := targetDecoderMachineWord n L (targetDecoderAdvice ![u, v, w] chart m []) []
          let F := endpointEliminationFormula p chart.freeOrder literals.literal
            (compiledChartLower chart) out Dout pivot chart.face.isNone b start table m
          TargetSlabReadback source p chart.freeOrder literals (compiledChartLower chart) out Dout
            m ∧
          F.blocks.length = 1 ∧ F.Fits 2 width ∧ F.geometrySize 2 + 2 ≤ (n + 2) ^ 27 ∧
          (∀ y, F.holds y ↔ y ∈ J) ∧ output.Represents F ∧
          let circuit := family (F.shape 2 width).wire
          let factor := 2 ^ ((F.geometrySize 2 + 2) ^ geometryPower)
          let resource := F.geometrySize 2 + (width + 2).size + 2
          let bits := F.inputWord 2 width
          circuit.depth ≤ resource ^ resourcePower ∧
          circuit.width ≤ 2 ^ (resource ^ resourcePower) ∧
          RenegarOutputBounds output factor width ∧
          (∃ len : bits.length = circuit.literalCount,
            List.ofFn (fun i => circuit.eval (fun j => bits.get (Fin.cast len.symm j)) i) =
              output.outputWord factor width) ∧
          ∀ y ∈ J, ∃ i : Fin output.flatten.length,
            i.val.size ≤ (n + ell) ^ (54 * geometryPower) ∧
            let p := (output.flatten.get i).polynomial
            ∃ (nonzero : p ≠ 0)
              (fits : ∀ j, integerMagnitudeWidth (p.coeff j) ≤ (width + 1) * factor),
              let μ := b * d[n] * L + 6
              let data := endpointRootData p nonzero ((width + 1) * factor) μ fits
              ∃ r : Fin data.degree, r.val.size ≤ (n + ell) ^ (54 * geometryPower) ∧
                let e := (data.neffRealNumerators r).1
                |(e : ℝ) / (2 : ℝ) ^ (μ + 2) - sInf (connectedComponentIn J y)| ≤
                  1 / (2 : ℝ) ^ (b * d[n] * L + 5) := by
  classical
  obtain ⟨gp, rp, family, directory, eliminate⟩ :=
    Schubert.renegarUniformQuantifierElimination 1
  obtain ⟨_, _, components⟩ := targetAdmissibleBoxComponents_spec
  refine ⟨gp, rp, family, directory, ?_⟩
  intro n ell b start hn hell hb L hs₀ hs u v w bal chart table m nonzero pivot hpivot
    τ J width
  let triple : Fin 3 → Equiv.Perm (Fin n) := ![u, v, w]
  obtain ⟨p, lits, out, Dout, hsize, valid, rep, readback⟩ :=
    targetPhysicalChart_exists hn triple bal chart
  have hd : 2 ≤ d[n] := by nlinarith
  have hL : 2 ≤ L := Nat.pow_le_pow_right Nat.zero_lt_two hell
  have hτ : 0 < τ := pow_pos (targetRadix_pos b) _
  obtain ⟨_, _, _, _, _, hm⟩ := targetPrefixScore_spec hd hs m nonzero pivot hpivot
  have hbox := targetPrefixSlab_valid b start table m pivot hm
  let lower := compiledChartLower chart
  have hLower (j : chart.Free) : (lower j).natAbs ≤ 1 := by
    unfold lower compiledChartLower
    split <;> decide
  have hValid : p.Valid (Icc (fun j => (lower j : ℝ)) 1) 4 := by
    intro j
    have h := valid j
    cases gate : p.gate j <;> simp only [gate] at h ⊢
    all_goals first | exact h | exact fun x _ => h x (Set.mem_univ x)
  have ha (j : Fin d[n]) : targetPrefix b (targetCoordinateNumber j) start table ≤ 1 := by
    have ht := (targetPrefix_tail_le (by omega : 0 < b) hs₀ table j).1
    have hz := ((encodedTargetInBox_spec hn hL hb table).1 j).2
    have hr : targetRadix b ≤ 1 / 2 :=
      (targetRadix_antitone (by omega : 1 ≤ b)).trans_eq (by norm_num [targetRadix])
    linarith
  have hl := lits.width_of_valid valid
  let F := endpointEliminationFormula p chart.freeOrder lits.literal lower out Dout pivot
    chart.face.isNone b start table m
  have fit : F.Fits 2 width := endpointEliminationFormula_fits p chart.freeOrder lits.literal hl
    lower hLower out Dout pivot chart.face.isNone b start hs table ha m
  have geom : F.geometrySize 2 + 2 ≤ (n + 2) ^ 27 :=
    endpointEliminationFormula_geometry hn chart.freeCount_le p chart.freeOrder hsize lits.literal
      lower out Dout pivot chart.face.isNone b start table m
  have same (y : ℝ) : F.holds y ↔ y ∈ J :=
    endpointEliminationFormula_projection chart p chart.freeOrder lits.literal (fun j r h =>
      (hl j r h).1) lower (compiledChartLower_domain chart).symm (chart.map u v w bal)
      out Dout b start hs table m pivot hbox hValid rep y
  obtain ⟨depth, gates, output, len, hOutput, bounds, evaluate⟩ := eliminate F 2 width le_rfl fit
  refine ⟨p, lits, out, Dout, output, readback m [] [], rfl, fit, geom, same, hOutput, depth,
    gates, bounds, ⟨len, evaluate⟩, ?_⟩
  intro y hy
  obtain ⟨a, c, order, hcomponent, _⟩ := (components hn u v w bal chart _ hbox hτ).2 y hy
  obtain ⟨i, hi, hp, hw, r, hr, approx⟩ := conditionalEndpointRoot b d[n] L output bounds
    (fun x => (hOutput x).trans (same x)) order hcomponent
  have hx : (F.geometrySize 2 + 2) ^ gp ≤ (n + ell) ^ (54 * gp) :=
    endpointIndexWidth_le hn hell geom
  exact ⟨i, hi.trans hx, hp, hw, r, hr.trans hx, approx⟩

end Sandwich
