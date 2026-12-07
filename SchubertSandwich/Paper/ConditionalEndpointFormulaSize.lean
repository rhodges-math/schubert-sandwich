import SchubertSandwich.Paper.ConditionalEndpointCoefficientBounds
import SchubertSandwich.Paper.ConditionalDecoder.AdmissibleSlabFormula

/-! # The rank and table length bounds on the input shape -/

namespace Sandwich

open PolynomialSystems Complexity MvPolynomial

local notation "d[" n "]" => (2 * (n * n))

private theorem endpointSlabSyntax_size {ι : Type*} {d f : ℕ} (p : TargetRationalProgram ι)
    (free : ι ≃ Fin f) :
    (endpointSlabSyntax (d := d) p free).size =
      2 * (d * 4 + 1) + 2 + (squaredSlabQueryShape f p.size d 0).formulaSize := by
  rw [endpointSlabSyntax, SignFormula.size, SignFormula.conjoin_size, List.length_ofFn,
    orderedSlabSyntax_size]
  simp only [squaredSlabQueryShape, slabQueryShape]
  omega

/-- Adding the constant wires changes only the counts of variables, atoms and syntax nodes. -/
def endpointSlabQueryShape (free gates d width : ℕ) : RealQEShape :=
  let prior := squaredSlabQueryShape free gates d width
  let constants := d * 4 + 1
  { prior with
    blocks := [(.exists', squaredSlabVars free gates d + constants)]
    atomCount := constants + prior.atomCount
    formulaSize := 2 * constants + 2 + prior.formulaSize }

/-- The shape can be written before asking for any coefficient of the prefix. -/
theorem endpointEliminationFormula_shape {ι : Type*} {f d L : ℕ}
    (p : TargetRationalProgram ι) (free : ι ≃ Fin f) (literals : Fin p.size → ℚ) (lo : ι → ℤ)
    (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size) (pivot : Fin d) (full : Bool)
    (b start : ℕ) (table : Fin L → Bool) (m : Fin d → Fin (targetRadiusExponent d L + 1))
    (width : ℕ) :
    (endpointEliminationFormula p free literals lo out Dout pivot full b start table m).shape
      2 width = endpointSlabQueryShape f p.size d width := by
  unfold RealQEFormula.shape endpointEliminationFormula endpointSlabQueryShape
  dsimp only [RealQEFormula.oneExists]
  rw [endpointSlabSyntax_size]
  rfl

/-- The literal tape header is polynomial-time computable from its short parameters. -/
theorem endpointSlabShape_wire_mem_FP {F G D W : List Bool → ℕ}
    (hf : UnaryFn F) (hg : UnaryFn G) (hd : UnaryFn D) (hw : (fun x => (W x).bits) ∈ FP) :
    (fun x => (endpointSlabQueryShape (F x) (G x) (D x) (W x)).wire) ∈ FP := by
  obtain ⟨vars, atoms, nodes⟩ := squaredSlabShape_sizes_unary (W := W) hf hg hd
  let constants := (hd.mul (.const 4)).add (.const 1)
  let hv := vars.add constants
  let ha := constants.add atoms
  let hs := (((UnaryFn.const 2).mul constants).add (.const 2)).add nodes
  refine mem_FP_of_eq (qeOneExistsShapeWire_mem_FP (bits_mem_FP hv) (bits_mem_FP ha)
    (constFn_mem_FP (2 : ℕ).bits) hw (bits_mem_FP hs)) fun x => ?_
  simp only [Nat.fromBitsLE_bits]
  rfl

/-- Polynomial arithmetic programs give rank-polynomial geometry, independently of the table. -/
theorem endpointEliminationFormula_geometry {ι : Type*} {n f L : ℕ}
    (hn : 2 ≤ n) (hf : f ≤ d[n]) (p : TargetRationalProgram ι) (free : ι ≃ Fin f)
    (hsize : p.size ≤ (1 + 8 * f) * (512 * (n + 1) ^ 5))
    (literals : Fin p.size → ℚ) (lo : ι → ℤ) (out : Fin d[n] → Fin p.size)
    (Dout : Fin d[n] → ι → Fin p.size) (pivot : Fin d[n]) (full : Bool)
    (b start : ℕ) (table : Fin L → Bool) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)) :
    (endpointEliminationFormula p free literals lo out Dout pivot full b start table m
      ).geometrySize 2 + 2 ≤ (n + 2) ^ 27 := by
  let prior := squaredChartSlabFormula (d := d[n]) p free (fun _ => 0)
  let F := endpointEliminationFormula p free literals lo out Dout pivot full b start table m
  have hprior := squaredSlabFormula_geometry_le hn hf p free hsize (fun _ => 0)
  change prior.geometrySize 2 ≤ _ at hprior
  have geom (Q : RealQEFormula) : Q.geometrySize 2 =
      quantifiedVariableCount (Q.shape 2 0).blocks + (Q.shape 2 0).atomCount +
        (Q.shape 2 0).formulaSize + 3 := by
    unfold RealQEFormula.geometrySize RealQEFormula.shape
    ring
  have hchange : F.geometrySize 2 + 2 = prior.geometrySize 2 + (4 * (d[n] * 4 + 1) + 4) := by
    rw [geom F, geom prior]
    rw [endpointEliminationFormula_shape, squaredChartSlabFormula_shape]
    simp only [endpointSlabQueryShape, squaredSlabQueryShape, quantifiedVariableCount, Nat.add_zero]
    omega
  have hpow : 64 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega : 4 ≤ n + 2) 3
  have hn' : 0 < n + 2 := by omega
  have hmore : 4 * (d[n] * 4 + 1) + 4 ≤ (n + 2) ^ 26 := by
    calc
      _ ≤ 64 * (n + 2) ^ 2 := by nlinarith
      _ ≤ (n + 2) ^ 3 * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hpow
      _ = (n + 2) ^ 5 := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right hn' (by decide)
  rw [hchange, pow_succ]
  have hprior' := hprior.trans (Nat.pow_le_pow_left (by omega : n + 1 ≤ n + 2) 26)
  have hboth := Nat.add_le_add hprior' hmore
  exact hboth.trans (by
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ (by omega))

end Sandwich
