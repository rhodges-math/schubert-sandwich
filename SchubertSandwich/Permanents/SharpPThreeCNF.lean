import SchubertSandwich.Permanents.MatrixCNFWrite
import SchubertSandwich.Permanents.BoundedCNFExtension

/-! # Parsimonious width-three formulas for polynomial witness counts

The tableau formula retains its declared variables. Padding initializes every extra
variable to false, and the width-three conversion adds uniquely forced gate outputs.
-/

namespace Permanents

open Complexity Complexity.SAT RelativizedClasses

/-- Each polynomial witness count has a parsimonious polynomial-time reduction to 3-CNF. -/
theorem sharpP_parsimonious_threeCNF {f : List Bool → ℕ} (hf : f ∈ SharpP) :
    ∃ write : List Bool → List Bool, write ∈ FP ∧
      ∀ input, ∃ (width : ℕ) (formula : CNF),
        write input = boundedCNFCode width formula ∧ CNFInWidth width formula ∧
          CNFThree formula ∧ countCNF width formula = f input := by
  obtain ⟨width, hW, F, hF, hcount⟩ := sharpP_parsimonious_formula hf
  let upper input := width input + (F input).encode.length + 1
  let padded input := extendCNFVariables (width input) (upper input) (F input)
  have hU : UnaryFn upper := (hW.add (UnaryFn.length hF)).add (UnaryFn.const 1)
  have hpad : (fun input => (padded input).encode) ∈ FP :=
    extendCNFVariables_encode_mem_FP hW hU hF
  let wire input := boundedCNFCode (upper input) (padded input)
  have hwire : wire ∈ FP := mem_FP_pair hU.mem_FP hpad
  refine ⟨threeCNFCode ∘ wire, mem_FP_comp hwire threeCNFCode_mem_FP, fun input => ?_⟩
  let result := threeCNFNormalize (upper input) (padded input)
  have hlegal : CNFInWidth (upper input) (padded input) := fun _ hc _ hl =>
    extendCNFVariables_var_lt (width input) (F input) hc hl
  have h := threeCNFNormalize_spec (upper input) (padded input) hlegal
  refine ⟨result.1, result.2, threeCNFCode_boundedCNFCode _ _, h.1, h.2.1, ?_⟩
  exact h.2.2.trans ((countCNF_extend (by dsimp only [upper]; omega) _).trans (hcount input))

end Permanents
