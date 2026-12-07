import SchubertSandwich.Permanents.CircuitCookLevinFormula

/-! # Direct addresses for a rectangular formula

The conjunction pass is indexed by a row and its input. The disjunction
pass reads one conjunction output. A final copy completes the block.
-/

namespace Permanents

open Complexity.SAT

/-- The left input of the gate at an offset within a rectangular formula block. -/
def circuitFormulaLeft (width termWidth rows : ℕ) (one zero : Lit) (index : ℕ) : Lit :=
  if index < rows * termWidth then
    if index % termWidth = 0 then circuitComplement one else ⟨true, width + index - 1⟩
  else if index < rows * termWidth + rows then
    if index = rows * termWidth then zero else ⟨true, width + index - 1⟩
  else
    ⟨true, width + rows * termWidth + rows - 1⟩

/-- The right input of the gate at an offset within a rectangular formula block. -/
def circuitFormulaRight (width termWidth rows : ℕ)
    (atom : ℕ → ℕ → Lit) (index : ℕ) : Lit :=
  if index < rows * termWidth then
    circuitComplement (atom (index / termWidth) (index % termWidth))
  else if index < rows * termWidth + rows then
    ⟨false, width + (index - rows * termWidth + 1) * termWidth - 1⟩
  else
    ⟨true, width + rows * termWidth + rows - 1⟩

/-- The arithmetic wire addresses give every gate of the rectangular block. -/
theorem circuitFormula_get (width termWidth : ℕ) (one zero : Lit)
    (terms : List (List Lit)) (hpos : 0 < termWidth) (hrows : 0 < terms.length)
    (hsize : ∀ term ∈ terms, term.length = termWidth)
    (atom : ℕ → ℕ → Lit)
    (hatom : ∀ (row : Fin terms.length) (col : Fin termWidth),
      terms[row.val][col.val]? = some (atom row.val col.val))
    (index : ℕ) (hi : index < terms.length * termWidth + terms.length + 1) :
    (circuitFormula width one zero terms)[index]? =
      some (CircuitGate.or
        (circuitFormulaLeft width termWidth terms.length one zero index)
        (circuitFormulaRight width termWidth terms.length atom index)) := by
  let pass := circuitDNF width one zero terms
  have hlen : pass.1.length = terms.length * termWidth + terms.length :=
    circuitDNF_uniform_length width one zero terms termWidth hsize
  change (pass.1 ++ [CircuitGate.or pass.2 pass.2])[index]? = _
  by_cases hAnd : index < terms.length * termWidth
  · have hbefore : index < pass.1.length := by rw [hlen]; omega
    rw [List.getElem?_append_left hbefore]
    have hrow : index / termWidth < terms.length :=
      (Nat.div_lt_iff_lt_mul hpos).mpr hAnd
    have hcol : index % termWidth < termWidth := Nat.mod_lt _ hpos
    have hterm := hsize terms[index / termWidth] (List.getElem_mem hrow)
    have hcol' : index % termWidth < terms[index / termWidth].length := by rwa [hterm]
    have hval := hatom ⟨index / termWidth, hrow⟩ ⟨index % termWidth, hcol⟩
    have hv : terms[index / termWidth][index % termWidth] = atom (index / termWidth)
        (index % termWidth) := by
      rw [List.getElem?_eq_getElem hcol'] at hval
      exact Option.some.inj hval
    have hg := circuitDNF_conjunction_gate width one zero terms termWidth hsize
      (index / termWidth) (index % termWidth) hrow hcol
    rw [circuitAnd_gate _ _ _ _ hcol', hv] at hg
    simp only [circuitFormulaLeft, circuitFormulaRight, ite_eq_left hAnd]
    simpa only [Nat.add_assoc, Nat.div_add_mod' index termWidth] using hg
  · by_cases hOr : index < terms.length * termWidth + terms.length
    · have hbefore : index < pass.1.length := by rwa [hlen]
      rw [List.getElem?_append_left hbefore]
      let row := index - terms.length * termWidth
      have hr : row < terms.length := by dsimp only [row]; omega
      have hindex : terms.length * termWidth + row = index := by dsimp only [row]; omega
      have hzero : row = 0 ↔ index = terms.length * termWidth := by dsimp only [row]; omega
      have hg := circuitDNF_disjunction_gate width one zero terms termWidth hpos hsize row hr
      simp only [circuitFormulaLeft, circuitFormulaRight, ite_eq_right hAnd, ite_eq_left hOr]
      simpa only [Nat.add_assoc, hindex, hzero, row] using hg
    · have hindex : index = terms.length * termWidth + terms.length := by omega
      subst index
      have hout : pass.2 = ⟨true, width + terms.length * termWidth + terms.length - 1⟩ :=
        circuitDNF_uniform_output width one zero terms termWidth hsize hrows
      rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self,
        List.getElem?_cons_zero, hout]
      simp only [circuitFormulaLeft, circuitFormulaRight, ite_eq_right hAnd,
        ite_eq_right hOr]

end Permanents
