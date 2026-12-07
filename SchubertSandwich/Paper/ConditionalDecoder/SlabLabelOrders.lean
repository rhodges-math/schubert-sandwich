import SchubertSandwich.Paper.ConditionalDecoder.SlabSignAtoms
import SchubertSandwich.Paper.ConditionalDecoder.ChartFreeOrder

/-! # Fixed label orders for signed chart equations and their variables -/

namespace Sandwich

private def bitOrder : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val = 1
  left_inv b := by cases b <;> rfl
  right_inv i := by
    apply Fin.ext
    by_cases h : i.val = 1
    · simp only [h, decide_true, ite_true]
      rfl
    · have h0 : i.val = 0 := by have h₂ := i.isLt; omega
      simp [h0]

private def singletonOrder : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := Fin.ext (by have h := i.isLt; change 0 = i.val; omega)

/-- A slab variable is a chart coordinate, a normal coordinate, a slack or a gate. -/
def slabWireOrder {ι : Type*} {f d : ℕ} (free : ι ≃ Fin f) (p : TargetRationalProgram ι) :
    TargetSlabWires (d := d) p ≃ Fin ((f + (d + d)) + p.size) :=
  (((free.sumCongr finSumFinEquiv).trans finSumFinEquiv).sumCongr
    (Equiv.refl (Fin p.size))).trans finSumFinEquiv

/-- The choices of normal index and sign occupy consecutive two-element blocks. -/
def slabNormalOrder (d : ℕ) : Fin d × Bool ≃ Fin (d * 2) :=
  ((Equiv.refl (Fin d)).prodCongr bitOrder).trans finProdFinEquiv

/-- The gate equations are followed by the maximum equation and coordinate equations. -/
def slabEquationOrder (g d : ℕ) : (Fin g ⊕ (Unit ⊕ Fin d)) ≃ Fin (g + (1 + d)) :=
  ((Equiv.refl (Fin g)).sumCongr
    ((singletonOrder.sumCongr (Equiv.refl (Fin d))).trans finSumFinEquiv)).trans finSumFinEquiv

/-- Box, derivative and bin tests are indexed in separate consecutive blocks. -/
def slabWeakOrder {ι : Type*} {f : ℕ} (free : ι ≃ Fin f) (d : ℕ) :
    TargetSlabWeakIndex ι d ≃ Fin (f * 2 + (f * 2 + d * 3)) :=
  let signed := (free.prodCongr bitOrder).trans finProdFinEquiv
  (signed.sumCongr
    ((signed.sumCongr finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

/-- All signed alternatives precede the shared inequalities and the output equation. -/
def slabAtomOrder {ι : Type*} {f d : ℕ} (free : ι ≃ Fin f) (p : TargetRationalProgram ι) :
    TargetSlabAtomLabel p d ≃
      Fin (d * 2 * (p.size + (1 + d)) + (f * 2 + (f * 2 + d * 3) + 1)) :=
  let equations := ((slabNormalOrder d).prodCongr (slabEquationOrder p.size d)).trans
    finProdFinEquiv
  let shared := (((slabWeakOrder free d)).sumCongr singletonOrder).trans finSumFinEquiv
  (equations.sumCongr shared).trans finSumFinEquiv

end Sandwich
