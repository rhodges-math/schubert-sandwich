import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.ScaledOperands

/-! # A single factored bank for the two remainder terms and the left scale -/

namespace PolynomialSystems

open scoped Polynomial

/-- The factor selectors distinguish constants, operand coefficients, quotient coefficients and the
two scales in scaled row arithmetic. -/
inductive SturmScaledFactor
  | zero
  | one
  | leftCoefficient
  | rightCoefficient
  | quotientCoefficient
  | rowScale
  | inputScale

/-- The three outputs are the scaled left coefficient, the quotient product
coefficient, and the new denominator. -/
def sturmScaledFactor (power output term factor : ℕ) : SturmScaledFactor :=
  if output = 0 ∧ term = 0 then
    if factor = 0 then .rowScale else if factor = 1 then .leftCoefficient else .one
  else if output = 1 ∧ term ≤ power then
    if factor = 0 then .quotientCoefficient else if factor = 1 then .rightCoefficient else .one
  else if output = 2 ∧ term = 0 then
    if factor = 0 then .inputScale else if factor = 1 then .rowScale else .one
  else if factor = 0 then .zero else .one

/-- Interpret the selected factor as its constant, coefficient or scale in the coefficient ring. -/
noncomputable def SturmScaledFactor.value {R : Type*} [CommRing R] (t : SturmMatrixTag)
    (p r : R[X]) (leftScale : R) (capacity power term : ℕ) : SturmScaledFactor → R
  | .zero => 0
  | .one => 1
  | .leftCoefficient => p.coeff power
  | .rightCoefficient => r.coeff (power - term)
  | .quotientCoefficient => t.rowValue p r capacity term
  | .rowScale => t.rowValue p r capacity (capacity - 1)
  | .inputScale => leftScale

end PolynomialSystems

namespace RelativizedClasses

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

open Complexity PolynomialSystems

/-- A coefficient past the univariate input bound contributes zero. -/
def sturmScaledCoefficientGate (q : ℕ) (t : SturmMatrixTag) (count ec width : ℕ)
    (right : Bool) (power bit : ℕ) : AddressedGate :=
  if power < count then sturmSavedBlockGate q t count ec width (if right then count + power
    else power) bit
  else .constant false

/-- The gate reading a coefficient from either scaled operand is computable in polynomial time. -/
theorem sturmScaledCoefficientGate_directory {q count ec width power bit : List Bool → ℕ}
    {t : List Bool → SturmMatrixTag} (hq : UnaryFn q)
    (hQ : FPPred (fun x => (t x).quotient = true))
    (hm : DirectoryNat (fun x => (t x).leftDegree))
    (hn : DirectoryNat (fun x => (t x).rightDegree))
    (hj : DirectoryNat (fun x => (t x).candidate))
    (hc : DirectoryNat count) (he : DirectoryNat ec) (hw : DirectoryNat width)
    (right : Bool) (hp : DirectoryNat power) (hb : DirectoryNat bit) :
    DirectoryGate (fun x => sturmScaledCoefficientGate (q x) (t x) (count x) (ec x) (width x)
      right (power x) (bit x)) := by
  cases right
  · exact .branch (hp.lt hc) (sturmSavedBlockGate_directory hq hQ hm hn hj hc he hw hp hb)
      (.constant false)
  · exact .branch (hp.lt hc) (sturmSavedBlockGate_directory hq hQ hm hn hj hc he hw (hc.add hp) hb)
      (.constant false)

/-- Every factor comes from the saved operands or the computed triangular rows. -/
def sturmScaledFactorGate (q : ℕ) (t : SturmMatrixTag)
    (count ec width power output term factor bit : ℕ) : AddressedGate :=
  match sturmScaledFactor power output term factor with
  | .zero => .constant false
  | .one => .constant (decide (bit = 0))
  | .leftCoefficient => sturmScaledCoefficientGate q t count ec width false power bit
  | .rightCoefficient => sturmScaledCoefficientGate q t count ec width true (power - term) bit
  | .quotientCoefficient => sturmComputedRowGate q term bit
  | .rowScale => sturmComputedRowGate q (2 ^ q - 1) bit
  | .inputScale => sturmSavedBlockGate q t count ec width (2 * count) bit

/-- The gate selecting one factor of a scaled product term has a polynomial-time directory. -/
theorem sturmScaledFactorGate_directory {q count ec width power output term factor bit
    : List Bool → ℕ}
    {t : List Bool → SturmMatrixTag} (hq : UnaryFn q)
    (hQ : FPPred (fun x => (t x).quotient = true))
    (hm : DirectoryNat (fun x => (t x).leftDegree))
    (hn : DirectoryNat (fun x => (t x).rightDegree))
    (hj : DirectoryNat (fun x => (t x).candidate))
    (hc : DirectoryNat count) (he : DirectoryNat ec) (hw : DirectoryNat width)
    (hp : DirectoryNat power) (ho : DirectoryNat output) (ht : DirectoryNat term)
    (hf : DirectoryNat factor) (hb : DirectoryNat bit) :
    DirectoryGate (fun x => sturmScaledFactorGate (q x) (t x) (count x) (ec x) (width x)
      (power x) (output x) (term x) (factor x) (bit x)) := by
  let N := DirectoryNat.twoPow hq
  let zero := DirectoryGate.constant false
  let one := DirectoryGate.test (hb.eq (.constant 0))
  let P := sturmScaledCoefficientGate_directory hq hQ hm hn hj hc he hw false hp hb
  let R := sturmScaledCoefficientGate_directory hq hQ hm hn hj hc he hw true (hp.sub ht) hb
  let Q := sturmComputedRowGate_directory hq ht hb
  let D := sturmComputedRowGate_directory hq (N.sub (.constant 1)) hb
  let S := sturmSavedBlockGate_directory hq hQ hm hn hj hc he hw ((DirectoryNat.constant
    2).mul hc) hb
  let factorGate := fun {f g : List Bool → AddressedGate} (u : DirectoryGate f)
    (v : DirectoryGate g) =>
    DirectoryGate.branch (hf.eq (.constant 0)) u (.branch (hf.eq (.constant 1)) v one)
  let h0 := (ho.eq (.constant 0)).and (ht.eq (.constant 0))
  let h1 := (ho.eq (.constant 1)).and (ht.le hp)
  let h2 := (ho.eq (.constant 2)).and (ht.eq (.constant 0))
  have h := DirectoryGate.branch h0 (factorGate D P) (.branch h1 (factorGate Q R)
    (.branch h2 (factorGate S D) (.branch (hf.eq (.constant 0)) zero one)))
  exact h.equal fun x => by
    unfold sturmScaledFactorGate sturmScaledFactor
    split_ifs <;> simp [*]

/-- Evaluate all scaled row terms by computing their polynomial products and adding by output
slot. -/
abbrev sturmScaledProducts (q : ℕ) (t : SturmMatrixTag) (count ec width power : ℕ)
    : LayerSchedule :=
  polynomialProductSums (sturmScaledArithmeticFrame q t count ec width) q
    (polynomialProductFactorRoute q (sturmScaledFactorGate q t count ec width power))

/-- The scaled product-and-sum schedule has a polynomial-time directory on the polynomial and
interpolation parameters. -/
theorem sturmScaledProductsDirectory {q count ec width power : List Bool → ℕ}
    {t : List Bool → SturmMatrixTag} (hq : UnaryFn q)
    (hQ : FPPred (fun x => (t x).quotient = true))
    (hm : DirectoryNat (fun x => (t x).leftDegree))
    (hn : DirectoryNat (fun x => (t x).rightDegree))
    (hj : DirectoryNat (fun x => (t x).candidate))
    (hc : DirectoryNat count) (he : DirectoryNat ec) (hw : DirectoryNat width)
    (hp : DirectoryNat power) :
    LayerDirectory (fun x => sturmScaledProducts (q x) (t x) (count x) (ec x) (width x)
      (power x)) := by
  apply polynomialProductSumsDirectory (sturmScaledInputDirectory hq hQ hm hn hj hc he hw) hq
  apply polynomialProductFactorDirectory hq
  intro shape output term factor bit hs ho ht hf hb
  exact sturmScaledFactorGate_directory (hq.comp hs) (hQ.comp hs) (hm.comp hs) (hn.comp hs)
    (hj.comp hs) (hc.comp hs) (he.comp hs) (hw.comp hs) (hp.comp hs) ho ht hf hb

end RelativizedClasses

/-! # Exact factor routing for the final cleared sign test -/

namespace RelativizedClasses

open PolynomialSystems
open scoped Polynomial


/-- With both input degrees in range, the gate reads the exact radix-encoded coefficient bit on the
selected side. -/
theorem sturmScaledCoefficientGate_eval {q vars : ℕ} (base count : ℕ) (t : SturmMatrixTag)
    (ec width : ℕ) (p r : (Coeff vars)[X]) (leftScale : Coeff vars)
    (hp : p.natDegree < count) (hr : r.natDegree < count) (right : Bool) (power : ℕ)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let S := sturmScaledArithmeticFrame q t count ec width
    (sturmScaledCoefficientGate q t count ec width right power bit.val).eval
      (S.contents (sturmScaledInputs base count t ec width p r leftScale) S.depth) =
      polynomialPrefixBits (radixWordPolynomial base (if right then r.coeff power else p.coeff
        power)) bit := by
  intro S
  unfold sturmScaledCoefficientGate
  by_cases h : power < count
  · rw [ite_eq_left h]
    cases right
    · have hblock : power < 2 * count := by omega
      let k : Fin (2 * count + 1) := ⟨power, by omega⟩
      have hRead := sturmSavedBlockGate_eval base count t ec width p r leftScale k bit
      change (sturmSavedBlockGate q t count ec width power bit.val).eval
        (S.contents (sturmScaledInputs base count t ec width p r leftScale) S.depth) =
          polynomialPrefixBits (radixWordPolynomial base
            (if power < 2 * count then if power < count then p.coeff power else r.coeff
              (power - count)
             else leftScale)) bit at hRead
      rw [ite_eq_left hblock, ite_eq_left h] at hRead
      exact hRead
    · have hblock : count + power < 2 * count := by omega
      have hn : ¬ count + power < count := by omega
      let k : Fin (2 * count + 1) := ⟨count + power, by omega⟩
      have hRead := sturmSavedBlockGate_eval base count t ec width p r leftScale k bit
      change (sturmSavedBlockGate q t count ec width (count + power) bit.val).eval
        (S.contents (sturmScaledInputs base count t ec width p r leftScale) S.depth) =
          polynomialPrefixBits (radixWordPolynomial base
            (if count + power < 2 * count then
               if count + power < count then p.coeff (count + power) else r.coeff (count +
                 power - count)
             else leftScale)) bit at hRead
      rw [ite_eq_left hblock, ite_eq_right hn, Nat.add_sub_cancel_left] at hRead
      exact hRead
  · rw [ite_eq_right h, AddressedGate.eval]
    have hp0 : p.coeff power = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_le
      (by omega))
    have hr0 : r.coeff power = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hr.trans_le
      (by omega))
    rw [hp0, hr0, ite_self, sturmPrefix_zero]

/-- With valid interpolation bounds, the factor gate returns the exact radix-encoded bit of the
selected symbolic factor. -/
theorem sturmScaledFactorGate_eval {q vars sampleBits : ℕ} (hq : 0 < q) (base count : ℕ)
    (t : SturmMatrixTag) (ht : t.order + 1 ≤ 2 ^ q)
    (hb : 1 < base) (heCount : base ^ vars + 1 ≤ 2 ^ q)
    (p r : (Coeff vars)[X]) (leftScale : Coeff vars) (hp : p.natDegree < count)
      (hr : r.natDegree < count)
    (hGrid : SturmGridBounds base t p r sampleBits)
    (hw : fixedScaleDivisionCapacity (integerGridDeterminantWidth (base ^ vars) sampleBits + 1)
      (integerGridDeterminantWidth (base ^ vars) sampleBits) < 2 ^ q)
    (power : ℕ) (output term factor : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let S := sturmScaledArithmeticFrame q t count ec width
    (sturmScaledFactorGate q t count ec width power output.val term.val factor.val bit.val).eval
      (S.contents (sturmScaledInputs base count t ec width p r leftScale) S.depth) =
      polynomialPrefixBits (radixWordPolynomial base
        ((sturmScaledFactor power output.val term.val factor.val).value t p r leftScale
          (2 ^ q) power term.val)) bit := by
  intro ec width S
  unfold sturmScaledFactorGate
  cases sturmScaledFactor power output.val term.val factor.val with
  | zero => exact (sturmPrefix_zero (vars := vars) base bit).symm
  | one => exact (sturmPrefix_one (vars := vars) base bit).symm
  | leftCoefficient =>
    exact sturmScaledCoefficientGate_eval base count t ec width p r leftScale hp hr false power bit
  | rightCoefficient =>
    exact sturmScaledCoefficientGate_eval base count t ec width p r leftScale hp hr true
      (power - term.val) bit
  | quotientCoefficient =>
    exact sturmComputedRowGate_eval hq base count t ht hb heCount p r leftScale hp hr hGrid
      hw term bit
  | rowScale =>
    let i : Fin (2 ^ q) := ⟨2 ^ q - 1, Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩
    exact sturmComputedRowGate_eval hq base count t ht hb heCount p r leftScale hp hr hGrid hw i bit
  | inputScale =>
    let k : Fin (2 * count + 1) := ⟨2 * count, Nat.lt_succ_self _⟩
    have h := sturmSavedBlockGate_eval base count t ec width p r leftScale k bit
    change (sturmSavedBlockGate q t count ec width (2 * count) bit.val).eval
      (S.contents (sturmScaledInputs base count t ec width p r leftScale) S.depth) =
        polynomialPrefixBits (radixWordPolynomial base
          (if 2 * count < 2 * count then
             if 2 * count < count then p.coeff (2 * count) else r.coeff (2 * count - count)
           else leftScale)) bit at h
    rw [ite_eq_right (lt_irrefl _)] at h
    exact h

end RelativizedClasses

/-! # The three products needed for the cleared remainder coefficient -/

namespace PolynomialSystems

open scoped Polynomial BigOperators

variable {R : Type*} [CommRing R]

/-- Sum the products of the selected factors for a given scaled arithmetic output. -/
noncomputable def sturmScaledProductValue (t : SturmMatrixTag) (p r : R[X]) (leftScale : R)
    (capacity power output : ℕ) : R :=
  ∑ term ∈ Finset.range capacity, ∏ factor ∈ Finset.range capacity,
    (sturmScaledFactor power output term factor).value t p r leftScale capacity power term

private theorem scaledProduct_two (t : SturmMatrixTag) (p r : R[X]) (leftScale : R)
    {N power output term : ℕ} (hN : 1 < N) (a b : SturmScaledFactor)
    (h : ∀ f, sturmScaledFactor power output term f = if f = 0 then a else if f = 1 then b
      else .one) :
    (∏ f ∈ Finset.range N, (sturmScaledFactor power output term f).value t p r leftScale N
      power term) =
      a.value t p r leftScale N power term * b.value t p r leftScale N power term := by
  rw [← prod_sturm_two hN]
  apply Finset.prod_congr rfl
  intro f _
  rw [h f]
  split_ifs <;> rfl

private theorem scaledProduct_zero (t : SturmMatrixTag) (p r : R[X]) (leftScale : R)
    {N power output term : ℕ} (hN : 0 < N)
    (h : ∀ f, sturmScaledFactor power output term f = if f = 0 then .zero else .one) :
    (∏ f ∈ Finset.range N, (sturmScaledFactor power output term f).value t p r leftScale N power
      term) = 0 := by
  rw [← prod_sturm_first hN (0 : R)]
  apply Finset.prod_congr rfl
  intro f _
  rw [h f]
  split_ifs <;> rfl

/-- The first scaled product slot is the left coefficient times the last tagged row value. -/
theorem sturmScaledProductValue_left (t : SturmMatrixTag) (p r : R[X]) (leftScale : R)
    {N power : ℕ} (hN : 1 < N) :
    sturmScaledProductValue t p r leftScale N power 0 =
      t.rowValue p r N (N - 1) * p.coeff power := by
  let v := t.rowValue p r N (N - 1) * p.coeff power
  have h0 : 0 < N := by omega
  calc
    _ = ∑ term ∈ Finset.range N, if term = 0 then v else 0 := by
      unfold sturmScaledProductValue
      apply Finset.sum_congr rfl
      intro term _
      by_cases h : term = 0
      · rw [ite_eq_left h]
        exact scaledProduct_two t p r leftScale hN .rowScale .leftCoefficient (fun f => by
          simp [sturmScaledFactor, h])
      · rw [ite_eq_right h]
        exact scaledProduct_zero t p r leftScale h0 (fun f => by simp [sturmScaledFactor, h])
    _ = v := Finset.sum_ite_eq_of_mem' _ _ (fun _ => v) (Finset.mem_range.mpr h0)

/-- The third scaled product slot is the input left scale times the last tagged row value. -/
theorem sturmScaledProductValue_scale (t : SturmMatrixTag) (p r : R[X]) (leftScale : R)
    {N power : ℕ} (hN : 1 < N) :
    sturmScaledProductValue t p r leftScale N power 2 = leftScale * t.rowValue p r N (N - 1) := by
  let v := leftScale * t.rowValue p r N (N - 1)
  have h0 : 0 < N := by omega
  calc
    _ = ∑ term ∈ Finset.range N, if term = 0 then v else 0 := by
      unfold sturmScaledProductValue
      apply Finset.sum_congr rfl
      intro term _
      by_cases h : term = 0
      · rw [ite_eq_left h]
        exact scaledProduct_two t p r leftScale hN .inputScale .rowScale (fun f => by
          simp [sturmScaledFactor, h])
      · rw [ite_eq_right h]
        exact scaledProduct_zero t p r leftScale h0 (fun f => by simp [sturmScaledFactor, h])
    _ = v := Finset.sum_ite_eq_of_mem' _ _ (fun _ => v) (Finset.mem_range.mpr h0)

/-- The second scaled product slot is the convolution coefficient of the quotient and the right
polynomial. -/
theorem sturmScaledProductValue_product (t : SturmMatrixTag) (p r : R[X]) (leftScale : R)
    {N power : ℕ} (hN : 1 < N) (hp : power < N) :
    sturmScaledProductValue t p r leftScale N power 1 =
      ∑ e ∈ Finset.antidiagonal power, t.rowValue p r N e.1 * r.coeff e.2 := by
  let value := fun j => t.rowValue p r N j * r.coeff (power - j)
  calc
    _ = ∑ term ∈ Finset.range N, if term < power + 1 then value term else 0 := by
      unfold sturmScaledProductValue
      apply Finset.sum_congr rfl
      intro term _
      by_cases h : term < power + 1
      · rw [ite_eq_left h]
        exact scaledProduct_two t p r leftScale hN .quotientCoefficient .rightCoefficient
          (fun f => by
          simp [sturmScaledFactor, Nat.le_of_lt_succ h])
      · rw [ite_eq_right h]
        exact scaledProduct_zero t p r leftScale (by omega) (fun f => by
          simp [sturmScaledFactor, show ¬ term ≤ power by omega])
    _ = _ := by
      rw [sum_sturm_guard (by omega : power + 1 ≤ N),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => t.rowValue p r N i * r.coeff j)]

end PolynomialSystems
