import SchubertSandwich.Paper.ConditionalEndpointConstantRead
import SchubertSandwich.Paper.ConditionalEndpointFormulaSize
import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddressRead

/-! # Virtual literal tape of the endpoint elimination formula -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems

/-- The signed coefficient bit is immediate except for magnitude bits of a midpoint. -/
def endpointConstantSignedPlan {d L : ℕ} {ν : Type*} [DecidableEq ν]
    (wire : EndpointSlabConstant d → ν) (b start : ℕ)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (c : EndpointSlabConstant d)
    (term : ν →₀ ℕ) (bit : ℕ) : Bool ⊕ ℕ :=
  if term = 0 then
    match bit with
    | 0 => .inl false
    | j + 1 => c.bitPlan b start m j
  else if term = Finsupp.single (wire c) 1 then
    match bit with
    | 0 => .inl true
    | j + 1 => .inl (decide (b * targetRadiusExponent d L = j))
  else .inl false

/-- Interpret the bit plan with the one prefix-membership answer, when it is needed. -/
theorem endpointConstantSignedPlan_correct {d L b : ℕ} {ν : Type*} [DecidableEq ν]
    (hb : 0 < b) (wire : EndpointSlabConstant d → ν) (start : ℕ) (table : Fin L → Bool)
    (m : Fin d → Fin (targetRadiusExponent d L + 1)) (c : EndpointSlabConstant d)
    (term : ν →₀ ℕ) (bit : ℕ) : (by
    classical
    exact (endpointConstantSignedPlan wire b start m c term bit).elim id
        (fun r => decide (r ∈ endpointPrefixOracle start table)) =
      signedCoefficientBit ((c.equation wire b start table m).coeff term) bit) := by
  classical
  rw [c.equation_coeff]
  unfold endpointConstantSignedPlan
  by_cases h : term = 0
  · rw [ite_eq_left h, ite_eq_left h]
    cases bit with
    | zero => simp [signedCoefficientBit]
    | succ j => exact (c.bitPlan_correct hb start table m j).symm
  rw [ite_eq_right h, ite_eq_right h]
  by_cases h' : term = Finsupp.single (wire c) 1
  · rw [ite_eq_left h', ite_eq_left h']
    cases bit with
    | zero => simp [signedCoefficientBit, endpointDenominator]
    | succ j =>
        simp only [signedCoefficientBit, Int.natAbs_neg, Int.natAbs_natCast]
        exact (endpointDenominator_read b d L j).symm
  rw [ite_eq_right h', ite_eq_right h']
  cases bit <;> simp [signedCoefficientBit]

variable {ι : Type*} {f d L : ℕ} (p : TargetRationalProgram ι) (free : ι ≃ Fin f)

local notation "V" => (squaredSlabVars f p.size d + (d * 4 + 1))
local notation "N" => (d * 4 + 1 + (d * 2 * (p.size + (1 + d)) +
  (f * 2 + (f * 2 + d * 3) + 1)))

/-- The zero-table coefficient need only be used for atoms whose coefficients are static. -/
def endpointEliminationCoefficientPlan (literals : Fin p.size → ℚ) (lo : ι → ℤ)
    (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size) (pivot : Fin d) (full : Bool)
    (b start : ℕ) (m : Fin d → Fin (targetRadiusExponent d L + 1))
    (tag : EndpointSlabConstant d ⊕ TargetSlabAtomLabel p d) (slot bit : ℕ) : Bool ⊕ ℕ :=
  let wire := endpointSlabWireOrder (d := d) p free
  let term := denseMonomial (V + 1) 3 slot
  match tag with
  | .inl c => endpointConstantSignedPlan (fun a => wire (.inr (.inr (.inl a)))) b start m c
      term bit
  | .inr atom => .inl (signedCoefficientBit
      ((rename wire (endpointSlabAtom p literals lo out Dout pivot full atom)).coeff term) bit)

/-- Reading a coefficient requires the prefix oracle only for its midpoint numerator. -/
theorem endpointCoefficientPlan_correct (literals : Fin p.size → ℚ) (lo : ι → ℤ)
    (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size) (pivot : Fin d) (full : Bool)
    (b start : ℕ) (hb : 0 < b) (table : Fin L → Bool)
    (m : Fin d → Fin (targetRadiusExponent d L + 1))
    (tag : EndpointSlabConstant d ⊕ TargetSlabAtomLabel p d) (slot bit : ℕ) : (by
      classical
      exact (endpointEliminationCoefficientPlan p free literals lo out Dout pivot full b start m
        tag slot bit).elim id (fun r => decide (r ∈ endpointPrefixOracle start table)) =
          signedCoefficientBit ((rename (endpointSlabWireOrder p free)
            (endpointPolynomial p literals lo out Dout pivot full b start table m tag)).coeff
              (denseMonomial (V + 1) 3 slot)) bit) := by
  classical
  cases tag with
  | inl c =>
    simp only [endpointEliminationCoefficientPlan, endpointPolynomial,
      EndpointSlabConstant.equation, map_sub, map_mul, rename_C, rename_X]
    exact endpointConstantSignedPlan_correct hb _ start table m c _ _
  | inr atom => rfl

private def oneExistsFieldPlan {atoms : ℕ} (sign : Fin atoms → SignTest)
    (syntaxTree : SignFormula atoms) (coeff : Fin atoms → ℕ → ℕ → Bool ⊕ ℕ) :
    RealQELiteralAddress → Bool ⊕ ℕ :=
  fun field =>
  match field with
  | .relation i bit =>
    if hi : i < atoms then .inl ((signTag (sign ⟨i, hi⟩)).testBit bit) else .inl false
  | .coefficient i slot bit =>
    if hi : i < atoms then coeff ⟨i, hi⟩ slot bit else .inl false
  | .booleanNode i bit =>
    .inl (((syntaxTree.prefixNodeAt i).map (fun fields => prefixNodeBit fields bit)).getD false)

private theorem oneExistsFieldPlan_correct {vars atoms : ℕ}
    (poly : Fin atoms → MvPolynomial (Fin (vars + 1)) ℤ)
    (sign : Fin atoms → SignTest) (syntaxTree : SignFormula atoms)
    (coeff : Fin atoms → ℕ → ℕ → Bool ⊕ ℕ) (reply : ℕ → Bool)
    (hc : ∀ i slot bit, (coeff i slot bit).elim id reply =
      signedCoefficientBit ((poly i).coeff (denseMonomial (vars + 1) 3 slot)) bit)
    (field : RealQELiteralAddress) :
    (oneExistsFieldPlan sign syntaxTree coeff field).elim id reply =
      ((RealQEFormula.oneExists vars atoms poly sign syntaxTree).addressBit 2 field).getD
        false := by
  cases field with
  | booleanNode i bit => rfl
  | relation i bit =>
    by_cases hi : i < atoms <;>
      simp [oneExistsFieldPlan, RealQEFormula.addressBit, RealQEFormula.oneExists, hi]
  | coefficient i slot bit =>
    by_cases hi : i < atoms
    · change (oneExistsFieldPlan sign syntaxTree coeff (.coefficient i slot bit)).elim id reply =
        (if h : i < atoms then some (signedCoefficientBit
          ((poly ⟨i, h⟩).coeff (denseMonomial (vars + 1) 3 slot)) bit) else none).getD false
      simpa only [oneExistsFieldPlan, dite_eq_left hi, Option.getD_some] using hc ⟨i, hi⟩ slot bit
    · simp [oneExistsFieldPlan, RealQEFormula.addressBit, RealQEFormula.oneExists, hi]

private abbrev endpointReadSign : Fin N → SignTest :=
  Sum.elim (fun _ => .eq) (endpointSlabAtomSign p) ∘ (endpointSlabAtomOrder (d := d) p free).symm

private theorem planInputWord (F : RealQEFormula) (width address : ℕ)
    (plan : RealQELiteralAddress → Bool ⊕ ℕ) (reply : ℕ → Bool)
    (correct : ∀ field, (plan field).elim id reply = (F.addressBit 2 field).getD false) :
    (((F.shape 2 width).literalAddress address).elim (Sum.inl false) plan).elim id reply =
      (F.inputWord 2 width)[address]?.getD false := by
  rw [RealQEFormula.inputWord_getElem?_eq_indexed, RealQEFormula.indexedInputBit]
  cases (F.shape 2 width).literalAddress address with
  | none => rfl
  | some field => exact correct field

end Sandwich
