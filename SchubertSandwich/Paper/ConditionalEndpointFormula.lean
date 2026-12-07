import SchubertSandwich.Paper.ConditionalEndpointAtoms
import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.Formula

/-! # A one-block elimination formula with a free endpoint coordinate -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems

/-- Four dyadic fields per normal bin and prefix interval, followed by the common tolerance. -/
def endpointConstantOrder (d : ℕ) : EndpointSlabConstant d ≃ Fin (d * 4 + 1) :=
  let fields : EndpointSlabConstant d ≃ (Fin d × Fin 4) ⊕ Unit :=
    { toFun := fun c => match c with
        | .midpoint i => .inl (i, 0)
        | .halfLength i => .inl (i, 1)
        | .lower i => .inl (i, 2)
        | .upper i => .inl (i, 3)
        | .tolerance => .inr ()
      invFun := fun j => match j with
        | .inl (i, k) => Fin.cases (.midpoint i)
            (fun l => Fin.cases (.halfLength i)
              (fun m => Fin.cases (.lower i) (fun _ => .upper i) m) l) k
        | .inr () => .tolerance
      left_inv := by intro c; cases c <;> rfl
      right_inv := by
        rintro (⟨i, k⟩ | ⟨⟩)
        · exact Fin.cases rfl (fun l => Fin.cases rfl (fun m => Fin.cases rfl
            (fun q => Fin.cases rfl (fun e => Fin.elim0 e) q) m) l) k
        · rfl }
  (fields.trans (finProdFinEquiv.sumCongr (Equiv.ofUnique Unit (Fin 1)))).trans finSumFinEquiv

variable {ι : Type*} {f d L : ℕ} (p : TargetRationalProgram ι) (free : ι ≃ Fin f)

local notation "W" => EndpointSlabWires p d
local notation "A" => TargetSlabAtomLabel p d
local notation "V" => (squaredSlabVars f p.size d + (d * 4 + 1))
local notation "N" => (d * 4 + 1 + (d * 2 * (p.size + (1 + d)) +
  (f * 2 + (f * 2 + d * 3) + 1)))

/-- The new constants follow the chart wires and derivative rows. The free variable is last. -/
def endpointSlabWireOrder : W ≃ Fin (V + 1) :=
  let grouped : W ≃ ((TargetSlabWires (d := d) p ⊕ ι) ⊕ EndpointSlabConstant d) ⊕ Unit :=
    (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumAssoc _ _ _).symm
  let rest : ((TargetSlabWires (d := d) p ⊕ ι) ⊕ EndpointSlabConstant d) ≃ Fin V :=
    ((squaredSlabWireOrder p free).sumCongr (endpointConstantOrder d)).trans finSumFinEquiv
  (grouped.trans (rest.sumCongr (Equiv.ofUnique Unit (Fin 1)))).trans finSumFinEquiv

/-- Number constant equations first and then the original chart tests in their usual order. -/
def endpointSlabAtomOrder : (EndpointSlabConstant d ⊕ A) ≃ Fin N :=
  ((endpointConstantOrder d).sumCongr (slabAtomOrder free p)).trans finSumFinEquiv

/-- The last variable is the requested value of the free projection coordinate. -/
theorem endpointSlabWireOrder_output :
    endpointSlabWireOrder (d := d) p free (.inr (.inr (.inr ()))) = Fin.last V := by
  apply Fin.ext
  simp [endpointSlabWireOrder, Equiv.ofUnique, finSumFinEquiv]

/-- The shared conditions and signed alternatives are preceded by the constant equations. -/
def endpointSlabSyntax : SignFormula N :=
  let order := endpointSlabAtomOrder (d := d) p free
  .conj (.conjoin (List.ofFn (order ∘ Sum.inl ∘ (endpointConstantOrder d).symm)))
    (orderedSlabSyntax p (order ∘ Sum.inr) (slabEquationOrder p.size d)
      (slabSharedOrder free d) (slabNormalOrder d))

/-- Only the constant equations have large coefficient fields in the formula. -/
def endpointEliminationFormula (literals : Fin p.size → ℚ) (lo : ι → ℤ)
    (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size) (pivot : Fin d) (full : Bool)
    (b start : ℕ) (table : Fin L → Bool) (m : Fin d → Fin (targetRadiusExponent d L + 1)) :
    RealQEFormula :=
  let wire := endpointSlabWireOrder (d := d) p free
  let index := (endpointSlabAtomOrder (d := d) p free).symm
  let atoms := endpointPolynomial p literals lo out Dout pivot full b start table m
  RealQEFormula.oneExists V N (fun i => rename wire (atoms (index i)))
    (Sum.elim (fun _ => .eq) (endpointSlabAtomSign p) ∘ index) (endpointSlabSyntax (d := d) p free)

/-- Each integer condition in the existential formula is quadratic. -/
theorem endpointEliminationFormula_degree (literals : Fin p.size → ℚ)
    (hl : ∀ i r, p.gate i = .constant r → r = literals i)
    (lo : ι → ℤ) (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size)
    (pivot : Fin d) (full : Bool) (b start : ℕ) (table : Fin L → Bool)
    (m : Fin d → Fin (targetRadiusExponent d L + 1))
    (i : Fin (endpointEliminationFormula p free literals lo out Dout pivot full b start table m
      ).atomCount) :
    ((endpointEliminationFormula p free literals lo out Dout pivot full b start table m
      ).polynomial i).totalDegree ≤ 2 := by
  let atom := (endpointSlabAtomOrder (d := d) p free).symm i
  change (rename (endpointSlabWireOrder p free)
    (endpointPolynomial p literals lo out Dout pivot full b start table m atom)).totalDegree ≤ 2
  exact (totalDegree_rename_le _ _).trans
    (endpointPolynomial_degree p literals hl lo out Dout pivot full b start table m atom)

/-- The existential query ranges over all assignments to the constant, chart and
derivative wires with the free output fixed. -/
theorem endpointEliminationFormula_holds (literals : Fin p.size → ℚ) (lo : ι → ℤ)
    (out : Fin d → Fin p.size) (Dout : Fin d → ι → Fin p.size) (pivot : Fin d) (full : Bool)
    (b start : ℕ) (table : Fin L → Bool) (m : Fin d → Fin (targetRadiusExponent d L + 1))
    (y : ℝ) :
    (endpointEliminationFormula p free literals lo out Dout pivot full b start table m).holds y ↔
      ∃ z : W → ℝ, z (.inr (.inr (.inr ()))) = y ∧
        (∀ c : EndpointSlabConstant d, eval₂ (Int.castRingHom ℝ) z
          (c.equation (fun a => .inr (.inr (.inl a))) b start table m) = 0) ∧
        let holds (atom : A) := (endpointSlabAtomSign p atom).holds
          (eval₂ (Int.castRingHom ℝ) z (endpointSlabAtom p literals lo out Dout pivot full atom))
        (∀ j, holds (.inr j)) ∧ ∃ sign : Fin d × Bool, ∀ i, holds (.inl (sign, i)) := by
  let wire := endpointSlabWireOrder (d := d) p free
  let index := endpointSlabAtomOrder (d := d) p free
  let pol := endpointPolynomial p literals lo out Dout pivot full b start table m
  let test (z : W → ℝ) (t : EndpointSlabConstant d ⊕ A) :=
    (Sum.elim (fun _ => .eq) (endpointSlabAtomSign p) t).holds (eval₂ (Int.castRingHom ℝ) z (pol t))
  let lastWire : W := .inr (.inr (.inr ()))
  let conditions z :=
    (∀ c, test z (.inl c)) ∧ (∀ j, test z (.inr (.inr j))) ∧
      ∃ sign : Fin d × Bool, ∀ i, test z (.inr (.inl (sign, i)))
  change _ ↔ ∃ z : W → ℝ, z lastWire = y ∧ conditions z
  have hsyntax (v : Fin N → Prop) : (endpointSlabSyntax (d := d) p free).holds v ↔
      (∀ c, v (index (.inl c))) ∧ (∀ j, v (index (.inr (.inr j)))) ∧
        ∃ sign : Fin d × Bool, ∀ i, v (index (.inr (.inl (sign, i)))) := by
    unfold endpointSlabSyntax
    rw [SignFormula.holds, orderedSlabSyntax_holds, SignFormula.conjoin_holds]
    apply and_congr_left
    intro _
    constructor
    · intro h c
      apply h
      exact List.mem_ofFn.mpr ⟨endpointConstantOrder d c, by simp [index]⟩
    · intro h j hj
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hj
      exact h ((endpointConstantOrder d).symm c)
  have hlast : wire lastWire = Fin.last V := endpointSlabWireOrder_output p free
  have hex : ∀ z : W → ℝ, z lastWire = y →
      ∃ x : Fin V → ℝ, Fin.snoc x y ∘ wire = z := by
    intro z h
    let x (i : Fin V) := z (wire.symm i.castSucc)
    refine ⟨x, funext fun j => ?_⟩
    change Fin.snoc (α := fun _ => ℝ) x y (wire j) = z j
    suffices ∀ i : Fin (V + 1), Fin.snoc (α := fun _ => ℝ) x y i = z (wire.symm i) by
      simpa only [Equiv.symm_apply_apply] using this (wire j)
    intro i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last, ← hlast, Equiv.symm_apply_apply, h]
    | cast j => exact Fin.snoc_castSucc _ _ _
  unfold endpointEliminationFormula
  rw [RealQEFormula.oneExists_holds]
  simp only [hsyntax, eval₂_rename, Function.comp_apply, index, Equiv.symm_apply_apply]
  change (∃ x : Fin V → ℝ, conditions (Fin.snoc x y ∘ wire)) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Fin.snoc x y ∘ wire, by simp only [Function.comp_apply, hlast, Fin.snoc_last], hx⟩
  · rintro ⟨z, hz, h⟩
    obtain ⟨x, rfl⟩ := hex z hz
    exact ⟨x, h⟩

end Sandwich
