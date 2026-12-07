import SchubertSandwich.Paper.ConditionalGateTangentExpr
import SchubertSandwich.Paper.ConditionalWireExtension
import Mathlib.Data.Fintype.EquivFin

/-! # Compiling all coordinate derivatives in gate order -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets

/-- After a prefix of the original gates, its tangents and the entire original program are saved. -/
structure TangentSweep {ι : Type*} (p : TargetRationalProgram ι) (k : ℕ) where
  /-- The prefix is within the original gate range. -/
  steps_le : k ≤ p.size
  /-- The original and all derivative gates emitted so far. -/
  program : TargetRationalProgram ι
  /-- The original gate references. -/
  original : Fin p.size → Fin program.size
  /-- The stored derivative in one input direction of one processed gate. -/
  derivative : Fin k → ι → ι ⊕ Fin program.size

namespace TangentSweep

private def init {ι : Type*} (p : TargetRationalProgram ι) : TangentSweep p 0 :=
  ⟨Nat.zero_le _, p, id, Fin.elim0⟩

private def valueExpr {ι : Type*} {p : TargetRationalProgram ι} {k : ℕ}
    (s : TangentSweep p k) : ι ⊕ Fin k → RationalWireExpr (ι ⊕ Fin s.program.size) :=
  fun a => .wire (Sum.map id (s.original ∘ Fin.castLE s.steps_le) a)

private def derivativeExpr {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι} {k : ℕ}
    (s : TangentSweep p k) (j : ι) : ι ⊕ Fin k → RationalWireExpr (ι ⊕ Fin s.program.size)
  | .inl i => .literal (if i = j then 1 else 0)
  | .inr i => .wire (s.derivative i j)

private def expressions {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : TargetRationalProgram ι} {k : ℕ} (s : TangentSweep p k) (h : k < p.size)
    (j : Fin (Fintype.card ι)) : RationalWireExpr (ι ⊕ Fin s.program.size) :=
  gateTangentExpr (p.gate ⟨k, h⟩) s.valueExpr (s.derivativeExpr ((Fintype.equivFin ι).symm j))

private def step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : TargetRationalProgram ι} {k : ℕ} (s : TangentSweep p k) (h : k < p.size) :
    TangentSweep p (k + 1) :=
  let e := s.expressions h
  ⟨h, s.program.extend e, s.program.firstGate (WireBundle.compile e).program ∘ s.original,
    Fin.lastCases (s.program.expressionWire e ∘ Fintype.equivFin ι)
      (fun i => s.program.keepWire e ∘ s.derivative i)⟩

private theorem step_size_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : TargetRationalProgram ι} {k : ℕ} (s : TangentSweep p k) (h : k < p.size) :
    (s.step h).program.size ≤ s.program.size + 8 * Fintype.card ι := by
  change (s.program.extend (s.expressions h)).size ≤ _
  rw [TargetRationalProgram.extend_size]
  apply Nat.add_le_add_left
  have hb (j : Fin (Fintype.card ι)) : (s.expressions h j).gates ≤ 8 := by
    apply gateTangentExpr_gates_le _ _ _ (fun _ => rfl)
    intro a
    cases a with
    | inl i => by_cases hj : i = (Fintype.equivFin ι).symm j <;>
        simp [derivativeExpr, hj, RationalWireExpr.gates]
    | inr i => exact Nat.zero_le _
  calc
    _ ≤ ∑ _ : Fin (Fintype.card ι), 8 := Finset.sum_le_sum (fun j _ => hb j)
    _ = _ := by simp [Nat.mul_comm]

/-- The original gates are unchanged and each stored tangent computes its coordinate derivative. -/
def Correct {ι : Type*} [DecidableEq ι] {p : TargetRationalProgram ι} {k : ℕ}
    (s : TangentSweep p k) : Prop :=
  (∀ x i, s.program.eval x (s.original i) = p.eval x i) ∧
  ∀ x i j, Sum.elim x (s.program.eval x) (s.derivative i j) =
    p.tangent x (Pi.single j 1) (Fin.castLE s.steps_le i)

private theorem valueExpr_eval {ι : Type*} {p : TargetRationalProgram ι} {k : ℕ}
    (s : TangentSweep p k) (ho : ∀ x i, s.program.eval x (s.original i) = p.eval x i)
    (x : ι → ℝ) (a : ι ⊕ Fin k) :
    (s.valueExpr a).eval (Sum.elim x (s.program.eval x)) =
      Sum.elim x (p.eval x ∘ Fin.castLE s.steps_le) a := by
  cases a with
  | inl i => rfl
  | inr i => exact ho x _

private theorem derivativeExpr_eval {ι : Type*} [DecidableEq ι]
    {p : TargetRationalProgram ι} {k : ℕ} (s : TangentSweep p k) (hs : s.Correct)
    (x : ι → ℝ) (j : ι) (a : ι ⊕ Fin k) :
    (s.derivativeExpr j a).eval (Sum.elim x (s.program.eval x)) =
      Sum.elim (Pi.single j 1) (p.tangent x (Pi.single j 1) ∘ Fin.castLE s.steps_le) a := by
  cases a with
  | inl i => by_cases hj : i = j <;>
      simp [derivativeExpr, RationalWireExpr.eval, hj]
  | inr i => exact hs.2 x i j

private theorem step_correct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : TargetRationalProgram ι} {k : ℕ} (s : TangentSweep p k) (h : k < p.size)
    (hs : s.Correct) : (s.step h).Correct := by
  refine ⟨?_, ?_⟩
  · intro x i
    change (s.program.extend (s.expressions h)).eval x
      (s.program.firstGate (WireBundle.compile (s.expressions h)).program (s.original i)) = _
    rw [(s.program.append_eval (WireBundle.compile (s.expressions h)).program x).1, hs.1]
  · intro x i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [step, Fin.lastCases_last, Function.comp_apply]
      rw [TargetRationalProgram.expressionWire_value]
      unfold expressions
      rw [Equiv.symm_apply_apply]
      exact gateTangentExpr_eval p x (Pi.single j 1) ⟨k, h⟩ _ _ _
        (s.valueExpr_eval hs.1 x) (s.derivativeExpr_eval hs x j)
    · simp only [step, Fin.lastCases_castSucc, Function.comp_apply]
      rw [TargetRationalProgram.keepWire_value]
      exact hs.2 x i j

private theorem step_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : TargetRationalProgram ι} {k : ℕ} (s : TangentSweep p k) (h : k < p.size)
    {D : Set (ι → ℝ)} {B : ℕ} (hB : 2 ≤ B) (hp : p.Valid D B)
    (hs : s.program.Valid D B) (hoc : s.Correct) : (s.step h).program.Valid D B := by
  apply s.program.extend_valid _ hs
  intro j
  unfold expressions
  refine gateTangentExpr_valid (p.gate ⟨k, h⟩) s.valueExpr
    (s.derivativeExpr ((Fintype.equivFin ι).symm j)) (by omega) (fun _ => trivial) ?_ ?_
  · intro a
    cases a with
    | inl i =>
      by_cases hi : i = (Fintype.equivFin ι).symm j
      · have hone : (1 : ℚ).num.natAbs.size + (1 : ℚ).den.size = 2 := by decide
        simpa only [derivativeExpr, ite_eq_left hi, RationalWireExpr.Valid, hone] using hB
      · have hz : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size = 1 := by decide
        simpa only [derivativeExpr, ite_eq_right hi, RationalWireExpr.Valid, hz] using
          (by omega : 1 ≤ B)
    | inr i => trivial
  · have hw := hp ⟨k, h⟩
    cases hg : p.gate ⟨k, h⟩ with
    | div a b =>
      rw [hg] at hw
      rintro _ ⟨x, hx, rfl⟩
      rw [s.valueExpr_eval hoc.1]
      exact hw x hx
    | constant c => trivial
    | add a b => trivial
    | sub a b => trivial
    | mul a b => trivial

/-- Emit one derivative gate expression per processed gate and coordinate direction. -/
def build {ι : Type*} [Fintype ι] [DecidableEq ι] (p : TargetRationalProgram ι) :
    (k : ℕ) → k ≤ p.size → TangentSweep p k
  | 0, _ => init p
  | k + 1, hk => (build p k (Nat.le_of_succ_le hk)).step hk

/-- The sweep costs a constant number of gates per gate and input direction. -/
theorem build_size_le {ι : Type*} [Fintype ι] [DecidableEq ι] (p : TargetRationalProgram ι)
    (k : ℕ) (hk : k ≤ p.size) : (build p k hk).program.size ≤
      p.size + 8 * Fintype.card ι * k := by
  induction k with
  | zero => simp [build, init]
  | succ k ih =>
    simp only [build]
    refine (step_size_le _ hk).trans ?_
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact Nat.add_le_add_right (ih (Nat.le_of_succ_le hk)) _

/-- The stored derivatives implement the tangent recurrence at each processed gate. -/
theorem build_correct {ι : Type*} [Fintype ι] [DecidableEq ι] (p : TargetRationalProgram ι)
    (k : ℕ) (hk : k ≤ p.size) : (build p k hk).Correct := by
  induction k with
  | zero => exact ⟨fun _ _ => rfl, fun _ i => Fin.elim0 i⟩
  | succ k ih => exact step_correct _ hk (ih (Nat.le_of_succ_le hk))

/-- Positive division denominators and literal bounds are preserved throughout the sweep. -/
theorem build_valid {ι : Type*} [Fintype ι] [DecidableEq ι] (p : TargetRationalProgram ι)
    (k : ℕ) (hk : k ≤ p.size) {D : Set (ι → ℝ)} {B : ℕ}
    (hB : 2 ≤ B) (hp : p.Valid D B) : (build p k hk).program.Valid D B := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    exact step_valid _ hk hB hp (ih (Nat.le_of_succ_le hk))
      (build_correct p k (Nat.le_of_succ_le hk))

end TangentSweep

end Sandwich
