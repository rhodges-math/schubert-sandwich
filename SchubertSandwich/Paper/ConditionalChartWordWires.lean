import SchubertSandwich.Paper.ConditionalChartFactorWires
import SchubertSandwich.Paper.ConditionalMatrixWires

/-! # Chart word and phase products as shared matrix programs -/

noncomputable section

namespace Sandwich

open CompactIncidence

local notation "d[" n "]" => (2 * (n * n))

private def identityExpr (ι : Type*) (n : ℕ) : MatrixWireExpr ι n :=
  fun i j => ComplexWireExpr.real (if i = j then 1 else 0)

private def wordWires {ι : Type*} {n : ℕ} : {m : ℕ} → (Fin m → MatrixWires ι n) →
    MatrixWires ι n
  | 0, _ => MatrixWires.ofMatrix (identityExpr ι n)
  | _ + 1, f => (f 0).product (wordWires fun i => f i.succ)

private theorem wordWires_eval {ι : Type*} {n m : ℕ} (f : Fin m → MatrixWires ι n) (x : ι → ℝ) :
    (wordWires f).matrix x = (List.ofFn fun i => (f i).matrix x).prod := by
  induction m with
  | zero =>
    rw [wordWires, MatrixWires.ofMatrix_eval, List.ofFn_zero, List.prod_nil]
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [identityExpr, MatrixWireExpr.eval, ComplexWireExpr.eval_real,
      Matrix.one_apply, h]
  | succ m ih =>
    rw [wordWires, MatrixWires.product_eval, List.ofFn_succ, List.prod_cons, ih]

private theorem wordWires_size_le {ι : Type*} {n m : ℕ} (f : Fin m → MatrixWires ι n)
    {B : ℕ} (h : ∀ i, (f i).program.size ≤ d[n] * B) :
    (wordWires f).program.size ≤ d[n] * 2 + m * (d[n] * B + d[n] * (8 * n + 2)) := by
  induction m with
  | zero =>
    simpa only [wordWires, Nat.zero_mul, add_zero] using
      MatrixWires.ofMatrix_size_le (identityExpr ι n) (B := 2) (fun _ _ => le_rfl)
  | succ m ih =>
    simp only [wordWires]
    have hfirst := h 0
    have hrec := ih (fun i => f i.succ) (fun i => h i.succ)
    refine (MatrixWires.product_size_le _ _).trans ?_
    rw [Nat.succ_mul m (d[n] * B + d[n] * (8 * n + 2))]
    omega

private theorem wordWires_valid {ι : Type*} {n m : ℕ} (f : Fin m → MatrixWires ι n)
    (D : Set (ι → ℝ)) (h : ∀ i, (f i).program.Valid D 4) :
    (wordWires f).program.Valid D 4 := by
  induction m with
  | zero =>
    apply MatrixWires.ofMatrix_valid
    intro i j
    by_cases h : i = j <;> simp [identityExpr, h, ComplexWireExpr.real, ComplexWireExpr.Valid,
      RationalWireExpr.Valid]
  | succ m ih => exact MatrixWires.product_valid _ _ (by decide) (h 0) (ih _ fun i => h i.succ)

private def factorWires {n : ℕ} (c : TargetChart n) (a : Fin (n - 1)) (r θ : Fin d[n])
    (hθ : ¬ θ.val < n * (n - 1)) : MatrixWires c.Free n :=
  MatrixWires.ofMatrix (chartDiskExpr c a r θ hθ)

/-- Compile the factors in order, saving each product before starting the next. -/
def chartWordWires {n m : ℕ} (c : TargetChart n) (word : Fin m → Fin (n - 1))
    (r θ : Fin m → Fin d[n])
    (hθ : ∀ i, ¬ (θ i).val < n * (n - 1)) : MatrixWires c.Free n :=
  wordWires fun i => factorWires c (word i) (r i) (θ i) (hθ i)

/-- The shared chart word evaluates to the ordered polar disk word. -/
theorem chartWordWires_eval {n m : ℕ} (c : TargetChart n) (word : Fin m → Fin (n - 1))
    (r θ : Fin m → Fin d[n]) (hr : ∀ i, (r i).val < n * (n - 1))
    (hθ : ∀ i, ¬ (θ i).val < n * (n - 1)) (x : c.Free → ℝ) :
    (chartWordWires c word r θ hθ).matrix x =
      diskWord word (fun i => (c.lift x (r i) : ℂ) * unitPhase (c.lift x (θ i))) := by
  rw [chartWordWires, wordWires_eval, diskWord]
  congr 2
  funext i
  rw [factorWires, MatrixWires.ofMatrix_eval, chartDiskExpr_eval c _ _ _ (hr i)]

/-- The cost of the chart word is linear in its length and cubic in its matrix size. -/
theorem chartWordWires_size_le {n m : ℕ} (c : TargetChart n) (word : Fin m → Fin (n - 1))
    (r θ : Fin m → Fin d[n]) (hθ : ∀ i, ¬ (θ i).val < n * (n - 1)) :
    (chartWordWires c word r θ hθ).program.size ≤
      d[n] * 2 + m * (d[n] * 64 + d[n] * (8 * n + 2)) :=
  wordWires_size_le _ fun _ => MatrixWires.ofMatrix_size_le _ (chartDiskExpr_gates_le c _ _ _ _)

/-- The word program is valid on the full free real-coordinate space. -/
theorem chartWordWires_valid {n m : ℕ} (c : TargetChart n) (word : Fin m → Fin (n - 1))
    (r θ : Fin m → Fin d[n]) (hθ : ∀ i, ¬ (θ i).val < n * (n - 1)) :
    (chartWordWires c word r θ hθ).program.Valid Set.univ 4 :=
  wordWires_valid _ Set.univ fun _ => MatrixWires.ofMatrix_valid _ (chartDiskExpr_valid c _ _ _ _ _)

private def chartDiagonal {n : ℕ} (c : TargetChart n) (θ : Fin n → Fin d[n])
    (hθ : ∀ i, ¬ (θ i).val < n * (n - 1)) : MatrixWireExpr c.Free n :=
  fun i j => if i = j then chartPhaseExpr c (θ i) (hθ i) else ComplexWireExpr.real 0

/-- Compile the terminal diagonal phase in a signed chart. -/
def chartPhaseWires {n : ℕ} (c : TargetChart n) (θ : Fin n → Fin d[n])
    (hθ : ∀ i, ¬ (θ i).val < n * (n - 1)) : MatrixWires c.Free n :=
  MatrixWires.ofMatrix (chartDiagonal c θ hθ)

/-- The terminal phase program evaluates to the usual diagonal matrix. -/
theorem chartPhaseWires_eval {n : ℕ} (c : TargetChart n) (θ : Fin n → Fin d[n])
    (hθ : ∀ i, ¬ (θ i).val < n * (n - 1)) (x : c.Free → ℝ) :
    (chartPhaseWires c θ hθ).matrix x = phaseDiagonal (c.lift x ∘ θ) := by
  rw [chartPhaseWires, MatrixWires.ofMatrix_eval]
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;>
    simp [MatrixWireExpr.eval, chartDiagonal, h, phaseDiagonal,
      chartPhaseExpr_eval, ComplexWireExpr.eval_real]

/-- A terminal phase costs at most twenty gates per real output position. -/
theorem chartPhaseWires_size_le {n : ℕ} (c : TargetChart n) (θ : Fin n → Fin d[n])
    (hθ : ∀ i, ¬ (θ i).val < n * (n - 1)) :
    (chartPhaseWires c θ hθ).program.size ≤ d[n] * 20 := by
  apply MatrixWires.ofMatrix_size_le
  intro i j
  unfold chartDiagonal
  split
  · obtain ⟨h₁, h₂⟩ := chartPhaseExpr_gates_le c (θ i) (hθ i)
    unfold ComplexWireExpr.gates
    omega
  · exact (by decide : 2 ≤ 20)

/-- The diagonal phase has positive denominators on all real inputs. -/
theorem chartPhaseWires_valid {n : ℕ} (c : TargetChart n) (θ : Fin n → Fin d[n])
    (hθ : ∀ i, ¬ (θ i).val < n * (n - 1)) :
    (chartPhaseWires c θ hθ).program.Valid Set.univ 4 := by
  apply MatrixWires.ofMatrix_valid
  intro i j
  unfold chartDiagonal
  split
  · exact chartPhaseExpr_valid c (θ i) (hθ i) _
  · have hz : (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size ≤ 4 := by decide
    exact ⟨hz, hz⟩

end Sandwich
