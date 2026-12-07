import SchubertSandwich.Paper.ConditionalChartWordWires

/-! # The rational target evaluation circuit in a signed chart -/

noncomputable section

namespace Sandwich

open CompactIncidence Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

private def incidenceWordWires {n m : ℕ} {words : IncidenceWords n}
    (hd : words.dimension = d[n]) (c : TargetChart n) (word : Fin m → Fin (n - 1))
    (idx : Fin m → Fin words.size) (hr : words.size = n * (n - 1)) : MatrixWires c.Free n :=
  chartWordWires c word
    (fun i => finCongr hd (sourceIndexEquiv words (.inl (idx i))))
    (fun i => finCongr hd (sourceIndexEquiv words (.inr (.inl (idx i)))))
    (fun i h => by
      change words.size + (idx i).val < n * (n - 1) at h
      omega)

private theorem incidenceWordWires_eval {n m : ℕ} {words : IncidenceWords n}
    (hd : words.dimension = d[n]) (c : TargetChart n) (word : Fin m → Fin (n - 1))
    (idx : Fin m → Fin words.size) (hr : words.size = n * (n - 1)) (x : c.Free → ℝ) :
    (incidenceWordWires hd c word idx hr).matrix x = diskWord word (fun i =>
      (c.lift x (finCongr hd (sourceIndexEquiv words (.inl (idx i)))) : ℂ) *
        unitPhase (c.lift x (finCongr hd (sourceIndexEquiv words (.inr (.inl (idx i))))))) := by
  apply chartWordWires_eval
  intro i
  change (idx i).val < n * (n - 1)
  exact hr ▸ (idx i).isLt

private theorem incidenceWordWires_size_le {n m : ℕ} {words : IncidenceWords n}
    (hd : words.dimension = d[n]) (c : TargetChart n) (word : Fin m → Fin (n - 1))
    (idx : Fin m → Fin words.size) (hr : words.size = n * (n - 1)) :
    (incidenceWordWires hd c word idx hr).program.size ≤
      d[n] * 2 + m * (d[n] * 64 + d[n] * (8 * n + 2)) := chartWordWires_size_le _ _ _ _ _

private theorem incidenceWordWires_valid {n m : ℕ} {words : IncidenceWords n}
    (hd : words.dimension = d[n]) (c : TargetChart n) (word : Fin m → Fin (n - 1))
    (idx : Fin m → Fin words.size) (hr : words.size = n * (n - 1)) :
    (incidenceWordWires hd c word idx hr).program.Valid Set.univ 4 := chartWordWires_valid _ _ _ _ _

private def incidencePhaseWires {n : ℕ} {words : IncidenceWords n}
    (hd : words.dimension = d[n]) (c : TargetChart n) (which : Fin n → Fin n ⊕ Fin n)
    (hr : words.size = n * (n - 1)) : MatrixWires c.Free n :=
  chartPhaseWires c (fun i => finCongr hd (sourceIndexEquiv words (.inr (.inr (which i)))))
    (fun i h => by
      change words.size + (words.size + (finSumFinEquiv (which i)).val) < n * (n - 1) at h
      omega)

private theorem incidencePhaseWires_eval {n : ℕ} {words : IncidenceWords n}
    (hd : words.dimension = d[n]) (c : TargetChart n) (which : Fin n → Fin n ⊕ Fin n)
    (hr : words.size = n * (n - 1)) (x : c.Free → ℝ) :
    (incidencePhaseWires hd c which hr).matrix x = phaseDiagonal (fun i =>
      c.lift x (finCongr hd (sourceIndexEquiv words (.inr (.inr (which i)))))) :=
  chartPhaseWires_eval _ _ _ _

private theorem incidencePhaseWires_size_le {n : ℕ} {words : IncidenceWords n}
    (hd : words.dimension = d[n]) (c : TargetChart n) (which : Fin n → Fin n ⊕ Fin n)
    (hr : words.size = n * (n - 1)) :
    (incidencePhaseWires hd c which hr).program.size ≤ d[n] * 20 :=
  chartPhaseWires_size_le _ _ _

private theorem incidencePhaseWires_valid {n : ℕ} {words : IncidenceWords n}
    (hd : words.dimension = d[n]) (c : TargetChart n) (which : Fin n → Fin n ⊕ Fin n)
    (hr : words.size = n * (n - 1)) :
    (incidencePhaseWires hd c which hr).program.Valid Set.univ 4 := chartPhaseWires_valid _ _ _

private def firstFrameRows {ι : Type*} {n : ℕ} (u : Equiv.Perm (Fin n))
    (M : MatrixWires ι n) : MatrixWires ι n :=
  ⟨M.program, fun a => M.output ((Fin.revPerm (u a.1.1), a.1.2), a.2)⟩

private theorem firstFrameRows_eval {ι : Type*} {n : ℕ} (u : Equiv.Perm (Fin n))
    (M : MatrixWires ι n) (x : ι → ℝ) :
    (firstFrameRows u M).matrix x = incidenceRho u * M.matrix x := by
  apply Matrix.ext
  intro i j
  rw [incidenceRho_mul_apply]
  rfl

private def chartIncidenceWires {n : ℕ} (c : TargetChart n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) : MatrixWires c.Free n × MatrixWires c.Free n :=
  let words := schubertWords u v w
  let hd := schubertWords_dimension u v w bal
  let hr := schubertWords_size u v w bal
  let e := occurrenceIndexEquiv words
  let first := firstFrameRows u (incidenceWordWires hd c words.first.get (e ∘ Sum.inl) hr)
  let second := incidenceWordWires hd c words.second.get (e ∘ Sum.inr ∘ Sum.inl) hr
  let third := incidenceWordWires hd c words.third.get (e ∘ Sum.inr ∘ Sum.inr) hr
  let phase₂ := incidencePhaseWires hd c Sum.inl hr
  let phase₃ := incidencePhaseWires hd c Sum.inr hr
  ((first.product phase₂).product second.adjoint, (first.product phase₃).product third.adjoint)

private theorem chartIncidenceWires_eval {n : ℕ} (c : TargetChart n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (x : c.Free → ℝ) :
    let G := chartIncidenceWires c u v w bal
    (G.1.matrix x, G.2.matrix x) = schubertIncidence u v w bal (c.lift x) := by
  simp only [chartIncidenceWires, MatrixWires.product_eval, MatrixWires.adjoint_eval,
    firstFrameRows_eval, incidenceWordWires_eval, incidencePhaseWires_eval]
  rfl

private theorem chartIncidenceWires_valid {n : ℕ} (c : TargetChart n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) :
    let G := chartIncidenceWires c u v w bal
    G.1.program.Valid Set.univ 4 ∧ G.2.program.Valid Set.univ 4 := by
  constructor <;> apply MatrixWires.product_valid _ _ (by decide)
  all_goals first
    | apply MatrixWires.adjoint_valid _ (by decide)
      exact incidenceWordWires_valid _ _ _ _ _
    | apply MatrixWires.product_valid _ _ (by decide)
      · exact incidenceWordWires_valid _ _ _ _ _
      · exact incidencePhaseWires_valid _ _ _ _

private theorem chartIncidenceWires_size_le {n : ℕ} (c : TargetChart n)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v) :
    let G := chartIncidenceWires c u v w bal
    G.1.program.size + G.2.program.size ≤ 52 * d[n] + 4 * (d[n] * (8 * n + 2)) +
      2 * (n * n) * (d[n] * 64 + d[n] * (8 * n + 2)) := by
  let words := schubertWords u v w
  let hd := schubertWords_dimension u v w bal
  let hr := schubertWords_size u v w bal
  let e := occurrenceIndexEquiv words
  let f := firstFrameRows u (incidenceWordWires hd c words.first.get (e ∘ Sum.inl) hr)
  let g := incidenceWordWires hd c words.second.get (e ∘ Sum.inr ∘ Sum.inl) hr
  let k := incidenceWordWires hd c words.third.get (e ∘ Sum.inr ∘ Sum.inr) hr
  let P := incidencePhaseWires hd c Sum.inl hr
  let Q := incidencePhaseWires hd c Sum.inr hr
  let b := d[n] * 64 + d[n] * (8 * n + 2)
  have hf : f.program.size ≤ d[n] * 2 + words.first.length * b :=
    incidenceWordWires_size_le _ _ _ _ _
  have hg : g.program.size ≤ d[n] * 2 + words.second.length * b :=
    incidenceWordWires_size_le _ _ _ _ _
  have hk : k.program.size ≤ d[n] * 2 + words.third.length * b :=
    incidenceWordWires_size_le _ _ _ _ _
  have hP : P.program.size ≤ d[n] * 20 := incidencePhaseWires_size_le _ _ _ _
  have hQ : Q.program.size ≤ d[n] * 20 := incidencePhaseWires_size_le _ _ _ _
  have hg' := g.adjoint_size_le
  have hk' := k.adjoint_size_le
  have hp := f.product_size_le P
  have hq := f.product_size_le Q
  have hp' := (f.product P).product_size_le g.adjoint
  have hq' := (f.product Q).product_size_le k.adjoint
  have hlen : words.first.length + words.second.length + words.first.length + words.third.length ≤
      2 * (n * n) := by
    have hsum : words.first.length + (words.second.length + words.third.length) =
        n * (n - 1) := hr
    have hmul : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  have hlen' := Nat.mul_le_mul_right b hlen
  simp only [Nat.add_mul] at hlen'
  change ((f.product P).product g.adjoint).program.size +
      ((f.product Q).product k.adjoint).program.size ≤ _
  change _ ≤ 52 * d[n] + 4 * (d[n] * (8 * n + 2)) + 2 * (n * n) * b
  omega

private def targetExpressions {ι : Type*} {n : ℕ} (A B : MatrixWires ι n)
    (a : Fin d[n]) : RationalWireExpr (ι ⊕ Fin (A.merge B).program.size) :=
  let p := (targetIndexEquiv n).symm a
  let M := if p.1 = 0 then MatrixWires.saved (A.merge B) Sum.inl
      else MatrixWires.saved (A.merge B) Sum.inr
  M.hermitianRead p.2.1 p.2.2

/-- Compile the two incidence matrices and the Hermitian coordinate readout. -/
def chartTargetWires {n : ℕ} (c : TargetChart n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) : LabelledWires c.Free (Fin d[n]) :=
  let G := chartIncidenceWires c u v w bal
  (G.1.merge G.2).next (targetExpressions G.1 G.2)

private theorem saved_merge_eval {ι : Type*} {n : ℕ} (A B : MatrixWires ι n) (x : ι → ℝ)
    (b : Bool) :
    let P := A.merge B
    let labels : MatrixWireLabel n → MatrixWireLabel n ⊕ MatrixWireLabel n :=
      if b then Sum.inr else Sum.inl
    (MatrixWires.saved P labels).eval (Sum.elim x (P.program.eval x)) =
      if b then B.matrix x else A.matrix x := by
  cases b <;> (simp [MatrixWires.saved_eval, LabelledWires.merge_value]; rfl)

/-- The circuit gives the chart map on the entire real coordinate space. -/
theorem chartTargetWires_eval {n : ℕ} (c : TargetChart n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (x : c.Free → ℝ) (a : Fin d[n]) :
    (chartTargetWires c u v w bal).value x a = c.map u v w bal x a := by
  let G := chartIncidenceWires c u v w bal
  have hG : (G.1.matrix x, G.2.matrix x) = schubertIncidence u v w bal (c.lift x) :=
    chartIncidenceWires_eval c u v w bal x
  change ((G.1.merge G.2).next (targetExpressions G.1 G.2)).value x a = _
  rw [LabelledWires.next_value]
  change _ = targetCoords (schubertIncidence u v w bal (c.lift x)) a
  rw [← hG]
  unfold targetExpressions targetCoords
  dsimp only
  split_ifs with hb
  · rw [MatrixWireExpr.eval_hermitianRead]
    rw [show (MatrixWires.saved (G.1.merge G.2) Sum.inl).eval
        (Sum.elim x ((G.1.merge G.2).program.eval x)) = G.1.matrix x from
      saved_merge_eval G.1 G.2 x false]
  · rw [MatrixWireExpr.eval_hermitianRead]
    rw [show (MatrixWires.saved (G.1.merge G.2) Sum.inr).eval
        (Sum.elim x ((G.1.merge G.2).program.eval x)) = G.2.matrix x from
      saved_merge_eval G.1 G.2 x true]

/-- The target circuit uses only short literals and positive denominators. -/
theorem chartTargetWires_valid {n : ℕ} (c : TargetChart n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) :
    (chartTargetWires c u v w bal).program.Valid Set.univ 4 := by
  obtain ⟨h₁, h₂⟩ := chartIncidenceWires_valid c u v w bal
  apply LabelledWires.next_valid _ _ (LabelledWires.merge_valid _ _ h₁ h₂)
  intro a
  have hhalf : (1 / 2 : ℚ).num.natAbs.size + (1 / 2 : ℚ).den.size ≤ 4 := by
    rw [show (1 / 2 : ℚ) = Rat.divInt 1 2 from Rat.intCast_div_eq_divInt 1 2]
    decide
  unfold targetExpressions MatrixWireExpr.hermitianRead
  dsimp only
  split_ifs <;> exact ⟨hhalf, trivial, trivial⟩

/-- The expression for the two chart values has a fixed polynomial gate bound in the rank. -/
theorem chartTargetWires_size_le {n : ℕ} (c : TargetChart n) (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) :
    (chartTargetWires c u v w bal).program.size ≤ 512 * (n + 1) ^ 5 := by
  let G := chartIncidenceWires c u v w bal
  have h₁ : ((G.1.merge G.2).next (targetExpressions G.1 G.2)).program.size ≤
      G.1.program.size + G.2.program.size + d[n] * 3 := by
    rw [← LabelledWires.merge_size]
    have hcost (a : Fin d[n]) : (targetExpressions G.1 G.2 a).gates ≤ 3 := by
      unfold targetExpressions MatrixWireExpr.hermitianRead
      dsimp only
      split_ifs <;> exact (by decide : 3 ≤ 3)
    simpa only [Fintype.card_fin] using
      LabelledWires.next_size_le (G.1.merge G.2) (targetExpressions G.1 G.2) hcost
  have h₂ := chartIncidenceWires_size_le c u v w bal
  have h₃ : (chartTargetWires c u v w bal).program.size ≤
      d[n] * (55 + 4 * (8 * n + 2) + 2 * (n * n) * (64 + (8 * n + 2))) := by
    have h : 52 * d[n] + 4 * (d[n] * (8 * n + 2)) +
        2 * (n * n) * (d[n] * 64 + d[n] * (8 * n + 2)) + d[n] * 3 =
        d[n] * (55 + 4 * (8 * n + 2) + 2 * (n * n) * (64 + (8 * n + 2))) := by ring
    change G.1.program.size + G.2.program.size ≤ _ at h₂
    exact h₁.trans ((Nat.add_le_add_right h₂ _).trans_eq h)
  have hcard : d[n] ≤ 2 * (n + 1) ^ 2 := by nlinarith
  have hc : 55 + 4 * (8 * n + 2) + 2 * (n * n) * (64 + (8 * n + 2)) ≤
      256 * (n + 1) ^ 3 := by nlinarith [Nat.zero_le (n * n), Nat.zero_le (n * n * n)]
  exact h₃.trans ((Nat.mul_le_mul hcard hc).trans_eq (by ring))

end Sandwich
