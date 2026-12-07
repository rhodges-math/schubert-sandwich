import SchubertSandwich.Paper.ConditionalChartTargetWires
import SchubertSandwich.Paper.ConditionalPublishedWires
import SchubertSandwich.Paper.ConditionalTangentSweep

/-! # Polynomial-size rational circuits for the chart map and its derivative -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

private def outputExprs {ι κ : Type*} [DecidableEq ι] (P : LabelledWires ι κ)
    (s : TangentSweep P.program P.program.size) :
    κ ⊕ (κ × ι) → RationalWireExpr (ι ⊕ Fin s.program.size)
  | .inl i => .wire (Sum.map id s.original (P.output i))
  | .inr (i, j) => match P.output i with
      | .inl k => .literal (if k = j then 1 else 0)
      | .inr k => .wire (s.derivative k j)

private theorem outputExprs_size_le {ι κ : Type*} [DecidableEq ι] (P : LabelledWires ι κ)
    (s : TangentSweep P.program P.program.size) (i : κ ⊕ (κ × ι)) :
    (outputExprs P s i).gates ≤ 1 := by
  rcases i with i | ⟨i, j⟩
  · exact Nat.zero_le _
  · cases he : P.output i <;> simp [outputExprs, he, RationalWireExpr.gates]

private theorem outputExprs_valid {ι κ : Type*} [DecidableEq ι] (P : LabelledWires ι κ)
    (s : TangentSweep P.program P.program.size) (i : κ ⊕ (κ × ι))
    (D : Set ((ι ⊕ Fin s.program.size) → ℝ)) : (outputExprs P s i).Valid D 4 := by
  rcases i with i | ⟨i, j⟩
  · trivial
  · cases he : P.output i with
    | inl a => by_cases h : a = j <;> simp [outputExprs, he, h, RationalWireExpr.Valid]
    | inr a => simp [outputExprs, he, RationalWireExpr.Valid]

private theorem outputExprs_eval_value {ι κ : Type*} [DecidableEq ι]
    (P : LabelledWires ι κ) (s : TangentSweep P.program P.program.size) (hs : s.Correct)
    (x : ι → ℝ) (i : κ) :
    (outputExprs P s (.inl i)).eval (Sum.elim x (s.program.eval x)) = P.value x i := by
  cases he : P.output i with
  | inl j => simp [outputExprs, RationalWireExpr.eval, LabelledWires.value, he]
  | inr j => simpa [outputExprs, RationalWireExpr.eval, LabelledWires.value, he] using hs.1 x j

private theorem outputExprs_eval_derivative {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : LabelledWires ι κ) (s : TangentSweep P.program P.program.size) (hs : s.Correct)
    (hp : P.program.Valid Set.univ 4) (x : ι → ℝ) (i : κ) (j : ι) :
    (outputExprs P s (.inr (i, j))).eval (Sum.elim x (s.program.eval x)) =
      fderiv ℝ (fun y => P.value y i) x (Pi.single j 1) := by
  cases h : P.output i with
  | inl k =>
    have hf : (fun y => P.value y i) = fun y => y k := by
      funext y
      simp only [LabelledWires.value, h, Sum.elim_inl]
    have hd : fderiv ℝ (fun y : ι → ℝ => y k) x =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).hasFDerivAt.fderiv
    rw [hf, hd]
    by_cases he : k = j <;> simp [outputExprs, h, RationalWireExpr.eval, he]
  | inr k =>
    have hf : (fun y => P.value y i) = fun y => P.program.eval y k := by
      funext y
      simp only [LabelledWires.value, h, Sum.elim_inr]
    rw [hf, (P.program.eval_fderiv hp (Set.mem_univ x) k).2]
    have hk : Fin.castLE s.steps_le k = k := Fin.ext rfl
    simpa only [outputExprs, h, RationalWireExpr.eval, hk] using hs.2 x k j

private theorem chartCircuit_budget {n g q k : ℕ} (hn : 2 ≤ n) (hk : k ≤ d[n])
    (hg : g ≤ 512 * (n + 1) ^ 5)
    (hq : q ≤ g + 8 * k * g + (d[n] + d[n] * k) * 3) :
    q ≤ (n + 1) ^ 21 := by
  let N := n + 1
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hNpos : 0 < N := by omega
  have hN2 : 1 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega : 1 ≤ N) 2
  have hd : d[n] ≤ 2 * N ^ 2 := by dsimp [N]; nlinarith
  have hc : 1 + 8 * k ≤ 17 * N ^ 2 := by omega
  have hs : g + 8 * k * g ≤ 8704 * N ^ 7 := by
    calc
      g + 8 * k * g = g * (1 + 8 * k) := by ring
      _ ≤ (512 * N ^ 5) * (17 * N ^ 2) := Nat.mul_le_mul hg hc
      _ = _ := by ring
  have hpub : (d[n] + d[n] * k) * 3 ≤ 18 * N ^ 7 := by
    have hk' : 1 + k ≤ 3 * N ^ 2 := by omega
    calc
      (d[n] + d[n] * k) * 3 = d[n] * (1 + k) * 3 := by ring
      _ ≤ (2 * N ^ 2) * (3 * N ^ 2) * 3 := Nat.mul_le_mul_right 3 (Nat.mul_le_mul hd hk')
      _ = 18 * N ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 18 (Nat.pow_le_pow_right hNpos (by decide))
  have hpow : 16384 ≤ N ^ 14 := Nat.pow_le_pow_left hN 14
  calc
    q ≤ 16384 * N ^ 7 := by omega
    _ ≤ N ^ 14 * N ^ 7 := Nat.mul_le_mul_right _ hpow
    _ = (n + 1) ^ 21 := by rw [← pow_add]

private theorem restrictProgramValid {ι : Type*} {p : TargetRationalProgram ι}
    (h : p.Valid Set.univ 4) (domain : Set (ι → ℝ)) {B : ℕ} (hB : 4 ≤ B) :
    p.Valid domain B := by
  intro j
  have hj := h j
  cases hg : p.gate j with
  | constant c =>
    rw [hg] at hj
    obtain ⟨r, hr, hwidth⟩ := hj
    exact ⟨r, hr, hwidth.trans hB⟩
  | div a b =>
    rw [hg] at hj
    exact fun x _ => hj x (Set.mem_univ x)
  | add _ _ | sub _ _ | mul _ _ => trivial

/-- Polynomial-size rational circuits evaluate the chart formulas and their derivatives. -/
theorem targetChartRationalCircuits_spec : TargetChartRationalCircuits := by
  classical
  refine ⟨fun negative x _ => ⟨rationalSemicircle_angle negative x,
    rationalSemicircleAngle_bound negative x⟩, rationalSemicircle_cover, 21, ?_⟩
  intro n hn u v w bal c
  let P := chartTargetWires c u v w bal
  let s := TangentSweep.build P.program P.program.size le_rfl
  have hP : P.program.Valid Set.univ 4 := chartTargetWires_valid c u v w bal
  have hs : s.Correct := TangentSweep.build_correct _ _ _
  have hv : s.program.Valid Set.univ 4 := TangentSweep.build_valid _ _ _ (by decide) hP
  obtain ⟨q, out, hsize, hvalid, hvalue⟩ :=
    exists_publishedWires s.program (outputExprs P s) (by decide) hv
      (outputExprs_size_le P s) (fun i => outputExprs_valid P s i _)
  have hcard : Fintype.card c.Free ≤ d[n] := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le
      (fun i : Fin d[n] => ∀ f ∈ c.face, i ≠ f.1.val)
  have hqsize : q.size ≤ (n + 1) ^ 21 := by
    refine chartCircuit_budget hn hcard (chartTargetWires_size_le c u v w bal) ?_
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hsize
    exact hsize.trans (Nat.add_le_add_right (TangentSweep.build_size_le _ _ _) _)
  have hwidth : 4 ≤ (n + 1) ^ 21 :=
    (by decide : 4 ≤ 2 ^ 21).trans (Nat.pow_le_pow_left (by omega) _)
  refine ⟨q, out ∘ Sum.inl, fun i j => out (.inr (i, j)), hqsize,
    restrictProgramValid hvalid c.domain hwidth, fun x _ => ⟨?_, ?_⟩⟩
  · intro i
    exact (hvalue x (.inl i)).trans ((outputExprs_eval_value P s hs x i).trans
      (chartTargetWires_eval c u v w bal x i))
  · intro i j
    rw [hvalue, outputExprs_eval_derivative P s hs hP]
    have hf : (fun y => P.value y i) = fun y => c.map u v w bal y i :=
      funext fun y => chartTargetWires_eval c u v w bal y i
    rw [hf, fderiv_apply (c.map_differentiable u v w bal x)]
    rfl

end Sandwich
