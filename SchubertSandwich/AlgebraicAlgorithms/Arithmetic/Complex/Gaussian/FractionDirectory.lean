import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionSchedule
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Compact gate addresses for Gaussian fraction arithmetic -/

namespace RelativizedClasses

open Complexity

private theorem fractionOperandDirectory {q : List Bool → ℕ} (hq : UnaryFn q)
    (o : FractionWordOperand) {bit : List Bool → ℕ} (hb : DirectoryNat bit) :
    DirectoryGate (fun s => fractionOperandGate (q s) o (bit s)) := by
  let c := DirectoryNat.constant
  cases o with
  | source slot => exact .copy (((c slot).mul (DirectoryNat.twoPow hq)).add hb)
  | zero => exact DirectoryGate.constant false
  | one => exact DirectoryGate.test (hb.eq (c 0))
  | negOne => exact DirectoryGate.constant true

private theorem fractionTermDirectory {q row term bit : List Bool → ℕ} (hq : UnaryFn q)
    (hr : DirectoryNat row) (ht : DirectoryNat term) (hb : DirectoryNat bit)
    (op : GaussianFractionOperation)
    (project : FractionWordOperand × FractionWordOperand × FractionWordOperand →
      FractionWordOperand) :
    DirectoryGate (fun s => fractionOperandGate (q s) (project (op.term (row s) (term s)))
      (bit s)) := by
  let c := DirectoryNat.constant
  let zero := fractionOperandDirectory hq (project (.zero, .zero, .zero)) hb
  let rowOp (r : ℕ) := DirectoryGate.branch (ht.eq (c 0))
    (fractionOperandDirectory hq (project (op.term r 0)) hb)
    (DirectoryGate.branch (ht.eq (c 1)) (fractionOperandDirectory hq (project (op.term r
      1)) hb) zero)
  let H := DirectoryGate.branch (hr.eq (c 0)) (rowOp 0)
    (DirectoryGate.branch (hr.eq (c 1)) (rowOp 1)
      (DirectoryGate.branch (hr.eq (c 2)) (rowOp 2) zero))
  apply H.equal
  intro s
  by_cases t0 : term s = 0
  · by_cases r0 : row s = 0
    · simp [r0, t0]
    · by_cases r1 : row s = 1
      · simp [r1, t0]
      · by_cases r2 : row s = 2
        · simp [r2, t0]
        · cases op <;> simp [r0, r1, r2, t0, GaussianFractionOperation.term]
  · by_cases t1 : term s = 1
    · by_cases r0 : row s = 0
      · simp [r0, t1]
      · by_cases r1 : row s = 1
        · simp [r1, t1]
        · by_cases r2 : row s = 2
          · simp [r2, t1]
          · cases op <;> simp [r0, r1, r2, t1, GaussianFractionOperation.term]
    · have ht2 : ¬term s < 2 := by omega
      by_cases r0 : row s = 0
      · simp [r0, t0, t1, ht2, GaussianFractionOperation.term]
      · by_cases r1 : row s = 1
        · simp [r1, t0, t1, ht2, GaussianFractionOperation.term]
        · by_cases r2 : row s = 2 <;>
            simp [r0, r1, r2, t0, t1, ht2, GaussianFractionOperation.term]

private theorem fractionFactorDirectory {q row term factor bit : List Bool → ℕ}
    (hq : UnaryFn q) (hr : DirectoryNat row) (ht : DirectoryNat term)
    (hf : DirectoryNat factor) (hb : DirectoryNat bit) (op : GaussianFractionOperation) :
    DirectoryGate (fun s => fractionOperandGate (q s) (op.factor (row s) (term s) (factor s))
      (bit s)) := by
  let c := DirectoryNat.constant
  let h := DirectoryGate.branch (hf.eq (c 0)) (fractionTermDirectory hq hr ht hb op Prod.fst)
    (.branch (hf.eq (c 1)) (fractionTermDirectory hq hr ht hb op (fun x => x.2.1))
      (.branch (hf.eq (c 2)) (fractionTermDirectory hq hr ht hb op (fun x => x.2.2))
        (fractionOperandDirectory hq .one hb)))
  apply h.equal
  intro s
  unfold GaussianFractionOperation.factor
  by_cases e₀ : factor s = 0
  · rw [ite_eq_left e₀, ite_eq_left e₀]
  · rw [ite_eq_right e₀, ite_eq_right e₀]
    by_cases e₁ : factor s = 1
    · rw [ite_eq_left e₁, ite_eq_left e₁]
    · rw [ite_eq_right e₁, ite_eq_right e₁]
      by_cases e₂ : factor s = 2
      · rw [ite_eq_left e₂, ite_eq_left e₂]
      · rw [ite_eq_right e₂, ite_eq_right e₂]

/-- All three fraction operations have a compact descriptor using the same fixed operand table. -/
theorem gaussianFractionDirectory {q : List Bool → ℕ} (hq : UnaryFn q)
    (op : GaussianFractionOperation) :
    LayerDirectory (fun x => gaussianFractionSchedule (q x) op) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  have sub : LayerDirectory (fun x => gaussianFractionTensor (q x) op) := by
    apply wordProductSumsDirectory (LayerDirectory.source ((c 6).mul n)) hq
    apply wordProductFactorDirectory hq
    intro shape row term factor bit hs hr ht hf hb
    exact fractionFactorDirectory (hq.comp hs) hr ht hf hb op
  apply sub.routeInto (LayerDirectory.source ((c 3).mul n))
  intro shape layer wire hs _ hw
  let w := n.comp hs
  exact .copy (((hw.div w).mul ((wordSumDirectory hq).width.comp hs)).add (hw.mod w))

end RelativizedClasses
