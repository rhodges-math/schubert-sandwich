import SchubertSandwich.Permanents.CircuitCookLevinFormula

/-! # Parallel formula outputs in one layer

The formulas in a layer read the previous wires and have the same gate count.
Their outputs therefore occur at the successive block endpoints.
-/

namespace Permanents

open Complexity.SAT

/-- Append a fixed-width block of gates for each independent output formula. -/
def circuitLayer (width stride : ℕ) (one zero : Lit) {count : ℕ}
    (terms : Fin count → List (List Lit)) : List CircuitGate :=
  (List.ofFn fun i => circuitFormula (width + i.val * stride) one zero (terms i)).flatten

private theorem circuitLayer_succ (width stride : ℕ) (one zero : Lit) {count : ℕ}
    (terms : Fin (count + 1) → List (List Lit)) :
    circuitLayer width stride one zero terms =
      circuitFormula width one zero (terms 0) ++
        circuitLayer (width + stride) stride one zero (fun i : Fin count => terms i.succ) := by
  unfold circuitLayer
  rw [List.ofFn_succ, List.flatten_cons]
  simp only [Fin.val_zero, Nat.zero_mul, Nat.add_zero]
  congr 2
  apply congrArg List.ofFn
  funext i
  have hi : width + i.succ.val * stride = width + stride + i.val * stride := by
    simp only [Fin.val_succ, Nat.add_mul, Nat.one_mul]
    omega
  rw [hi]

/-- The total layer has one block per output. -/
theorem circuitLayer_length (width stride : ℕ) (one zero : Lit) {count : ℕ}
    (terms : Fin count → List (List Lit))
    (hsize : ∀ i, ((terms i).map List.length).sum + (terms i).length + 1 = stride) :
    (circuitLayer width stride one zero terms).length = count * stride := by
  induction count generalizing width with
  | zero => simp [circuitLayer]
  | succ count ih =>
      rw [circuitLayer_succ, List.length_append, circuitFormula_length, hsize,
        ih (width + stride) (fun i => terms i.succ) (fun i => hsize i.succ),
        Nat.succ_mul, Nat.add_comm]

/-- Each block uses only the initial wires and the outputs of earlier gates. -/
theorem circuitLayer_ordered {width stride : ℕ} {one zero : Lit} {count : ℕ}
    (terms : Fin count → List (List Lit))
    (hsize : ∀ i, ((terms i).map List.length).sum + (terms i).length + 1 = stride)
    (hone : one.var < width) (hzero : zero.var < width)
    (hterms : ∀ i term, term ∈ terms i → ∀ wire ∈ term, wire.var < width) :
    circuitGatesInOrder width (circuitLayer width stride one zero terms) := by
  induction count generalizing width with
  | zero => simp [circuitLayer, circuitGatesInOrder]
  | succ count ih =>
      rw [circuitLayer_succ]
      apply circuitGatesInOrder_append (circuitFormula_ordered hone hzero (hterms 0))
      rw [circuitFormula_length, hsize]
      exact ih (fun i => terms i.succ) (fun i => hsize i.succ) (by omega) (by omega)
        (fun i term hm wire hw => (hterms i.succ term hm wire hw).trans_le (Nat.le_add_right _ _))

/-- Each final variable of a block evaluates its specified Boolean formula. -/
theorem circuitLayer_eval (a : Assignment) {stride : ℕ} {one zero : Lit} {count : ℕ}
    (terms : Fin count → List (List Lit))
    (hsize : ∀ i, ((terms i).map List.length).sum + (terms i).length + 1 = stride)
    (hone : one.var < a.length) (hzero : zero.var < a.length)
    (htrue : one.eval a = true) (hfalse : zero.eval a = false)
    (hterms : ∀ i term, term ∈ terms i → ∀ wire ∈ term, wire.var < a.length)
    (i : Fin count) :
    (circuitTrace a (circuitLayer a.length stride one zero terms)).get
        (a.length + (i.val + 1) * stride - 1) =
      (terms i).any fun term => term.all (Lit.eval a) := by
  induction count generalizing a with
  | zero => exact Fin.elim0 i
  | succ count ih =>
      let first := circuitFormula a.length one zero (terms 0)
      let rest := circuitLayer (a.length + stride) stride one zero
        (fun j : Fin count => terms j.succ)
      let a' := circuitTrace a first
      have hfirst : first.length = stride := by rw [circuitFormula_length, hsize]
      have hlen : a'.length = a.length + stride := by rw [circuitTrace_length, hfirst]
      rw [circuitLayer_succ]
      change (circuitTrace a (first ++ rest)).get _ = _
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero, Nat.zero_add, Nat.one_mul]
        have hpos : 0 < stride := by rw [← hsize 0]; omega
        rw [circuitTrace_append_get a first rest (by rw [hfirst]; omega), ← hfirst]
        exact circuitFormula_eval a (terms 0) hone hzero htrue hfalse (hterms 0)
      · have ht : one.eval a' = true :=
          (circuitTrace_preserves_lit a first one hone).trans htrue
        have hf : zero.eval a' = false :=
          (circuitTrace_preserves_lit a first zero hzero).trans hfalse
        have hs : ∀ k term, term ∈ terms (Fin.succ k) →
            ∀ wire ∈ term, wire.var < a'.length := by
          intro k term hterm wire hw
          rw [hlen]
          exact (hterms k.succ term hterm wire hw).trans_le (Nat.le_add_right _ _)
        have hvalue := ih a' (fun k => terms k.succ) (fun k => hsize k.succ)
          (by omega) (by omega) ht hf hs j
        have hpos : a.length + (j.succ.val + 1) * stride - 1 =
            a'.length + (j.val + 1) * stride - 1 := by
          simp only [Fin.val_succ, hlen, Nat.add_mul, Nat.one_mul]
          omega
        rw [circuitTrace_append, hpos]
        change (circuitTrace a' (circuitLayer (a.length + stride) stride one zero
          (fun k : Fin count => terms k.succ))).get _ = _
        rw [← hlen, hvalue]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        constructor
        · rintro ⟨term, hm, he⟩
          have hstable := circuitTrace_preserves_term a first term (hterms j.succ term hm)
          exact ⟨term, hm, hstable.symm.trans he⟩
        · rintro ⟨term, hm, he⟩
          have hstable := circuitTrace_preserves_term a first term (hterms j.succ term hm)
          exact ⟨term, hm, hstable.trans he⟩

end Permanents
