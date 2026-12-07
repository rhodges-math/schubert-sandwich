import SchubertSandwich.Permanents.WeightedControlledBlocks
import SchubertSandwich.Permanents.SignedPermanentForced
import SchubertSandwich.Permanents.SignedPermanentReindex

/-! # Contracting selected controlled edges

A last private vertex either stays on its loop or forces its source-to-target edge.
Injective sources ensure that the resulting column update preserves every other private
incoming row. Induction contracts all selected edges in the finite fold order.
-/

namespace Permanents

private theorem oneOut_zero_incoming {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (A : Matrix ι ι R) (target : ι) :
    permanent (oneOutMatrix A target (fun _ => 0) 1 1) = permanent A := by
  rw [permanent_oneOutMatrix_unit]
  have hr : (fun j => A target j + (1 : R) * 0) = A target := by funext j; simp
  exact congrArg permanent ((congrArg (A.updateRow target) hr).trans
    (Matrix.updateRow_eq_self A target))

private theorem oneOut_forced_column {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (A : Matrix ι ι R) (target source : ι) :
    permanent (oneOutMatrix A target (fun j => if j = source then 1 else 0) 1 0) =
      permanent (A.updateCol source (fun i => if i = target then 1 else 0)) := by
  rw [permanent_oneOutMatrix, zero_mul, one_mul, zero_add]
  exact permanent_forceRow_eq_forceCol A target source

/-- Distinct controlled sources contract exactly to the selected forced-column updates. -/
theorem permanent_controlledMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] {m : ℕ} (A : Matrix ι ι R) (source target : Fin m → ι)
    (selected : Fin m → Bool) (hsource : Function.Injective source) :
    permanent (controlledMatrix A source target selected) =
      permanent (controlledColumns A source target selected) := by
  induction m generalizing A with
  | zero =>
    let e : ι ≃ ι ⊕ Fin 0 :=
      { toFun := Sum.inl
        invFun := Sum.elim id Fin.elim0
        left_inv := fun _ => rfl
        right_inv := fun vertex => by
          cases vertex with
          | inl i => rfl
          | inr k => exact Fin.elim0 k }
    have hm : (controlledMatrix A source target selected).submatrix e e = A := by
      funext i j
      rfl
    exact (permanent_reindex _ e e).symm.trans (congrArg permanent hm)
  | succ m ih =>
    let src : Fin m → ι := fun k => source k.castSucc
    let tgt : Fin m → ι := fun k => target k.castSucc
    let flags : Fin m → Bool := fun k => selected k.castSucc
    let old := controlledMatrix A src tgt flags
    let e := controlledLastEquiv (ι := ι) m
    have hinj : Function.Injective src := by
      intro i j h
      exact Fin.castSucc_injective m (hsource h)
    have hfresh (k : Fin m) : src k ≠ source (Fin.last m) :=
      hsource.ne (Fin.castSucc_ne_last k)
    cases hb : selected (Fin.last m) with
    | false =>
      have hcols : controlledColumns A source target selected =
          controlledColumns A src tgt flags := by
        simpa only [hb, Bool.false_eq_true, ite_false] using
          controlledColumns_last A source target selected
      calc
        _ = permanent ((controlledMatrix A source target selected).submatrix e e) :=
          (permanent_reindex _ e e).symm
        _ = permanent (oneOutMatrix old (.inl (target (Fin.last m))) (fun _ => 0) 1 1) := by
          simpa only [hb, Bool.false_eq_true, ite_false] using
            congrArg permanent (controlledMatrix_last A source target selected)
        _ = permanent old := oneOut_zero_incoming _ _
        _ = permanent (controlledColumns A src tgt flags) := ih A src tgt flags hinj
        _ = _ := congrArg permanent hcols.symm
    | true =>
      let next := A.updateCol (source (Fin.last m))
        (fun i => if i = target (Fin.last m) then 1 else 0)
      have hcols : controlledColumns A source target selected =
          controlledColumns next src tgt flags := by
        simpa only [hb, ite_true] using controlledColumns_last A source target selected
      calc
        _ = permanent ((controlledMatrix A source target selected).submatrix e e) :=
          (permanent_reindex _ e e).symm
        _ = permanent (oneOutMatrix old (.inl (target (Fin.last m)))
            (fun j => if j = .inl (source (Fin.last m)) then 1 else 0) 1 0) := by
          simpa only [hb, ite_true] using
            congrArg permanent (controlledMatrix_last A source target selected)
        _ = permanent (old.updateCol (.inl (source (Fin.last m)))
            (fun i => if i = .inl (target (Fin.last m)) then 1 else 0)) :=
          oneOut_forced_column _ _ _
        _ = permanent (controlledMatrix next src tgt flags) :=
          congrArg permanent (controlledMatrix_forceCol A src tgt flags
            (source (Fin.last m)) (target (Fin.last m)) hfresh)
        _ = permanent (controlledColumns next src tgt flags) := ih next src tgt flags hinj
        _ = _ := congrArg permanent hcols.symm

end Permanents
