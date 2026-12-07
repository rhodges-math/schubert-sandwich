import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory

/-! # Run a compositional gate directory on a canonical indexed request -/

namespace RelativizedClasses

open Complexity

private theorem headTrue_fpPred {f : List Bool → List Bool} (hf : f ∈ FP) :
    FPPred (fun x => (f x).head? = some true) := by
  let padded := fun x => f x ++ [false]
  let verdict := fun x => decide ((f x).head? = some true)
  have hpad : padded ∈ FP := Cobham.appendFn_mem_FP hf (constFn_mem_FP [false])
  refine ⟨verdict, ?_, fun x => by simp [verdict]⟩
  refine mem_FP_of_eq (Cobham.selectHeadFn_mem_FP hpad (constFn_mem_FP [true])
    (constFn_mem_FP [false])) fun x => ?_
  cases h : f x with
  | nil => simp [padded, verdict, h, Cobham.selectHead]
  | cons b rest => cases b <;> simp [padded, verdict, h, Cobham.selectHead]

/-- The short input parser, complete dimensions and finite gate description
together form a polynomial-time connection directory. -/
theorem LayerDirectory.answer_mem_FP {family : List Bool → LayerSchedule}
    (h : LayerDirectory family) :
    parallelDirectoryAnswer (fun shape => (family shape).circuit) ∈ FP := by
  let req := fun x => pairSnd x
  let address := fun x => (req x).drop 1
  let layer := fun x => Nat.fromBitsLE (pairFst (address x))
  let wire := fun x => Nat.fromBitsLE (pairSnd (address x))
  have hreq : req ∈ FP := pairSnd_mem_FP
  have haddr : address ∈ FP := drop_mem_FP hreq (UnaryFn.const 1)
  have hl : DirectoryNat layer := DirectoryNat.read (mem_FP_comp haddr pairFst_mem_FP)
  have hw : DirectoryNat wire := DirectoryNat.read (mem_FP_comp haddr pairSnd_mem_FP)
  let depth := h.depth.comp pairFst_mem_FP
  let width := h.width.comp pairFst_mem_FP
  have hdims := mem_FP_pair h.literalCount
    (mem_FP_pair h.resultCount (mem_FP_pair h.depth h.width))
  have hdim := mem_FP_comp pairFst_mem_FP hdims
  have hgate := (h.router pairFst_mem_FP hl hw).code_mem_FP width
  have valid := (hl.lt depth).and (hw.lt width)
  have instructions := FPPred.ite_mem_FP valid hgate (constFn_mem_FP [false, false, false])
  refine mem_FP_of_eq (FPPred.ite_mem_FP (headTrue_fpPred hreq) instructions hdim) fun x => ?_
  have hcase (b : Bool) (rest : List Bool) (he : pairSnd x = b :: rest) :
      address x = rest := by simp [address, req, he]
  cases he : pairSnd x with
  | nil =>
    have hh : ¬ (req x).head? = some true := by simp [req, he]
    rw [ite_eq_right hh]
    dsimp only [parallelDirectoryAnswer]
    rw [he]
    rfl
  | cons b rest =>
    cases b
    · have hh : ¬ (req x).head? = some true := by simp [req, he]
      rw [ite_eq_right hh]
      dsimp only [parallelDirectoryAnswer]
      rw [he]
      rfl
    · have hh : (req x).head? = some true := by simp [req, he]
      rw [ite_eq_left hh]
      dsimp only [parallelDirectoryAnswer]
      rw [he]
      simp only [layer, wire, hcase true rest he]
      by_cases hv : Nat.fromBitsLE (pairFst rest) < (family (pairFst x)).depth ∧
          Nat.fromBitsLE (pairSnd rest) < (family (pairFst x)).width
      · rw [ite_eq_left hv]
        simp only [directoryAnswerFor, dite_eq_left hv]
      · rw [ite_eq_right hv]
        simp only [directoryAnswerFor, dite_eq_right hv]

end RelativizedClasses
