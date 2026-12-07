import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.Assembly

/-! # Correctness of the padded tree with its leaf stage, for one shape -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- The padded split tree computes the rational leaf records from the encoded input polynomial. -/
theorem neffTreeSchedule_correct (C : LayerSchedule) (q B : ℕ) (s : NeffRealSplitShape)
    (hLit : C.literalCount = scaledPolynomialRecordWidth q)
    (hres : C.resultCount = 2 * scaledPolynomialRecordWidth q)
    (hq : 0 < q) (hn : s.budget.initialDegree < 2 ^ q) (hin : s.inputBits ≤ B) (hB : B < 2 ^ q)
    (step : ∀ (radius separation : ℝ) (P : ℚ[X]) (rec : GaussianScaledPolynomial),
      s.budget.Guard radius separation → s.budget.Valid radius separation P →
      NeffNodeRecord s.budget.initialDegree B rec P →
      ∃ left right : GaussianScaledPolynomial,
        NeffNodeRecord s.budget.initialDegree B left (neffPaddedChildren s.budget.split P).1 ∧
        NeffNodeRecord s.budget.initialDegree B right (neffPaddedChildren s.budget.split P).2 ∧
        ∀ i : Fin (2 * scaledPolynomialRecordWidth q),
          C.contents (fun k => scaledPolynomialRecordBits rec (Fin.cast hLit k)) C.depth i.val =
            carryInputs (scaledPolynomialRecordBits left) (scaledPolynomialRecordBits right) i)
    {d : ℕ} (hd : d = s.treeDepth) :
    ∃ hLiteral : (neffTreeSchedule C q d).literalCount = scaledPolynomialRecordWidth q,
      (neffTreeSchedule C q d).resultCount = s.leafCount * neffRealSplitRecordWidth q ∧
      ∀ (p : GaussianScaledPolynomial) (radius separation : ℝ),
        s.Fits p → s.budget.Guard radius separation →
        s.budget.Valid radius separation (s.polynomial p) →
        ∃ records : Fin s.leafCount → Option GaussianFraction,
          (∀ i, (records i).map (fun z => z.value.re) = s.leaf p i) ∧
          (∀ i z, records i = some z →
            z.imag = 0 ∧ z.real.natAbs < 2 ^ (2 ^ q - 1) ∧ z.denominator < 2 ^ (2 ^ q - 1)) ∧
          ∀ (i : Fin s.leafCount) (j : Fin (neffRealSplitRecordWidth q)),
            (neffTreeSchedule C q d).contents
              (fun k => scaledPolynomialRecordBits p (Fin.cast hLiteral k))
              (neffTreeSchedule C q d).depth (i.val * neffRealSplitRecordWidth q + j.val) =
              neffRealSplitRecordBit (records i) j := by
  subst hd
  refine ⟨hLit, rfl, ?_⟩
  intro p radius separation hfit hguard hvalid
  let n := s.budget.initialDegree
  let R := neffRealSplitRecordWidth q
  let W := scaledPolynomialRecordWidth q
  let L := leafSchedule q
  let T := binaryTreeSchedule C s.treeDepth
  let root : Fin C.literalCount → Bool := fun k => scaledPolynomialRecordBits p (Fin.cast hLit k)
  have hres' : C.resultCount = 2 * C.literalCount := by rw [hres, hLit]
  have inv0 : NeffTreeInv C q n B hLit s.budget radius separation root (s.polynomial p) :=
    ⟨p, hvalid, s.root_record hfit hin, rfl⟩
  have hnode := fun i : Fin (2 ^ s.treeDepth) =>
    paddedBinaryNode_induction (treeBitChildren C) (neffPaddedChildren s.budget.split)
      (NeffTreeInv C q n B hLit s.budget radius separation)
      (neffTreeInv_step C q n B hLit s.budget hguard
        (fun P r hv hr => step radius separation P r hguard hv hr)) inv0 s.treeDepth i
  choose rec _hv hrec hbits using hnode
  set node : Fin (2 ^ s.treeDepth) → ℚ[X] :=
    paddedBinaryNode (neffPaddedChildren s.budget.split) (s.polynomial p) s.treeDepth with hnode_def
  have hpow : 2 ^ B ≤ 2 ^ (2 ^ q - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨fun i => neffLeafRecord (rec i) (node i), ?_, ?_, ?_⟩
  · intro i
    have e : s.leaf p i = neffLinearLeaf (node i) := by
      unfold NeffRealSplitShape.leaf
      exact congrArg neffLinearLeaf (paddedBinaryNode_eq_getD _ _ 1 _ i).symm
    rw [e]
    change Option.map _ (neffLeafRecord (rec i) (node i)) = _
    unfold neffLeafRecord neffLinearLeaf
    by_cases h1 : (node i).natDegree = 1
    · rw [ite_eq_left h1, ite_eq_left h1, Option.map_some]
      apply congrArg some
      rw [← (hrec i).coeff_eq 0, GaussianScaledPolynomial.readCoeff_value_re]
      change (((-((rec i).numerator.coeff 0).re : ℤ) : ℚ) / ((rec i).denominator : ℚ)) = _
      push_cast
      ring
    · rw [ite_eq_right h1, ite_eq_right h1]
      rfl
  · intro i z hz
    change neffLeafRecord (rec i) (node i) = some z at hz
    unfold neffLeafRecord at hz
    by_cases h1 : (node i).natDegree = 1
    · rw [ite_eq_left h1, Option.some.injEq] at hz
      subst hz
      refine ⟨rfl, ?_, ?_⟩
      · change (-((rec i).numerator.coeff 0).re).natAbs < _
        rw [Int.natAbs_neg]
        exact ((hrec i).real_lt 0).trans_le hpow
      · exact ((hrec i).denominator_lt).trans_le hpow
    · rw [ite_eq_right h1] at hz
      exact absurd hz (by simp)
  · intro i j
    let T2 := T.routeInto (L.replicate (2 ^ s.treeDepth)) (treeLeafRoute W L.width)
    have e1 := LayerSchedule.routeInto_contents T2 (bitSource (2 ^ s.treeDepth * R))
      (treeCompactRoute R L.width) root
    refine (congrFun e1 _).trans ?_
    refine (bitSource_contents _ ⟨i.val * R + j.val, block_address_lt i j⟩).trans ?_
    have e2 : ∀ F : ℕ → Bool, (treeCompactRoute R L.width (i.val * R + j.val)).eval F =
        F (i.val * L.width + j.val) := by
      intro F
      unfold treeCompactRoute
      rw [AddressedGate.eval, block_address_div i j, block_address_mod i j]
    refine (e2 _).trans ?_
    have e3 := LayerSchedule.routeInto_contents T (L.replicate (2 ^ s.treeDepth))
      (treeLeafRoute W L.width) root
    refine (congrFun e3 _).trans ?_
    let inputs : Fin (2 ^ s.treeDepth) → Fin L.literalCount → Bool := fun b k =>
      T.contents root T.depth (b.val * W + k.val)
    have hnext : (fun k : Fin (L.replicate (2 ^ s.treeDepth)).literalCount =>
        (treeLeafRoute W L.width k.val).eval (T.contents root T.depth)) = L.packBlocks inputs := by
      funext k
      unfold treeLeafRoute LayerSchedule.packBlocks
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd h1 h2
      · exact absurd h3 h1
      · rfl
    refine (congrArg (fun f => (L.replicate (2 ^ s.treeDepth)).contents f
      (L.replicate (2 ^ s.treeDepth)).depth (i.val * L.width + j.val)) hnext).trans ?_
    have hjL : j.val < L.width := j.isLt.trans_le L.resultCount_le
    refine (LayerSchedule.replicate_contents L inputs L.depth i ⟨j.val, hjL⟩).trans ?_
    have hin : inputs i = scaledPolynomialRecordBits (rec i) := by
      funext k
      have e := binaryTreeSchedule_contents C hres' root s.treeDepth i (Fin.cast hLit.symm k)
      have ha : i.val * C.literalCount + (Fin.cast hLit.symm k).val = i.val * W + k.val :=
        congrArg (fun m => i.val * m + k.val) hLit
      refine (congrArg (T.contents root T.depth) ha.symm).trans (e.trans ?_)
      rw [hbits i]
      rfl
    refine (congrArg (fun f => L.contents f L.depth j.val) hin).trans ?_
    exact leafSchedule_contents hq hn hB (hrec i) j

end RelativizedClasses
