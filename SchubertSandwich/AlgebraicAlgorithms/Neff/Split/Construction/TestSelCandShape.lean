import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandProgram

/-! # Candidate bank: all slot arms have the same shape

The arms of different slots differ only in gates and in the degree index of the root core, so
their widths, depths and literal counts agree. -/

namespace RelativizedClasses

open Complexity

/-- Equal dimensions. -/
def SameShape (A B : LayerSchedule) : Prop :=
  A.width = B.width ∧ A.depth = B.depth ∧ A.literalCount = B.literalCount ∧ A.resultCount
    = B.resultCount

/-- The register-file update's shape depends only on input shapes and word dimensions. -/
theorem fileStep_same {M M' op op' : LayerSchedule} (hM : SameShape M M') (hop : SameShape op op')
    (W n m : ℕ) (sel sel' route route' : ℕ → AddressedGate) :
    SameShape (fileStep M W n m op sel route) (fileStep M' W n m op' sel' route') := by
  obtain ⟨a, b, c, e, f, g, h⟩ := M
  obtain ⟨a', b', c', e', f', g', h'⟩ := M'
  obtain ⟨oa, ob, oc, oe, of, og, oh⟩ := op
  obtain ⟨oa', ob', oc', oe', of', og', oh'⟩ := op'
  obtain ⟨h1, h2, h3, h4⟩ := hM
  obtain ⟨k1, k2, k3, k4⟩ := hop
  dsimp only at h1 h2 h3 h4 k1 k2 k3 k4
  subst h1 h2 h3 h4 k1 k2 k3 k4
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Instructions with the same size and operation shape. -/
def InstrSame (q : ℕ) (ι ι' : Instr) : Prop := ι.size = ι'.size ∧ SameShape (ι.op q) (ι'.op q)

/-- Positionwise equal instruction shapes preserve equal dimensions for the executed programs. -/
theorem runProg_same (q : ℕ) :
    ∀ {prog prog' : List Instr}, List.Forall₂ (InstrSame q) prog prog' →
      ∀ {M M' : LayerSchedule} (k : ℕ), SameShape M M' →
        SameShape (runProg q prog M k) (runProg q prog' M' k)
  | [], [], .nil, _, _, _, hM => hM
  | ι :: rest, ι' :: rest', .cons ⟨hs, hop⟩ hrest, M, M', k, hM => by
    show SameShape (runProg q rest (ι.step M q k) (k + ι.size))
      (runProg q rest' (ι'.step M' q k) (k + ι'.size))
    rw [Instr.step_eq, Instr.step_eq, ← hs]
    exact runProg_same q hrest _ (fileStep_same hM hop _ _ _ _ _ _ _)

/-- Changing only routing changes no dimensions of a scheduled composition. -/
theorem routeInto_same {s s' t t' : LayerSchedule} (hs : SameShape s s') (ht : SameShape t t')
    (route route' : ℕ → AddressedGate) :
    SameShape (s.routeInto t route) (s'.routeInto t' route') := by
  obtain ⟨a, b, c, e, f, g, h⟩ := s
  obtain ⟨a', b', c', e', f', g', h'⟩ := s'
  obtain ⟨oa, ob, oc, oe, of, og, oh⟩ := t
  obtain ⟨oa', ob', oc', oe', of', og', oh'⟩ := t'
  obtain ⟨h1, h2, h3, h4⟩ := hs
  obtain ⟨k1, k2, k3, k4⟩ := ht
  dsimp only at h1 h2 h3 h4 k1 k2 k3 k4
  subst h1 h2 h3 h4 k1 k2 k3 k4
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A parallel pair depends in shape only on the dimensions of its component schedules. -/
theorem parallelPair_same {s s' t t' : LayerSchedule} (hs : SameShape s s') (ht : SameShape t t') :
    SameShape (s.parallelPair t) (s'.parallelPair t') := by
  obtain ⟨a, b, c, e, f, g, h⟩ := s
  obtain ⟨a', b', c', e', f', g', h'⟩ := s'
  obtain ⟨oa, ob, oc, oe, of, og, oh⟩ := t
  obtain ⟨oa', ob', oc', oe', of', og', oh'⟩ := t'
  obtain ⟨h1, h2, h3, h4⟩ := hs
  obtain ⟨k1, k2, k3, k4⟩ := ht
  dsimp only at h1 h2 h3 h4 k1 k2 k3 k4
  subst h1 h2 h3 h4 k1 k2 k3 k4
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Every schedule has the same shape as itself. -/
theorem SameShape.refl (A : LayerSchedule) : SameShape A A := ⟨rfl, rfl, rfl, rfl⟩

/-- A remainder circuit's dimensions are independent of its requested row index. -/
theorem rcSchedule_same (q d j j' : ℕ) : SameShape (rcSchedule q d j) (rcSchedule q d j') :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The root execution core uses the same dimensions for every quotient-row index. -/
theorem rootCore_same (q d j j' : ℕ) : SameShape (rootCore q d j) (rootCore q d j') :=
  routeInto_same (SameShape.refl _)
    (parallelPair_same (rcSchedule_same q d j j')
      (parallelPair_same (rcSchedule_same q d (j + 1) (j' + 1)) (SameShape.refl _))) _ _

/-- Changing the candidate index leaves every instruction's shape unchanged. -/
theorem candInstrs_same (q d r c s s' : ℕ) :
    ∀ f ∈ candInstrs, InstrSame q (f q d r c s) (f q d r c s') := by
  intro f hf
  simp only [candInstrs, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, rootCore_same q d _ _⟩
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Two mapped lists are pointwise related when their maps are related on the input list. -/
theorem map_forall₂ {α β : Type*} {R : β → β → Prop} (g h : α → β) :
    ∀ l : List α, (∀ a ∈ l, R (g a) (h a)) → List.Forall₂ R (l.map g) (l.map h)
  | [], _ => .nil
  | a :: l, H => .cons (H a (List.mem_cons_self ..)) (map_forall₂ g h l fun b hb => H b
    (List.mem_cons_of_mem _ hb))

/-- Candidate arms of the same degree and precision have the same shape. -/
theorem candArm_same (q d r c s s' : ℕ) : SameShape (candArm q d r c s) (candArm q d r c s') :=
  runProg_same q (map_forall₂ _ _ candInstrs (candInstrs_same q d r c s s')) 0 ⟨rfl, rfl, rfl, rfl⟩

end RelativizedClasses
