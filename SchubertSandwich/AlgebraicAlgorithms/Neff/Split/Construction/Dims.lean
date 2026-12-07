import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairSchedule

/-! # Dimension bookkeeping for composed schedules

The four dimensions of a composite schedule depend only on the dimensions of its parts.
These lemmas let index-independence of dimensions be proved compositionally, avoiding
expensive definitional unfolding. -/

namespace RelativizedClasses

namespace LayerSchedule

/-- Width, depth, literal count and result count. -/
def dims (s : LayerSchedule) : ℕ × ℕ × ℕ × ℕ := (s.width, s.depth, s.literalCount, s.resultCount)

/-- The schedule with the same dimensions and only constant gates. -/
def dimOnly (s : LayerSchedule) : LayerSchedule :=
  { s with gate := fun _ _ => .constant false }

/-- Equal dimensions give the same dimension-only schedule. -/
theorem dimOnly_eq {s t : LayerSchedule} (h : s.dims = t.dims) : s.dimOnly = t.dimOnly := by
  cases s; cases t
  simp only [dims, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The dimension tuple determines the width. -/
theorem width_eq_of_dims {s t : LayerSchedule} (h : s.dims = t.dims) : s.width = t.width :=
  congrArg Prod.fst h

/-- The dimension tuple determines the depth. -/
theorem depth_eq_of_dims {s t : LayerSchedule} (h : s.dims = t.dims) : s.depth = t.depth :=
  congrArg (fun x => x.2.1) h

/-- The dimension tuple determines the input count. -/
theorem literalCount_eq_of_dims {s t : LayerSchedule} (h : s.dims = t.dims) :
    s.literalCount = t.literalCount :=
  congrArg (fun x => x.2.2.1) h

/-- The dimension tuple determines the output count. -/
theorem resultCount_eq_of_dims {s t : LayerSchedule} (h : s.dims = t.dims) :
    s.resultCount = t.resultCount :=
  congrArg (fun x => x.2.2.2) h

private theorem dims_routeInto_dimOnly (s t : LayerSchedule) (r : ℕ → AddressedGate) :
    (s.routeInto t r).dims = (s.dimOnly.routeInto t.dimOnly (fun _ => .constant false)).dims := rfl

/-- Routed composition has the same dimensions for equal input schedule shapes. -/
theorem dims_routeInto {s t s' t' : LayerSchedule} {r r' : ℕ → AddressedGate}
    (hs : s.dims = s'.dims) (ht : t.dims = t'.dims) :
    (s.routeInto t r).dims = (s'.routeInto t' r').dims := by
  rw [dims_routeInto_dimOnly s t r, dims_routeInto_dimOnly s' t' r', dimOnly_eq hs, dimOnly_eq ht]

/-- The parallel pair has room for its two branches and both output blocks. -/
theorem pairDims_width (a b : LayerSchedule) : (a.parallelPair b).width =
    max (max a.literalCount (2 * max a.width b.width)) (a.resultCount + b.resultCount) := rfl

/-- The parallel pair pads to the longer branch and adds two routing layers. -/
theorem pairDims_depth (a b : LayerSchedule) :
    (a.parallelPair b).depth = (0 + (1 + (a.depth + (max a.depth b.depth - a.depth)))) +
      (1 + 0) := rfl

/-- The parallel pair takes the first schedule's input count. -/
theorem pairDims_literalCount (a b : LayerSchedule) :
    (a.parallelPair b).literalCount = a.literalCount := rfl

/-- The outputs of both schedules contribute to the parallel pair's output count. -/
theorem pairDims_resultCount (a b : LayerSchedule) :
    (a.parallelPair b).resultCount = a.resultCount + b.resultCount := rfl

/-- Pairing schedules in parallel depends only on their dimensions. -/
theorem dims_parallelPair {a b a' b' : LayerSchedule} (ha : a.dims = a'.dims) (hb : b.dims
    = b'.dims) :
    (a.parallelPair b).dims = (a'.parallelPair b').dims := by
  have h1 := width_eq_of_dims ha
  have h2 := depth_eq_of_dims ha
  have h3 := literalCount_eq_of_dims ha
  have h4 := resultCount_eq_of_dims ha
  have h5 := width_eq_of_dims hb
  have h6 := depth_eq_of_dims hb
  have h8 := resultCount_eq_of_dims hb
  unfold dims
  rw [pairDims_width a b, pairDims_width a' b', pairDims_depth a b, pairDims_depth a' b',
    pairDims_literalCount a b, pairDims_literalCount a' b', pairDims_resultCount a b,
    pairDims_resultCount a' b', h1, h2, h3, h4, h5, h6, h8]

private theorem dims_carryAlong_dimOnly (s : LayerSchedule) (extra : ℕ) :
    (s.carryAlong extra).dims = (s.dimOnly.carryAlong extra).dims := rfl

end LayerSchedule

end RelativizedClasses
