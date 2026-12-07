import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction2.TestStageKit
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairSchedule

/-! # Tests layer: shape congruences

Families of schedules whose parameters enter only through routes have equal width, depth and
literal and result counts, but proving this by `rfl` makes the elaborator compare the routes. These
lemmas prove the equalities one combinator at a time from the shapes of the components.
-/

namespace RelativizedClasses

/-- Width, depth, literal count and result count. -/
def LayerSchedule.shape (s : LayerSchedule) : ℕ × ℕ × ℕ × ℕ :=
  (s.width, s.depth, s.literalCount, s.resultCount)

/-- Equal shape tuples give equal widths. -/
theorem LayerSchedule.shape_width {s s' : LayerSchedule} (h : s.shape = s'.shape) :
    s.width = s'.width := congrArg (fun x => x.1) h

/-- Equal shape tuples give equal depths. -/
theorem LayerSchedule.shape_depth {s s' : LayerSchedule} (h : s.shape = s'.shape) :
    s.depth = s'.depth := congrArg (fun x => x.2.1) h

/-- Equal shape tuples give equal input counts. -/
theorem LayerSchedule.shape_literalCount {s s' : LayerSchedule} (h : s.shape = s'.shape) :
    s.literalCount = s'.literalCount := congrArg (fun x => x.2.2.1) h

/-- Equal shape tuples give equal output counts. -/
theorem LayerSchedule.shape_resultCount {s s' : LayerSchedule} (h : s.shape = s'.shape) :
    s.resultCount = s'.resultCount := congrArg (fun x => x.2.2.2) h

/-- Routed composition depends in shape only on its two schedule shapes. -/
theorem LayerSchedule.routeInto_shape {s s' t t' : LayerSchedule} (hs : s.shape = s'.shape)
    (ht : t.shape = t'.shape) (r r' : ℕ → AddressedGate) :
    (s.routeInto t r).shape = (s'.routeInto t' r').shape := by
  obtain ⟨sw, sd, sl, sr, _, _, sg⟩ := s
  obtain ⟨sw', sd', sl', sr', _, _, sg'⟩ := s'
  obtain ⟨tw, td, tl, tr, _, _, tg⟩ := t
  obtain ⟨tw', td', tl', tr', _, _, tg'⟩ := t'
  simp only [LayerSchedule.shape, Prod.mk.injEq] at hs ht
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
  rfl

/-- Carrying extra bits preserves equality of schedule shapes. -/
theorem LayerSchedule.carryAlong_shape {s s' : LayerSchedule} (hs : s.shape = s'.shape)
    (extra : ℕ) :
    (s.carryAlong extra).shape = (s'.carryAlong extra).shape := by
  obtain ⟨sw, sd, sl, sr, _, _, sg⟩ := s
  obtain ⟨sw', sd', sl', sr', _, _, sg'⟩ := s'
  simp only [LayerSchedule.shape, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
  rfl

/-- An extension that keeps the source depends in shape only on the two stages. -/
theorem LayerSchedule.extendWith_shape {s s' t t' : LayerSchedule} (hs : s.shape = s'.shape)
    (ht : t.shape = t'.shape) (r r' : ℕ → AddressedGate) :
    (s.extendWith t r).shape = (s'.extendWith t' r').shape := by
  have hw : s.width = s'.width := LayerSchedule.shape_width hs
  have hc : (t.carryAlong s.width).shape = (t'.carryAlong s'.width).shape := by
    rw [hw]; exact LayerSchedule.carryAlong_shape ht _
  exact LayerSchedule.routeInto_shape hs hc _ _

/-- The size parameters alone determine a padded parallel family's shape. -/
theorem parallelScheduleFamily_shape (f f' : ℕ → LayerSchedule) (n W D : ℕ) :
    (parallelScheduleFamily f n W D).shape = (parallelScheduleFamily f' n W D).shape := rfl

/-- Two bit sources of equal width have the same shape. -/
theorem bitSource_shape {a b : ℕ} (h : a = b) : (bitSource a).shape = (bitSource b).shape := by
  rw [h]

/-- Two broadcasts with equal representative shapes and the same block count have the same shape. -/
theorem broadcastFamily_shape {f f' : ℕ → LayerSchedule} (h : (f 0).shape = (f' 0).shape) (n : ℕ) :
    (broadcastFamily f n).shape = (broadcastFamily f' n).shape := by
  have hl := LayerSchedule.shape_literalCount h
  have hw := LayerSchedule.shape_width h
  have hd := LayerSchedule.shape_depth h
  change ((bitSource (f 0).literalCount).routeInto (parallelScheduleFamily f n (f 0).width
    (f 0).depth)
      (broadcastFamilyRoute (f 0).width (f 0).literalCount)).shape =
    ((bitSource (f' 0).literalCount).routeInto (parallelScheduleFamily f' n (f' 0).width
      (f' 0).depth)
      (broadcastFamilyRoute (f' 0).width (f' 0).literalCount)).shape
  apply LayerSchedule.routeInto_shape (bitSource_shape hl)
  rw [hw, hd]
  exact parallelScheduleFamily_shape _ _ _ _ _

/-- Padding equally shaped schedules to the same width preserves their shape equality. -/
theorem LayerSchedule.zeroExtend_shape {s s' : LayerSchedule} (hs : s.shape = s'.shape) {W W' : ℕ}
    (hW : W = W') (h : s.width ≤ W) (h' : s'.width ≤ W') :
    (s.zeroExtend W h).shape = (s'.zeroExtend W' h').shape := by
  subst hW
  obtain ⟨sw, sd, sl, sr, _, _, sg⟩ := s
  obtain ⟨sw', sd', sl', sr', _, _, sg'⟩ := s'
  simp only [LayerSchedule.shape, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
  rfl

/-- Holding results for the same number of layers preserves shape equality. -/
theorem LayerSchedule.holdResults_shape {s s' : LayerSchedule} (hs : s.shape = s'.shape) {e e' : ℕ}
    (he : e = e') : (s.holdResults e).shape = (s'.holdResults e').shape := by
  subst he
  obtain ⟨sw, sd, sl, sr, _, _, sg⟩ := s
  obtain ⟨sw', sd', sl', sr', _, _, sg'⟩ := s'
  simp only [LayerSchedule.shape, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
  rfl

/-- Equal component shapes give equal shapes after parallel pairing. -/
theorem LayerSchedule.parallelPair_shape {a a' b b' : LayerSchedule} (ha : a.shape = a'.shape)
    (hb : b.shape = b'.shape) : (a.parallelPair b).shape = (a'.parallelPair b').shape := by
  have haw := LayerSchedule.shape_width ha
  have had := LayerSchedule.shape_depth ha
  have har := LayerSchedule.shape_resultCount ha
  have hbw := LayerSchedule.shape_width hb
  have hbd := LayerSchedule.shape_depth hb
  have hbr := LayerSchedule.shape_resultCount hb
  apply LayerSchedule.routeInto_shape _ (bitSource_shape (by rw [har, hbr]))
  apply broadcastFamily_shape
  change ((a.holdResults (max a.depth b.depth - a.depth)).zeroExtend (max a.width b.width)
      (le_max_left a.width b.width)).shape =
    ((a'.holdResults (max a'.depth b'.depth - a'.depth)).zeroExtend (max a'.width b'.width)
      (le_max_left a'.width b'.width)).shape
  exact LayerSchedule.zeroExtend_shape
    (LayerSchedule.holdResults_shape ha (by rw [had, hbd])) (by rw [haw, hbw]) _ _

end RelativizedClasses
