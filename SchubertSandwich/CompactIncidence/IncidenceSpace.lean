import SchubertSandwich.CompactIncidence.IncidenceFlagInjection
import SchubertSandwich.CompactIncidence.IncidenceFlagSurjection
import SchubertSandwich.CompactIncidence.PolarParameterSpace
import SchubertSandwich.CompactIncidence.UnitaryTargets

/-! # The incidence space and its polar parametrization

The two unitary matrices and represented flag form a point of the framed
intersection incidence. Surjectivity uses closed disk-word coverage and the
phase diagonals between equal unitary-frame flags. Injectivity uses the
unique normalized representatives for points with strictly interior radii.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties SchubertIntersections Schubert.FinPermutation Set

/-- The fixed frame in the first translate, viewed as an element of the unitary group. -/
def schubertFirstFrame {n : ℕ} (u : Equiv.Perm (Fin n)) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨incidenceRho u, incidenceRho_mem_unitaryGroup u⟩

/-- The intersection of the three Schubert varieties in the prescribed unitary frames. -/
def unitarySchubertIntersection {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (G : UnitaryPair n) : Set (CoordinateFlag ℂ n) :=
  framedSchubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
    (Unitary.toUnits (schubertFirstFrame u)) (Unitary.toUnits G.1, Unitary.toUnits G.2)

/-- The incidence space consists of a target unitary pair and a common flag in the translates. -/
def SchubertIncidenceSpace {n : ℕ} (u v w : Equiv.Perm (Fin n)) :=
  {point : UnitaryPair n × CoordinateFlag ℂ n //
    point.2 ∈ unitarySchubertIntersection u v w point.1}

/-- Project the incidence point to its first two coordinates, the target unitary pair. -/
def incidenceTarget {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (point : SchubertIncidenceSpace u v w) : UnitaryPair n :=
  point.val.1

/-- Project the incidence point to its flag. -/
def incidenceFlag {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (point : SchubertIncidenceSpace u v w) : CoordinateFlag ℂ n :=
  point.val.2

/-- Membership in the intersection is equivalent to the three inverse-translate conditions. -/
theorem mem_unitarySchubertIntersection_iff {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (G : UnitaryPair n) (F : CoordinateFlag ℂ n) :
    F ∈ unitarySchubertIntersection u v w G ↔
      flagTransport n ((Unitary.toUnits (schubertFirstFrame u))⁻¹, F) ∈
        schubertSet (u.trans Fin.revPerm) ∧
      flagTransport n ((Unitary.toUnits G.1)⁻¹, F) ∈ schubertSet (v.trans Fin.revPerm) ∧
      flagTransport n ((Unitary.toUnits G.2)⁻¹, F) ∈ schubertSet w :=
  Iff.rfl

/-- On a target fiber, forgetting the pair gives exactly its flag intersection. -/
def incidenceTargetFiberEquiv {n : ℕ} (u v w : Equiv.Perm (Fin n)) (G : UnitaryPair n) :
    {point : SchubertIncidenceSpace u v w // incidenceTarget point = G} ≃
      unitarySchubertIntersection u v w G where
  toFun point := ⟨incidenceFlag point.val,
    (congrArg (fun g => incidenceFlag point.val ∈ unitarySchubertIntersection u v w g)
      point.property).mp point.val.property⟩
  invFun flag := ⟨⟨(G, flag.val), flag.property⟩, rfl⟩
  left_inv point := Subtype.ext (Subtype.ext (Prod.ext point.property.symm rfl))
  right_inv _ := rfl

/-- Evaluate the unitary pair and flag on the raw lifted coordinates. -/
def liftedIncidencePar {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (x : Fin (schubertWords u v w).dimension → ℝ) : SchubertIncidenceSpace u v w :=
  let words := schubertWords u v w
  let ρ := schubertFirstFrame u
  let M := incidenceMap ρ.val words x
  let h := incidenceMap_mem_unitaryGroup ρ.prop words x
  let G : UnitaryPair n := (⟨M.1, h.1⟩, ⟨M.2, h.2⟩)
  ⟨(G, incidenceSourceFlag ρ words x), incidenceSourceFlag.mem_intersection u v w ρ x G.1 G.2 rfl⟩

/-- The polar parametrization of the complete Schubert incidence space. -/
def incidencePar {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (ω : PolarParameterSpace (schubertWords u v w)) : SchubertIncidenceSpace u v w :=
  liftedIncidencePar u v w (normalizedPolarLift _ ω)

/-- The polar parametrization evaluates identically on every representative in the closed cube. -/
@[simp] theorem incidencePar_wrap {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (x : Fin (schubertWords u v w).dimension → ℝ) (hx : x ∈ Icc 0 1) :
    incidencePar u v w (wrapPolarSource _ x hx) = liftedIncidencePar u v w x := by
  apply Subtype.ext
  refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) ?_
  · exact congrArg Prod.fst (incidenceMap_normalized_wrap _ _ x hx)
  · exact congrArg Prod.snd (incidenceMap_normalized_wrap _ _ x hx)
  · simp only [incidencePar, liftedIncidencePar, incidenceSourceFlag, sourceDisks_normalized_wrap]

/-- The closed disk word coordinates and terminal phases cover the incidence space. -/
theorem incidencePar_surjective {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Function.Surjective (incidencePar u v w) := by
  intro p
  let G := incidenceTarget p
  let F : unitarySchubertIntersection u v w G := ⟨incidenceFlag p, p.property⟩
  obtain ⟨x, hx, hM, hF⟩ := exists_source_of_intersection u v w
    (schubertFirstFrame u) G.1 G.2 F
  refine ⟨wrapPolarSource _ x hx, ?_⟩
  rw [incidencePar_wrap]
  exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hM))
    (Subtype.ext (congrArg Prod.snd hM))) hF)

/-- The same incidence point determines each radius, rotation angle and terminal phase
when all its radii are strictly interior. -/
theorem incidencePar_injOn_interior {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    InjOn (incidencePar u v w) (polarParameterInterior (schubertWords u v w)) := by
  intro ω hω ω' hω' h
  let words := schubertWords u v w
  let x := normalizedPolarLift words ω
  let y := normalizedPolarLift words ω'
  have hW := congrArg (fun p : SchubertIncidenceSpace u v w =>
    ((incidenceTarget p).1.val, (incidenceTarget p).2.val)) h
  have hF := congrArg (incidenceFlag (u := u) (v := v) (w := w)) h
  have hxy : x = y := incidenceSourceFlag.injective_on_normalized_fibers u v w _
    (normalizedPolarLift_mem_Ico words hω) (normalizedPolarLift_mem_Ico words hω')
    (fun i => by
      change 0 < normalizedPolarLift words ω (sourceIndexEquiv words (.inl i))
      rw [normalizedPolarLift_radius]
      exact (hω i).1)
    (fun i => by
      change 0 < normalizedPolarLift words ω' (sourceIndexEquiv words (.inl i))
      rw [normalizedPolarLift_radius]
      exact (hω' i).1) hW hF
  calc
    ω = wrapPolarSource words x (normalizedPolarLift_mem_Icc words ω) :=
      (wrapPolarSource_normalizedPolarLift words ω).symm
    _ = wrapPolarSource words y (normalizedPolarLift_mem_Icc words ω') := by
      let a : Icc (0 : Fin words.dimension → ℝ) 1 := ⟨x, normalizedPolarLift_mem_Icc words ω⟩
      let b : Icc (0 : Fin words.dimension → ℝ) 1 := ⟨y, normalizedPolarLift_mem_Icc words ω'⟩
      have hxy' : a = b := Subtype.ext hxy
      exact congrArg (fun z : Icc (0 : Fin words.dimension → ℝ) 1 =>
        wrapPolarSource words z.val z.property) hxy'
    _ = ω' := wrapPolarSource_normalizedPolarLift words ω'

/-- The polar parametrization is onto and is injective on the interior radii. -/
theorem incidencePar_spec {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Function.Surjective (incidencePar u v w) ∧
      InjOn (incidencePar u v w) (polarParameterInterior (schubertWords u v w)) :=
  ⟨incidencePar_surjective u v w, incidencePar_injOn_interior u v w⟩

/-- Schubert evaluation forgets the flag after the polar parametrization. -/
def evSchub {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    PolarParameterSpace (schubertWords u v w) → UnitaryPair n :=
  incidenceTarget ∘ incidencePar u v w

end CompactIncidence
