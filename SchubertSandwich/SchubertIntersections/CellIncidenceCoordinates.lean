import SchubertSandwich.SchubertIntersections.CellFrames
import SchubertSandwich.SchubertIntersections.IncidenceProper

/-!
# Global coordinates of the open cell incidence

Three affine cell coordinates and two upper triangular invertible frames give
every point of open incidence uniquely. The parameter projection is explicitly
`(M₁ b₂ M₂⁻¹, M₁ b₃ M₃⁻¹)`. No nonemptiness of its fibers is assumed.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

/-- The three affine coordinates and two Borel factors of a cell incidence. -/
structure CellIncidenceCoordinates {n : ℕ} (u v w : Equiv.Perm (Fin n)) where
  /-- The affine coordinates of the first flag in the cell indexed by `u`. -/
  first : CellIndex u → ℂ
  /-- The affine coordinates of the second flag in the cell indexed by `v`. -/
  second : CellIndex v → ℂ
  /-- The affine coordinates of the third flag in the cell indexed by `w`. -/
  third : CellIndex w → ℂ
  /-- The upper triangular factor relating the first and translated second cell frames. -/
  secondBorel : UpperUnits n ℂ
  /-- The upper triangular factor relating the first and translated third cell frames. -/
  thirdBorel : UpperUnits n ℂ

/-- Incidence in the three affine cells, before taking their orbit closures. -/
def openCellIncidence {n : ℕ} (u v w : Equiv.Perm (Fin n)) :=
  threeFlagIncidence (Set.range (cellFlag (R := ℂ) u))
    (Set.range (cellFlag (R := ℂ) v)) (Set.range (cellFlag (R := ℂ) w))

/-- Open-cell incidence satisfies the three closed Schubert conditions. -/
theorem openCellIncidence_subset_incidence {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) : openCellIncidence u v w ⊆ schubertIncidence u v w := by
  rintro q ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← hx]
    exact cellFlag_mem_schubertSet u x
  · rw [← hy]
    exact cellFlag_mem_schubertSet v y
  · rw [← hz]
    exact cellFlag_mem_schubertSet w z

/-- The explicit pair of translating matrices determined by cell/Borel coordinates. -/
def cellIncidenceParameters {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ :=
  (cellFrame u c.first * c.secondBorel.val * (cellFrame v c.second)⁻¹,
    cellFrame u c.first * c.thirdBorel.val * (cellFrame w c.third)⁻¹)

/-- Cell/Borel coordinates produce an open-incidence point. -/
def cellIncidencePoint {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) : openCellIncidence u v w :=
  ⟨(cellFlag u c.first, cellIncidenceParameters c), ⟨⟨c.first, rfl⟩,
    ⟨c.second, (cellFlag_inv_transport_frame_mul u v c.first c.second c.secondBorel).symm⟩,
    ⟨c.third, (cellFlag_inv_transport_frame_mul u w c.first c.third c.thirdBorel).symm⟩⟩⟩

/-- The inverse translate of an incidence flag by its first matrix parameter. -/
def openIncidenceSecondFlag {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (q : openCellIncidence u v w) : CoordinateFlag ℂ n :=
  inverseTranslateSecond n q.val

/-- The inverse translate of an incidence flag by its second matrix parameter. -/
def openIncidenceThirdFlag {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (q : openCellIncidence u v w) : CoordinateFlag ℂ n :=
  inverseTranslateThird n q.val

/-- The first inverse translate reads the second cell coordinate. -/
theorem cellIncidencePoint_secondFlag {n : ℕ}
    {u v w : Equiv.Perm (Fin n)} (c : CellIncidenceCoordinates u v w) :
    openIncidenceSecondFlag (cellIncidencePoint c) = cellFlag v c.second :=
  cellFlag_inv_transport_frame_mul u v c.first c.second c.secondBorel

/-- The second inverse translate reads the third cell coordinate. -/
theorem cellIncidencePoint_thirdFlag {n : ℕ}
    {u v w : Equiv.Perm (Fin n)} (c : CellIncidenceCoordinates u v w) :
    openIncidenceThirdFlag (cellIncidencePoint c) = cellFlag w c.third :=
  cellFlag_inv_transport_frame_mul u w c.first c.third c.thirdBorel

/-- The relative second frame reads the first Borel factor. -/
theorem cellIncidenceParameters_relative_second {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    (cellFrame u c.first)⁻¹ * (cellIncidenceParameters c).1 * cellFrame v c.second =
      c.secondBorel.val := by
  simp only [cellIncidenceParameters, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

/-- The relative third frame reads the second Borel factor. -/
theorem cellIncidenceParameters_relative_third {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    (cellFrame u c.first)⁻¹ * (cellIncidenceParameters c).2 * cellFrame w c.third =
      c.thirdBorel.val := by
  simp only [cellIncidenceParameters, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

/-- The cell and Borel coordinates of an open-incidence point are unique. -/
theorem cellIncidencePoint_injective {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Function.Injective (cellIncidencePoint (u := u) (v := v) (w := w)) := by
  intro c d h
  have hp := congrArg Subtype.val h
  have hx : c.first = d.first := cellFlag_injective u (congrArg Prod.fst hp)
  have h₂ := congrArg (fun q : CoordinateFlag ℂ n ×
      (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) =>
      q.1.transport (((q.2.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ).toLinearEquiv' (q.2.1⁻¹).isUnit.invertible)) hp
  have hy : c.second = d.second := cellFlag_injective v
    ((cellFlag_inv_transport_frame_mul u v c.first c.second c.secondBorel).symm.trans
      (h₂.trans (cellFlag_inv_transport_frame_mul u v d.first d.second d.secondBorel)))
  have h₃ := congrArg (fun q : CoordinateFlag ℂ n ×
      (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) =>
      q.1.transport (((q.2.2⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ).toLinearEquiv' (q.2.2⁻¹).isUnit.invertible)) hp
  have hz : c.third = d.third := cellFlag_injective w
    ((cellFlag_inv_transport_frame_mul u w c.first c.third c.thirdBorel).symm.trans
      (h₃.trans (cellFlag_inv_transport_frame_mul u w d.first d.third d.thirdBorel)))
  have hb₂ : c.secondBorel = d.secondBorel := by
    apply Subtype.ext
    have hh := congrArg (fun g => (cellFrame u c.first)⁻¹ * g * cellFrame v c.second)
      (congrArg (fun q => q.2.1) hp)
    simpa only [cellIncidencePoint, cellIncidenceParameters, hx, hy, mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel, mul_one] using hh
  have hb₃ : c.thirdBorel = d.thirdBorel := by
    apply Subtype.ext
    have hh := congrArg (fun g => (cellFrame u c.first)⁻¹ * g * cellFrame w c.third)
      (congrArg (fun q => q.2.2) hp)
    simpa only [cellIncidencePoint, cellIncidenceParameters, hx, hz, mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel, mul_one] using hh
  cases c
  cases d
  simp_all only

/-- Every point of the open incidence has cell/Borel coordinates. -/
theorem cellIncidencePoint_surjective {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    Function.Surjective (cellIncidencePoint (u := u) (v := v) (w := w)) := by
  rintro ⟨⟨P, g, h⟩, hP, hg, hh⟩
  obtain ⟨x, hx⟩ := hP
  obtain ⟨y, hy⟩ := hg
  obtain ⟨z, hz⟩ := hh
  have hb₂ : (((cellFrame u x)⁻¹ * g * cellFrame v y :
      Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular :=
    (cellFlag_inv_transport_eq_iff u v x y g).mp (by rw [hx]; exact hy.symm)
  have hb₃ : (((cellFrame u x)⁻¹ * h * cellFrame w z :
      Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).IsUpperTriangular :=
    (cellFlag_inv_transport_eq_iff u w x z h).mp (by rw [hx]; exact hz.symm)
  refine ⟨⟨x, y, z, ⟨_, hb₂⟩, ⟨_, hb₃⟩⟩, ?_⟩
  apply Subtype.ext
  apply Prod.ext hx
  apply Prod.ext <;> simp only [cellIncidencePoint, cellIncidenceParameters,
    mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]

/-- The global cell/Borel parametrization of open incidence. -/
def cellIncidenceCoordinatesEquiv {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    CellIncidenceCoordinates u v w ≃ openCellIncidence u v w :=
  Equiv.ofBijective cellIncidencePoint
    ⟨cellIncidencePoint_injective u v w, cellIncidencePoint_surjective u v w⟩

end SchubertIntersections
