import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.DeformBank.Read
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.LiftBank.Prefix

/-! # Lifted sampling constraints along the feasibility deformation -/

namespace PolynomialSystems

open MvPolynomial

/-- Embed the diagonal moment in the lifted spatial prefix of the ambient variables. -/
noncomputable def spatialMomentConstraint {n k : ℕ} (h : n ≤ k) (d : ℕ) (v : ℤ) :
    MvPolynomial (Fin (k + 1)) ℤ :=
  rename (Fin.castLE (Nat.succ_le_succ h))
    (diagonalMomentConstraint d v : MvPolynomial (Fin (n + 1)) ℤ)

/-- The spatial embedding leaves every radix address of the moment unchanged. -/
theorem radixPolynomial_spatialMoment {n k : ℕ} (h : n ≤ k) (base d : ℕ) (v : ℤ) :
    radixPolynomial base (spatialMomentConstraint h d v) =
      radixPolynomial base (diagonalMomentConstraint d v : MvPolynomial (Fin (n + 1)) ℤ) := by
  rw [spatialMomentConstraint]
  exact eval₂Hom_rename Polynomial.C (Fin.castLE (Nat.succ_le_succ h))
    (fun i : Fin (k + 1) => Polynomial.X ^ (base ^ i.val)) _

/-- Spatial embedding preserves the moment's degree bound. -/
theorem spatialMomentConstraint_degree_le {n k : ℕ} (h : n ≤ k) (d : ℕ) (v : ℤ) :
    (spatialMomentConstraint h d v).totalDegree ≤ d :=
  (totalDegree_rename_le _ _).trans (diagonalMomentConstraint_degree_le d v)

/-- The flat feasibility line for each first occurrence in the sampling address. -/
noncomputable def samplingDeformationPolynomial {k m n d : ℕ}
    (h : n ≤ k) (g : Fin m → MvPolynomial (Fin k) ℤ) (s : SamplingShape m n d) (row : Fin (n + 1)) :
    MvPolynomial (Fin (k + 2)) ℤ := by
  classical
  exact if firstActiveRow s.rows row then
    flatPolynomialLine (samplingLiftActivePolynomial g s row)
      (spatialMomentConstraint h d (samplingRowValue (s.rows row) : ℤ))
    else 0

private theorem liftRow_degree_le {k m n d D : ℕ} (g : Fin m → MvPolynomial (Fin k) ℤ)
    (s : SamplingShape m n d) (hDegree : ∀ i, (g i).totalDegree ≤ D) (i : Fin (n + 1)) :
    (samplingLiftActivePolynomial g s i).totalDegree ≤ D + 1 := by
  classical
  unfold samplingLiftActivePolynomial
  split
  · cases s.rows i with
    | none => simp
    | some test => exact finiteLiftedSignTest_degree_le g hDegree test
  · simp

/-- Every deformed sampling row obeys the derivative stage's common degree bound. -/
theorem samplingDeformationPolynomial_degree_le {k m n d D : ℕ}
    (h : n ≤ k) (g : Fin m → MvPolynomial (Fin k) ℤ) (s : SamplingShape m n d)
    (hDegree : ∀ i, (g i).totalDegree ≤ D) (i : Fin (n + 1)) :
    (samplingDeformationPolynomial h g s i).totalDegree ≤ max (D + 1) d + 1 := by
  classical
  unfold samplingDeformationPolynomial
  split
  · apply (flatPolynomialLine_degree_le _ _).trans
    exact Nat.add_le_add_right
      (max_le_max (liftRow_degree_le g s hDegree i) (spatialMomentConstraint_degree_le h d _)) 1
  · simp

/-- The address decoder's value plus one stays in the same range as a named row. -/
theorem samplingProjectionMomentValue_le (m n d address i : ℕ) :
    readSamplingProjectionRow m n d address i + 1 ≤ 6 * m + 3 := by
  unfold readSamplingProjectionRow readSamplingRowCode
  have hSize : (samplingRowOrdinal m).size = (3 * m + 1) * 2 + 1 := rfl
  rw [hSize]
  dsimp only
  have h := Nat.mod_lt ((readSamplingProjectionShape m n d address).rowsCode /
    ((3 * m + 1) * 2 + 1) ^ (n - i)) (show 0 < (3 * m + 1) * 2 + 1 by omega)
  omega

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The named sampling address selects the lifted rows and their moment values. -/
noncomputable abbrev samplingDeformationBank (source : LayerSchedule)
    (q m n d radix address : ℕ) : LayerSchedule :=
  stationarityDeformationBank (samplingLiftBank source q m n d radix address) q (n + 1) radix
    (fun i => decide (samplingProjectionRowFresh m n d address i))
    (stationarityMomentRoute (n + 1) radix d (fun i => readSamplingProjectionRow m n d
      address i + 1))

/-- A packed deformation row stores the selected lifted feasibility line, or zero. -/
theorem samplingDeformationBank_rowPrefix {source : LayerSchedule} {q k m n d radix D : ℕ}
    (hb : 1 < radix) (hSpatial : n ≤ k) (input : Fin source.literalCount → Bool)
    (g : Fin m → MvPolynomial (Fin k) ℤ)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial radix (g i))) (hDegree : ∀ i, (g i).totalDegree ≤ D)
    (hRadix : max (D + 1) d + 1 < radix) (s : SamplingShape m n d)
    (t : SamplingProjectionAddress m n d) (row : Fin (n + 1)) (slot bit : Fin (2 ^ q)) :
    let address := ((samplingProjectionOrdinal m n d).index (s, t)).val
    let bank := samplingDeformationBank source q m n d radix address
    bank.contents input bank.depth ((row.val * 2 ^ q + slot.val) * 2 ^ q + bit.val) =
      polynomialPrefixBits (radixWordPolynomial (q := q) radix
        (samplingDeformationPolynomial hSpatial g s row)) (polynomialPrefixAddress slot bit) := by
  classical
  intro address bank
  let F := samplingLiftBank source q m n d radix address
  let active (i : ℕ) := decide (samplingProjectionRowFresh m n d address i)
  let p (i : ℕ) : MvPolynomial (Fin (k + 1)) ℤ :=
    if hi : i < n + 1 then samplingLiftActivePolynomial g s ⟨i, hi⟩ else 0
  let values (i : ℕ) := readSamplingProjectionRow m n d address i + 1
  let r (i : ℕ) : MvPolynomial (Fin (k + 1)) ℤ := spatialMomentConstraint hSpatial d (values i : ℤ)
  let moment := stationarityMomentRoute (n + 1) radix d values
  have hp (i : Fin (n + 1)) (j b : Fin (2 ^ q)) :
      F.contents input F.depth ((i.val * 2 ^ q + j.val) * 2 ^ q + b.val) =
        modularBit ((radixPolynomial radix (p i.val)).coeff j.val : Word q) b := by
    have h : F.contents input F.depth (i.val * (2 ^ q * 2 ^ q) + (polynomialPrefixAddress j
      b).val) =
        polynomialPrefixBits (radixWordPolynomial (q := q) radix (samplingLiftActivePolynomial
          g s i))
          (polynomialPrefixAddress j b) :=
      samplingLiftBank_rowPrefix hb input g hRead s t i (polynomialPrefixAddress j b)
    rw [polynomialPrefixBits_at, Polynomial.coeff_map, Int.coe_castRingHom] at h
    have hAddr : (i.val * 2 ^ q + j.val) * 2 ^ q + b.val =
        i.val * (2 ^ q * 2 ^ q) + (polynomialPrefixAddress j b).val := by
      change (i.val * 2 ^ q + j.val) * 2 ^ q + b.val = i.val * (2 ^ q * 2 ^ q) + (j.val * 2
        ^ q + b.val)
      ring
    rw [hAddr]
    simpa only [p, dite_eq_left i.isLt] using h
  have hr (i : Fin (n + 1)) (j b : Fin (2 ^ q)) :
      (moment i.val j.val b.val).eval (F.contents input F.depth) =
        modularBit ((radixPolynomial radix (r i.val)).coeff j.val : Word q) b := by
    dsimp only [r]
    rw [radixPolynomial_spatialMoment]
    exact stationarityMomentRoute_eval values i.val j.val b _
  have hDeg (i : Fin (n + 1)) : max (p i.val).totalDegree (r i.val).totalDegree + 1 < radix := by
    have hp' : (p i.val).totalDegree ≤ D + 1 := by
      simp only [p, dite_eq_left i.isLt]
      exact liftRow_degree_le g s hDegree i
    have hr' : (r i.val).totalDegree ≤ d := spatialMomentConstraint_degree_le hSpatial d _
    exact (Nat.add_le_add_right (max_le_max hp' hr') 1).trans_lt hRadix
  have h : bank.contents input bank.depth ((row.val * 2 ^ q + slot.val) * 2 ^ q + bit.val) =
      if active row.val then polynomialPrefixBits
        (radixWordPolynomial (q := q) radix (flatPolynomialLine (p row.val) (r row.val)))
        (polynomialPrefixAddress slot bit)
      else false :=
    stationarityDeformationBank_prefix (source := F) (active := active) (moment := moment)
      hb input p r hp hr hDeg row slot bit
  have hValue : values row.val = samplingRowValue (s.rows row) := readSamplingProjectionRow_value
    s t row
  have hFresh := samplingProjectionRowFresh_index s t row
  by_cases hf : firstActiveRow s.rows row
  · have ha : active row.val = true := decide_eq_true (hFresh.mpr hf)
    simp only [ite_eq_left ha, p, dite_eq_left row.isLt, r, hValue] at h
    rw [samplingDeformationPolynomial, ite_eq_left hf]
    exact h
  · have ha : active row.val = false := decide_eq_false (fun h => hf (hFresh.mp h))
    have hn : ¬ active row.val = true := by rw [ha]; decide
    rw [ite_eq_right hn] at h
    simpa [hf, samplingDeformationPolynomial, polynomialPrefixBits_at, radixWordPolynomial,
      modularBit] using h

/-- This address rule presents the whole row in the derivative bank's frame. -/
theorem samplingDeformationBank_fullPrefix {source : LayerSchedule} {q k m n d radix D : ℕ}
    (hb : 1 < radix) (hSpatial : n ≤ k) (input : Fin source.literalCount → Bool)
    (g : Fin m → MvPolynomial (Fin k) ℤ)
    (hRead : SamplingLiftCoefficientReader q (source.contents input source.depth)
      (fun i => radixPolynomial radix (g i))) (hDegree : ∀ i, (g i).totalDegree ≤ D)
    (hRadix : max (D + 1) d + 1 < radix) (s : SamplingShape m n d)
    (t : SamplingProjectionAddress m n d) (row : Fin (n + 1))
    (position : Fin (2 ^ q * 2 ^ q)) :
    let address := ((samplingProjectionOrdinal m n d).index (s, t)).val
    let bank := samplingDeformationBank source q m n d radix address
    bank.contents input bank.depth (row.val * (2 ^ q * 2 ^ q) + position.val) =
      polynomialPrefixBits (radixWordPolynomial (q := q) radix
        (samplingDeformationPolynomial hSpatial g s row)) position := by
  obtain ⟨slot, bit, h⟩ := exists_block_address position
  have he : position = polynomialPrefixAddress slot bit := Fin.ext h
  subst position
  have hAddr : row.val * (2 ^ q * 2 ^ q) + (polynomialPrefixAddress slot bit).val =
      (row.val * 2 ^ q + slot.val) * 2 ^ q + bit.val := by
    change row.val * (2 ^ q * 2 ^ q) + (slot.val * 2 ^ q + bit.val) = _
    ring
  rw [hAddr]
  exact samplingDeformationBank_rowPrefix hb hSpatial input g hRead hDegree hRadix s t row slot bit

/-- The packed lift, first-occurrence test and moment literals have a common compact directory. -/
theorem samplingDeformationBank_directory {source : List Bool → LayerSchedule}
    {q m n d radix address A : List Bool → ℕ} (hs : LayerDirectory source)
    (hq : UnaryFn q) (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) (hb : DirectoryNat radix) (ha : DirectoryNat address) (hA : UnaryFn A)
    (hBound : ∀ x, 6 * m x + 3 ≤ 2 ^ A x) :
    LayerDirectory (fun x => samplingDeformationBank (source x) (q x) (m x) (n x)
      (d x) (radix x) (address x)) := by
  let lifted (x : List Bool) := samplingLiftBank (source x) (q x) (m x) (n x) (d x) (radix x)
    (address x)
  let active (x : List Bool) (i : ℕ) := decide (samplingProjectionRowFresh (m x) (n x) (d x)
    (address x) i)
  let values (x : List Bool) (i : ℕ) := readSamplingProjectionRow (m x) (n x) (d x)
    (address x) i + 1
  let moment (x : List Bool) := stationarityMomentRoute (n x + 1) (radix x) (d x) (values x)
  have hLifted : LayerDirectory lifted := samplingLiftBank_directory hs hq hm hn hd hb ha
  have hActive : ∀ {shape : List Bool → List Bool} {row : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat row → FPPred (fun x => active (shape x) (row x) = true) := by
    intro shape row hp hr
    exact (DirectoryNat.samplingProjectionRowFresh_fpPred (hm.comp hp) (hn.comp hp)
      (hd.comp hp) (ha.comp hp) hr).of_iff fun _ => by simp [active]
  have hValues : ∀ {shape : List Bool → List Bool} {row : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat row → DirectoryNat (fun x => values (shape x) (row x)) := by
    intro shape row hp hr
    exact (DirectoryNat.readSamplingProjectionRow_directory (hm.comp hp) (hn.comp hp)
      (hd.comp hp) (ha.comp hp) hr).add (.constant 1)
  have hValueBound (x : List Bool) (row : ℕ) : values x row ≤ 2 ^ A x :=
    (samplingProjectionMomentValue_le (m x) (n x) (d x) (address x) row).trans (hBound x)
  have hMoment : ∀ {shape : List Bool → List Bool} {row slot bit : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat row → DirectoryNat slot → DirectoryNat bit →
      DirectoryGate (fun x => moment (shape x) (row x) (slot x) (bit x)) := by
    intro shape row slot bit hp hr hj hi
    exact stationarityMomentRoute_directory (values := values) (hn.add (.const 1)) hb hd hA
      hValues hValueBound hp hr hj hi
  exact stationarityDeformationBank_directory (source := lifted) (active := active) (moment
    := moment)
    hLifted hq (.ofUnary (hn.add (.const 1))) hb hActive hMoment

end RelativizedClasses
