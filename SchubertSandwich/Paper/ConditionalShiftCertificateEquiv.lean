import SchubertSandwich.Paper.ConditionalShiftCertificates
import SchubertSandwich.Paper.ConditionalShiftDedup
import SchubertSandwich.Paper.ConditionalShiftMatch
import SchubertSandwich.CompactIncidence.RealEvaluationFibers

/-! # The first shifted certificate gives exactly one witness per positive preimage -/

noncomputable section

namespace Sandwich

open CompactIncidence CubeCovers Set Metric Schubert.FinPermutation

variable {n p : ℕ}

local notation "d" => coordinateDimension n
local notation "m" => shiftedGridCount d
local notation "r" => n * (n - 1)
local notation "X" => (Fin d → ℝ)
local notation "QIndex" => ShiftedCubeIndex d p m
local notation "h" => targetRadix p
local notation "ρ" => shiftedGridMargin h m

/-- A candidate has valid radial intervals and passes the strict shifted lower test. -/
def ShiftedCubeCertified (data : QIndex → RationalAffineData d) (t : X) (Q : QIndex) : Prop :=
  Q.RadialsFit r ∧ ShiftCertifyingCube p Q.center (data Q) t

/-- Testing each earlier shift locates one cube at the current affine solution. -/
def ShiftedEarlierCertificate (data : QIndex → RationalAffineData d) (t : X) (Q : QIndex) : Prop :=
  let a := shiftedAffineSolution Q.center (data Q) t
  ∃ k : Fin m, k.val < Q.shift.val ∧ ShiftedEarlierLocation (p := p) k r ρ a ∧
    ShiftedCubeCertified data t (shiftedCubeAt p k a)

/-- Four margins fit strictly within the half-side of each translated cube. -/
theorem shiftedGridMargin_four_lt_half : 4 * ρ < h / 2 := by
  have hm : 0 < m := by unfold shiftedGridCount; positivity
  have h₁ : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  have hh := targetRadix_pos p
  unfold shiftedGridMargin
  have hs : h / (16 * m) ≤ h / 16 :=
    div_le_div_of_nonneg_left hh.le (by norm_num) (by linarith only [h₁])
  linarith only [hs, hh]

/-- The accepted cube labels of the shifted verifier are in bijection with the positive fiber. -/
def shiftedCertificatesEquiv (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (hn : 2 ≤ n) {τ : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hsmall : h ≤ τ / (shiftedMeshScale d : ℝ))
    {t : X} (ht : t ∈ targetBox n) (havoid : ¬ NearPolarExceptional u v w bal τ t)
    (data : QIndex → RationalAffineData d)
    (accuracy : ∀ Q, (data Q).Approximates (schubertCoords u v w bal)
      (schubertBranchMarker u v w bal) Q.center (dyadicCubeEvalError p)) :
    {Q // ShiftedCubeCertified data t Q ∧ ¬ ShiftedEarlierCertificate data t Q} ≃
      evImDistanceFiber u v w t := by
  let Cert := {Q // ShiftedCubeCertified data t Q}
  let F := schubertCoords u v w bal
  let D := schubertBranchMarker u v w bal
  let aff (Q : QIndex) := shiftedAffineSolution Q.center (data Q) t
  have hh := targetRadix_pos p
  have hρ : 0 ≤ ρ := div_nonneg hh.le (by positivity)
  have h4 : 4 * ρ < h / 2 := shiftedGridMargin_four_lt_half
  have h3 : 3 * ρ < h / 2 := by linarith only [h4, hρ]
  have centerRadials (Q : QIndex) (hQ : Q.RadialsFit r) (i : Fin d) (hi : i.val < r) :
      Q.center i ∈ Icc (0 : ℝ) 1 :=
    Q.radial_mem hQ (by rw [sub_self, norm_zero]; positivity) i hi
  have existsLift (q : Cert) :
      ∃ x ∈ ball q.val.center (h / 2), F x = t ∧ D x < 1 / 2 ∧
        ‖x - aff q.val‖ ≤ ρ ∧ ∀ y ∈ closedBall q.val.center (h / 2), F y = t → y = x :=
    shiftedCube_certifies_root u v w bal hn hτ hτ₁ hsmall ht havoid q.val.center (data q.val)
      (accuracy q.val) (centerRadials q.val q.property.1) q.property.2
  choose x hx hF hD hdist huniq using existsLift
  have hrad (q : Cert) (i : Fin d) (hi : i.val < r) : x q i ∈ Icc (0 : ℝ) 1 :=
    q.val.radial_mem q.property.1 (mem_ball_iff_norm.mp (hx q)).le i hi
  let wrap (y : X) (hy : ∀ i, i.val < r → y i ∈ Icc (0 : ℝ) 1) :=
    wrapLiftedSchubertSource u v w bal y hy
  have wrap_eq {a b : X} {ha : ∀ i, i.val < r → a i ∈ Icc (0 : ℝ) 1}
      {hb : ∀ i, i.val < r → b i ∈ Icc (0 : ℝ) 1} (hab : a = b) : wrap a ha = wrap b hb :=
    (wrapLiftedSchubertSource_eq_iff u v w bal a b ha hb).mpr
      ⟨fun _ => 0, fun _ _ => rfl, funext fun i => by
        simpa only [Pi.add_apply, Int.cast_zero, add_zero] using congrFun hab i⟩
  let root (q : Cert) : evImDistanceFiber u v w t :=
    ⟨wrap (x q) (hrad q), by
      have hmap := (evIm_wrapLifted u v w bal (x q) (hrad q)).trans (hF q)
      exact ⟨hmap, (distISq_wrapLifted u v w bal (x q) (hrad q)).trans_lt (hD q)⟩⟩
  have equallift (q q' : Cert) (he : root q = root q') :
      ∃ s : Fin d → ℤ, (∀ i, i.val < r → s i = 0) ∧ x q = x q' + fun i => (s i : ℝ) :=
    (wrapLiftedSchubertSource_eq_iff u v w bal _ _ (hrad q) (hrad q')).mp
      (congrArg Subtype.val he)
  have hCover : Function.Surjective root := by
    intro ω
    let y := schubertPolarLift u v w bal ω.val
    have hy := schubertPolarLift_mem_Icc u v w bal ω.val
    have hyRad (i : Fin d) (_hi : i.val < r) : y i ∈ Icc (0 : ℝ) 1 := ⟨hy.1 i, hy.2 i⟩
    have hyWrap : wrap y hyRad = ω.val :=
      (wrapLiftedSchubertSource_closed u v w bal y hy).trans
        (wrapSchubertSource_schubertPolarLift u v w bal ω.val)
    have hyF : F y = t :=
      (evIm_wrapLifted u v w bal y hyRad).symm.trans
        ((congrArg (evIm u v w) hyWrap).trans ω.property.1)
    have hyMargin := shiftedRoot_radial_margin u v w bal (by omega : 0 < n)
      hτ hsmall havoid hyF hyRad
    have hd : 0 < d := by unfold coordinateDimension; positivity
    obtain ⟨k, hk⟩ := exists_shiftedIntervalInterior (shiftedGridCount_spec hd).1 hh y
    let Q := shiftedCubeAt p k y
    let y' := shiftedCubeAtLift p k y
    have hRaw := shiftedRawRadialsFit_of_margin k y hyMargin
    have ⟨hQ, heqRad⟩ := shiftedCubeAt_radial_of_fit k y hRaw
    have hDeep := (shiftedCubeAt_inside_iff k y _).mpr hk
    have hy' := (Q.inside_iff_norm h4 y').mp hDeep
    have hball : y' ∈ closedBall Q.center (h / 2) :=
      mem_closedBall_iff_norm.mpr (by linarith only [hy', hρ])
    have hyRad' := fun i hi => Q.radial_mem hQ (mem_closedBall_iff_norm.mp hball) i hi
    let s (i : Fin d) := shiftedIntervalIndex h m k.val (y i) / (2 : ℤ) ^ p
    have hwrap' : wrap y' hyRad' = ω.val := by
      rw [← hyWrap]
      symm
      apply (wrapLiftedSchubertSource_eq_iff u v w bal y y' hyRad hyRad').mpr
      refine ⟨s, ?_, ?_⟩
      · intro i hi
        have hs := heqRad i hi
        change y i - (s i : ℝ) = y i at hs
        exact_mod_cast sub_eq_self.mp hs
      · funext i
        change y i = y i - (s i : ℝ) + (s i : ℝ)
        rw [sub_add_cancel]
    have hyF' : F y' = t :=
      (evIm_wrapLifted u v w bal y' hyRad').symm.trans
        (congrArg (evIm u v w) hwrap' |>.trans ω.property.1)
    have hyD' : D y' < 1 / 2 :=
      (distISq_wrapLifted u v w bal y' hyRad').symm.trans_lt
        (congrArg (distISq u v w) hwrap' |>.trans_lt ω.property.2)
    have hc := shiftedCube_certifies_of_root u v w bal hn hτ hτ₁ hsmall havoid
      Q.center (data Q) (accuracy Q) (centerRadials Q hQ) hy' hyF' hyD'
    let q : Cert := ⟨Q, hQ, hc⟩
    have heq := huniq q y' hball hyF'
    refine ⟨q, Subtype.ext ?_⟩
    change wrap (x q) (hrad q) = ω.val
    exact (wrap_eq heq.symm).trans hwrap'
  have hUnique (q q' : Cert) (he : root q = root q') (hs : q.val.shift.val = q'.val.shift.val) :
      q = q' := by
    obtain ⟨s, _, hxx⟩ := equallift q q' he
    have hInside (a : Cert) : a.val.Inside 0 (x a) :=
      (a.val.inside_iff_norm (half_pos hh) _).mpr
        (by simpa only [sub_zero] using mem_ball_iff_norm.mp (hx a))
    have hq := (shiftedCubeAt_of_inside q.val (x q) le_rfl (hInside q) (fun _ => 0)).1
    have hq' := (shiftedCubeAt_of_inside q'.val (x q') le_rfl (hInside q') s).1
    have hshift : q.val.shift = q'.val.shift := Fin.ext hs
    have hzero : (fun _ : Fin d => ((0 : ℤ) : ℝ)) = 0 :=
      funext fun _ => Int.cast_zero
    rw [hzero, add_zero, hshift] at hq
    apply Subtype.ext
    exact hq.symm.trans (hxx.symm ▸ hq')
  have first (q : Cert) :
      ¬ ShiftedEarlierCertificate data t q.val ↔
        FirstCertifyingShift root (fun a => a.val.shift.val) q := by
    constructor
    · intro hNo q' he
      by_contra! earlier
      obtain ⟨s, hs, hxx⟩ := equallift q q' he.symm
      have hMargin : q'.val.Inside (3 * ρ) (aff q'.val) :=
        (q'.val.inside_iff_norm h3 _).mpr q'.property.2.2.2.2
      obtain ⟨hloc, hidx⟩ := shiftedEarlierLocation_of_certificates q'.val q'.property.1
        hρ (hdist q) (hdist q') hMargin s hs hxx
      exact hNo ⟨q'.val.shift, earlier, hloc, hidx.symm ▸ q'.property⟩
    · rintro hFirst ⟨k, hk, hloc, hcert⟩
      let q' : Cert := ⟨shiftedCubeAt p k (aff q.val), hcert⟩
      obtain ⟨hQ', y, s, hy, hs, hxx⟩ := shiftedEarlierLocation_contains k hloc (hdist q)
      have hball : y ∈ closedBall q'.val.center (h / 2) := by
        apply mem_closedBall_iff_norm.mpr
        have hb := (q'.val.inside_iff_norm (half_pos hh) y).mp hy
        simpa only [sub_zero] using hb.le
      have hyrad := fun i hi => q'.val.radial_mem hQ' (mem_closedBall_iff_norm.mp hball) i hi
      have he : wrap (x q) (hrad q) = wrap y hyrad :=
        (wrapLiftedSchubertSource_eq_iff u v w bal _ _ (hrad q) hyrad).mpr ⟨s, hs, hxx⟩
      have hyF : F y = t :=
        (evIm_wrapLifted u v w bal y hyrad).symm.trans
          ((congrArg (evIm u v w) he).symm.trans (root q).property.1)
      have heq := huniq q' y hball hyF
      have hSame : root q = root q' := Subtype.ext (he.trans (wrap_eq (hb := hrad q') heq))
      exact (not_le_of_gt hk) (hFirst q' hSame.symm)
  let firstEquiv : {Q // ShiftedCubeCertified data t Q ∧ ¬ ShiftedEarlierCertificate data t Q} ≃
      {q : Cert // FirstCertifyingShift root (fun a => a.val.shift.val) q} :=
    { toFun := fun Q => ⟨⟨Q.val, Q.property.1⟩, (first _).mp Q.property.2⟩
      invFun := fun q => ⟨q.val.val, q.val.property, (first q.val).mpr q.property⟩
      left_inv := fun Q => Subtype.ext rfl
      right_inv := fun q => Subtype.ext (Subtype.ext rfl) }
  exact firstEquiv.trans (firstCertifyingShiftEquiv root _ hCover hUnique)

end Sandwich
