import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Head
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.LogicRun2
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.ArmMath
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction2.TestShapeKit

/-! # Tests layer: one Sturm arm at fixed degrees

`sturmArm q S a b` runs every row arm (degrees `j < 2 ^ q`) and the head arm in parallel on a loaded
pair `remainderPairBits p r` with `deg p = a`, `deg r = b`, compacts their sign bits into the
record of `SturmArmData`, and runs the Boolean part `sturmLogic q a b`. Its two output words are the
variations at `t = 0, 1` of the Sturm sign list of `(p, r)` with the head replaced by the sign of
`p.coeff 0` (`t = 0`) or of `∑_{k < a - b} p.coeff k` (`t = 1`).
-/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- All row arms on the common input. -/
abbrev sturmRowBank (q S a b : ℕ) : LayerSchedule := broadcastFamily (sturmRowArm q S a b) (2 ^ q)

/-- Register width of one row arm. -/
abbrev sturmRowWidth (q S a b : ℕ) : ℕ := (sturmRowArm q S a b 0).width

/-- The rows beside the head. -/
abbrev sturmStage1 (q S a b : ℕ) : LayerSchedule :=
  (sturmRowBank q S a b).parallelPair (sturmHeadArm q (a - b))

/-- Position of record entry `c` inside row arm `j`. -/
def sturmRowPos (q S a b j c : ℕ) : ℕ :=
  if c = 0 then 0
  else if c = 1 then 3 * 2 ^ q + sturmRowCramerAddr q S a b j (2 ^ q) (2 ^ q - 1)
  else if c = 2 then 2 ^ q
  else if c = 3 then 2 * 2 ^ q
  else if c = 4 then 3 * 2 ^ q + ((wordSumSchedule q).width + (2 ^ q - 1))
  else if c = 5 then 3 * 2 ^ q + (2 ^ q - 1)
  else 3 * 2 ^ q + sturmRowCramerAddr q S a b j (c - 6) (2 ^ q - 1)

/-- Position of head entry `c` inside the head arm. -/
def sturmHeadPos (q a c : ℕ) : ℕ :=
  if c = 0 then 0
  else if c = 1 then 2 ^ q
  else if c = 2 then 2 * 2 ^ q + ((wordSumSchedule q).width + (0 * 2 ^ q + (2 ^ q - 1)))
  else if c = 3 then 2 * 2 ^ q + (2 ^ q - 1)
  else 2 * 2 ^ q + ((wordSumSchedule q).width + (a * 2 ^ q + (2 ^ q - 1)))

/-- Address in stage 1 of compact record position `w`. -/
def sturmCompactAddr (q S a b w : ℕ) : ℕ :=
  if w < 2 ^ q * sturmRowLen q then
    w / sturmRowLen q * sturmRowWidth q S a b + sturmRowPos q S a b (w / sturmRowLen q)
      (w % sturmRowLen q)
  else (sturmRowBank q S a b).resultCount + sturmHeadPos q a (w - 2 ^ q * sturmRowLen q)

/-- One Sturm arm at fixed degrees. -/
abbrev sturmArm (q S a b : ℕ) : LayerSchedule :=
  (sturmStage1 q S a b).routeInto (sturmLogic q a b) (fun w => .copy (sturmCompactAddr q S a b w))

/-- A compact row address translates to the same slot in the padded Sturm bank. -/
theorem sturmCompactAddr_row {q S a b j c : ℕ} (hj : j < 2 ^ q) (hc : c < sturmRowLen q) :
    sturmCompactAddr q S a b (j * sturmRowLen q + c) = j * sturmRowWidth q S a b + sturmRowPos
      q S a b j c := by
  have hR : 0 < sturmRowLen q := by positivity
  have hlt : j * sturmRowLen q + c < 2 ^ q * sturmRowLen q := by
    calc j * sturmRowLen q + c < j * sturmRowLen q + sturmRowLen q := by omega
      _ = (j + 1) * sturmRowLen q := by ring
      _ ≤ 2 ^ q * sturmRowLen q := Nat.mul_le_mul_right _ hj
  have hdiv : (j * sturmRowLen q + c) / sturmRowLen q = j := by
    rw [Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt hc, add_zero]
  have hmod : (j * sturmRowLen q + c) % sturmRowLen q = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  unfold sturmCompactAddr
  rw [ite_eq_left hlt, hdiv, hmod]

/-- The head word follows the complete remainder-row bank in the compact layout. -/
theorem sturmCompactAddr_head {q S a b c : ℕ} :
    sturmCompactAddr q S a b (2 ^ q * sturmRowLen q + c) =
      (sturmRowBank q S a b).resultCount + sturmHeadPos q a c := by
  have h1 : ¬ 2 ^ q * sturmRowLen q + c < 2 ^ q * sturmRowLen q := by omega
  unfold sturmCompactAddr
  rw [ite_eq_right h1, Nat.add_sub_cancel_left]

/-! ## Shapes do not depend on the row degree -/

/-- The determinant bank shape does not depend on the specified row. -/
theorem remainderDeterminantBank_shape (q S A B j : ℕ) :
    (remainderDeterminantBank q S A B j).shape = (remainderDeterminantBank q S A B 0).shape :=
  LayerSchedule.routeInto_shape rfl (LayerSchedule.carryAlong_shape
    (broadcastFamily_shape (LayerSchedule.routeInto_shape rfl rfl _ _) _) _) _ _

/-- The remainder numerator schedule shape does not depend on the requested row. -/
theorem remainderNumeratorSchedule_shape (q S A B j : ℕ) :
    (remainderNumeratorSchedule q S A B j).shape = (remainderNumeratorSchedule q S A B 0).shape :=
  LayerSchedule.routeInto_shape
    (LayerSchedule.routeInto_shape (remainderDeterminantBank_shape q S A B j) rfl _ _) rfl _ _

/-- The integer numerator calculation uses the same dimensions for every row index. -/
theorem sturmNumeratorStage_shape (q S A B j : ℕ) :
    (sturmNumeratorStage q S A B j).shape = (sturmNumeratorStage q S A B 0).shape :=
  LayerSchedule.extendWith_shape (remainderNumeratorSchedule_shape q S A B j) rfl _ _

/-- The row evaluation words use the same shape for every remainder degree slot. -/
theorem sturmRowWords_shape (q S A B j : ℕ) :
    (sturmRowWords q S A B j).shape = (sturmRowWords q S A B 0).shape :=
  LayerSchedule.parallelPair_shape (sturmNumeratorStage_shape q S A B j)
    (remainderDeterminantBank_shape q S A B j)

/-- Every Sturm row arm has the same shape as the index-zero arm. -/
theorem sturmRowArm_shape (q S A B j : ℕ) :
    (sturmRowArm q S A B j).shape = (sturmRowArm q S A B 0).shape :=
  LayerSchedule.extendWith_shape (sturmRowWords_shape q S A B j) rfl _ _

/-! ## Register bounds -/

/-- The row arm has room for three flag words followed by the row-word registers. -/
theorem sturmRowArm_width_ge (q S A B j : ℕ) :
    3 * 2 ^ q + (sturmRowWords q S A B j).width ≤ (sturmRowArm q S A B j).width := by
  have h := LayerSchedule.extendWith_width_ge (sturmRowWords q S A B j) ((balancedDisjunction
    q).replicate 3)
    (blockRoute (balancedDisjunction q).width (balancedDisjunction q).literalCount
      (sturmRowZeroGate q S A B j))
  have hr : ((balancedDisjunction q).replicate 3).width = 3 * 2 ^ q := rfl
  rw [hr] at h
  exact h

/-- The head arm outputs two flag words and the padded head-stage contents. -/
theorem sturmHeadArm_result (q m : ℕ) :
    (sturmHeadArm q m).resultCount = 2 * 2 ^ q + (sturmHeadStage q m).width := rfl

/-- The head stage has room for a coefficient sum and the retained input pair. -/
theorem sturmHeadStage_width_ge (q m : ℕ) :
    (wordSumSchedule q).width + sturmPairLiterals q ≤ (sturmHeadStage q m).width := le_max_right _ _

/-- Every compact row bit maps to an index within its padded row arm. -/
theorem sturmRowPos_lt {q S : ℕ} (p r : ℤ[X]) (j : ℕ) {c : ℕ} (hc : c < sturmRowLen q) :
    sturmRowPos q S p.natDegree r.natDegree j c < sturmRowWidth q S p.natDegree r.natDegree := by
  obtain ⟨hb1, hb2⟩ := sturmRowWords_bounds (q := q) (size := S) p r j
  have hw := sturmRowArm_width_ge q S p.natDegree r.natDegree j
  rw [LayerSchedule.shape_width (sturmRowArm_shape q S _ _ j)] at hw
  change _ < (sturmRowArm q S p.natDegree r.natDegree 0).width
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  have hc' : c < 2 ^ q + 6 := hc
  unfold sturmRowPos
  split_ifs with h0 h1 h2 h3 h4 h5
  · omega
  · have := hb2 (2 ^ q) le_rfl (2 ^ q - 1) (by omega); omega
  · omega
  · omega
  · have := (hb1 (2 ^ q - 1) (by omega)).2; omega
  · have := (hb1 (2 ^ q - 1) (by omega)).1; omega
  · have := hb2 (c - 6) (by omega) (2 ^ q - 1) (by omega); omega

/-- A head address in the bounded range fits within the head arm's output. -/
theorem sturmHeadPos_lt {q m a c : ℕ} (ha : a < 2 ^ q) :
    sturmHeadPos q a c < (sturmHeadArm q m).resultCount := by
  rw [sturmHeadArm_result]
  have hw := sturmHeadStage_width_ge q m
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  have hblk : a * 2 ^ q + (2 ^ q - 1) < 2 ^ q * 2 ^ q :=
    block_address_lt (⟨a, ha⟩ : Fin (2 ^ q)) (⟨2 ^ q - 1, by omega⟩ : Fin (2 ^ q))
  have hws : 2 ^ q ≤ (wordSumSchedule q).width := by
    have : (wordSumSchedule q).resultCount = 2 ^ q := rfl
    exact this ▸ (wordSumSchedule q).resultCount_le
  have hL : sturmPairLiterals q = 2 * (2 ^ q * 2 ^ q) := rfl
  unfold sturmHeadPos
  split_ifs <;> omega

/-! ## Stage 1 reads -/

section Read

variable {q S : ℕ} (p r : ℤ[X])

/-- One arm of a broadcast family, read at an arbitrary index; the input is given on a common
literal type, so no two members of the family are compared by unfolding. -/
theorem broadcastFamily_read {family : ℕ → LayerSchedule} {blocks : ℕ}
    (hL : ∀ j : Fin blocks, (family j.val).literalCount = (family 0).literalCount)
    (hW : ∀ j : Fin blocks, (family j.val).width = (family 0).width)
    (hD : ∀ j : Fin blocks, (family j.val).depth = (family 0).depth)
    {N : ℕ} (input : Fin N → Bool) (h0 : (family 0).literalCount = N) {j k : ℕ} (hj : j < blocks)
    (hk : k < (family 0).width) (hj' : (family j).literalCount = N) :
    (broadcastFamily family blocks).contents (input ∘ Fin.cast h0) (broadcastFamily family
      blocks).depth
      (j * (family 0).width + k) = (family j).contents (input ∘ Fin.cast hj') (family
        j).depth k := by
  have run := broadcastFamily_contents hL hW hD (input ∘ Fin.cast h0) ⟨j, hj⟩ ⟨k, hk⟩
  have hi : (input ∘ Fin.cast h0) ∘ Fin.cast (hL ⟨j, hj⟩) = input ∘ Fin.cast hj' := by
    funext x; rfl
  rw [hi] at run
  exact run.trans (congrArg (fun d => (family j).contents (input ∘ Fin.cast hj') d k) (hD ⟨j,
    hj⟩).symm)

/-- A row word of stage 1. -/
theorem sturmStage1_row {j k : ℕ} (hj : j < 2 ^ q) (hk : k < sturmRowWidth q S p.natDegree
    r.natDegree) :
    let st := sturmStage1 q S p.natDegree r.natDegree
    let R := sturmRowArm q S p.natDegree r.natDegree j
    st.contents (remainderPairBits p r) st.depth (j * sturmRowWidth q S p.natDegree
      r.natDegree + k) =
      R.contents (remainderPairBits p r) R.depth k := by
  intro st R
  have hlit : (sturmHeadArm q (p.natDegree - r.natDegree)).literalCount =
      (sturmRowBank q S p.natDegree r.natDegree).literalCount := rfl
  have hres : (sturmRowBank q S p.natDegree r.natDegree).resultCount =
      2 ^ q * sturmRowWidth q S p.natDegree r.natDegree := rfl
  have hlt : j * sturmRowWidth q S p.natDegree r.natDegree + k <
      (sturmRowBank q S p.natDegree r.natDegree).resultCount := by
    rw [hres]
    exact block_address_lt (⟨j, hj⟩ : Fin (2 ^ q)) (⟨k, hk⟩ : Fin (sturmRowWidth q S p.natDegree
      r.natDegree))
  have h := LayerSchedule.parallelPair_left hlit (remainderPairBits p r) ⟨_, hlt⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at h
  have hsh (i : ℕ) := sturmRowArm_shape q S p.natDegree r.natDegree i
  have e := broadcastFamily_read (family := sturmRowArm q S p.natDegree r.natDegree) (blocks
    := 2 ^ q)
    (fun i => LayerSchedule.shape_literalCount (hsh i.val))
    (fun i => LayerSchedule.shape_width (hsh i.val))
    (fun i => LayerSchedule.shape_depth (hsh i.val))
    (remainderPairBits (q := q) p r) rfl hj hk rfl
  exact h.trans e

/-- A head word of stage 1. -/
theorem sturmStage1_head {k : ℕ} (hk : k < (sturmHeadArm q (p.natDegree -
    r.natDegree)).resultCount) :
    let st := sturmStage1 q S p.natDegree r.natDegree
    let H := sturmHeadArm q (p.natDegree - r.natDegree)
    st.contents (remainderPairBits p r) st.depth ((sturmRowBank q S p.natDegree
      r.natDegree).resultCount + k) =
      H.contents (remainderPairBits p r) H.depth k := by
  intro st H
  let L := sturmRowBank q S p.natDegree r.natDegree
  have hlit : H.literalCount = L.literalCount := rfl
  have h := LayerSchedule.parallelPair_right hlit (remainderPairBits p r) ⟨k, hk⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at h
  exact h

end Read

/-! ## The arm -/

/-- The head values: `p.coeff 0` at `t = 0`, the sum of the first `m` coefficients at `t = 1`. -/
def sturmHeadValue (p : ℤ[X]) (m t : ℕ) : ℤ :=
  if t = 0 then p.coeff 0 else ∑ k ∈ Finset.range m, p.coeff k

/-- Word-fit hypotheses of one arm. -/
structure SturmArmFits (q S : ℕ) (p r : ℤ[X]) : Prop where
  det : ∀ j ≤ r.natDegree, signedWordFits (2 ^ q) (integerRemainderFrame p r j S).det
  num0 : ∀ j ≤ r.natDegree, signedWordFits (2 ^ q) ((integerRemainderNumerator p r j S).eval 0)
  num1 : ∀ j ≤ r.natDegree, signedWordFits (2 ^ q) ((integerRemainderNumerator p r j S).eval 1)
  cramer : ∀ j ≤ r.natDegree, ∀ k < 2 ^ q, signedWordFits (2 ^ q)
    (remainderCramerWordMatrix p r j ((r.natDegree - j) + (p.natDegree - j)) k S).det
  head0 : signedWordFits (2 ^ q) (p.coeff 0)
  head1 : signedWordFits (2 ^ q) (∑ k ∈ Finset.range (p.natDegree - r.natDegree), p.coeff k)
  lead : signedWordFits (2 ^ q) p.leadingCoeff

/-- The arm is its Boolean part on the routed stage-1 record. -/
theorem sturmArm_route {q S a b : ℕ} (input : Fin (2 * (2 ^ q * 2 ^ q)) → Bool) (w : ℕ) :
    (sturmArm q S a b).contents input (sturmArm q S a b).depth w =
      (sturmLogic q a b).contents (fun i => (AddressedGate.copy (sturmCompactAddr q S a b
        i.val)).eval
        ((sturmStage1 q S a b).contents input (sturmStage1 q S a b).depth)) (sturmLogic q a
          b).depth w :=
  congrFun (LayerSchedule.routeInto_contents (sturmStage1 q S a b) (sturmLogic q a b)
    (fun w => AddressedGate.copy (sturmCompactAddr q S a b w)) input) w

/-- The routed record is the compact arm data read from stage 1. -/
theorem sturmArm_input {q S a b : ℕ} (input : Fin (2 * (2 ^ q * 2 ^ q)) → Bool) :
    (fun i : Fin (sturmLogic q a b).literalCount =>
      (AddressedGate.copy (sturmCompactAddr q S a b i.val)).eval
        ((sturmStage1 q S a b).contents input (sturmStage1 q S a b).depth)) =
      sturmArmRecordBits (SturmArmData.ofOut q (sturmCompactAddr q S a b)
        ((sturmStage1 q S a b).contents input (sturmStage1 q S a b).depth)) q := by
  funext w
  exact (SturmArmData.read_ofOut q (sturmCompactAddr q S a b)
    ((sturmStage1 q S a b).contents input (sturmStage1 q S a b).depth) w.isLt).symm

/-- The compact record of an arm is valid arm data. -/
theorem sturmArm_valid {q S : ℕ} (p r : ℤ[X]) (hS : S + 1 ≤ 2 ^ q) (hq : 0 < q)
    (hs : r.natDegree + p.natDegree ≤ S) (hlt : r.natDegree < p.natDegree) (hfit : SturmArmFits
      q S p r) :
    (SturmArmData.ofOut q (sturmCompactAddr q S p.natDegree r.natDegree)
      ((sturmStage1 q S p.natDegree r.natDegree).contents (remainderPairBits p r)
        (sturmStage1 q S p.natDegree r.natDegree).depth)).Valid p r S (2 ^ q)
      (sturmHeadValue p (p.natDegree - r.natDegree)) := by
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  have ha : p.natDegree < 2 ^ q := by omega
  have hrow (j : ℕ) (hj : j ≤ r.natDegree) {c : ℕ} (hc : c < sturmRowLen q) :
      (sturmStage1 q S p.natDegree r.natDegree).contents (remainderPairBits p r)
          (sturmStage1 q S p.natDegree r.natDegree).depth
          (sturmCompactAddr q S p.natDegree r.natDegree (j * sturmRowLen q + c)) =
        (sturmRowArm q S p.natDegree r.natDegree j).contents (remainderPairBits p r)
          (sturmRowArm q S p.natDegree r.natDegree j).depth (sturmRowPos q S p.natDegree
            r.natDegree j c) := by
    rw [sturmCompactAddr_row (by omega) hc]
    exact sturmStage1_row p r (by omega) (sturmRowPos_lt p r j hc)
  have hhead {c : ℕ} :
      (sturmStage1 q S p.natDegree r.natDegree).contents (remainderPairBits p r)
          (sturmStage1 q S p.natDegree r.natDegree).depth
          (sturmCompactAddr q S p.natDegree r.natDegree (2 ^ q * sturmRowLen q + c)) =
        (sturmHeadArm q (p.natDegree - r.natDegree)).contents (remainderPairBits p r)
          (sturmHeadArm q (p.natDegree - r.natDegree)).depth (sturmHeadPos q p.natDegree c) := by
    rw [sturmCompactAddr_head]
    exact sturmStage1_head p r (sturmHeadPos_lt ha)
  have hRun (j : ℕ) (hj : j ≤ r.natDegree) := sturmRowArm_run hS hq p r j (by omega) (by omega) hj
    (hfit.det j hj) (hfit.num0 j hj) (hfit.num1 j hj) (hfit.cramer j hj)
  obtain ⟨hz0, hz1, hs1, hsw⟩ :=
    sturmHeadArm_run (q := q) (m := p.natDegree - r.natDegree) (by omega) p r hfit.head0 hfit.head1
  have hR6 : sturmRowLen q = 2 ^ q + 6 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact (hrow j hj (by omega)).trans (hRun j hj).1
  · intro j hj
    exact (hrow j hj (by omega)).trans (hRun j hj).2.2.2.1
  · intro t ht j hj
    refine (hrow j hj (by omega)).trans ?_
    interval_cases t
    · exact (hRun j hj).2.1
    · exact (hRun j hj).2.2.1
  · intro t ht j hj
    refine (hrow j hj (by omega)).trans ?_
    interval_cases t
    · exact (hRun j hj).2.2.2.2.1
    · exact (hRun j hj).2.2.2.2.2.1
  · intro j hj k hk
    refine (hrow j hj (by omega)).trans ?_
    have e : sturmRowPos q S p.natDegree r.natDegree j (6 + k) =
        3 * 2 ^ q + sturmRowCramerAddr q S p.natDegree r.natDegree j k (2 ^ q - 1) := by
      unfold sturmRowPos
      simp only [show 6 + k ≠ 0 by omega, show 6 + k ≠ 1 by omega, show 6 + k ≠ 2 by omega,
        show 6 + k ≠ 3 by omega, show 6 + k ≠ 4 by omega, show 6 + k ≠ 5 by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
    rw [e]
    exact (hRun j hj).2.2.2.2.2.2 k hk
  · intro t ht
    refine hhead.trans ?_
    interval_cases t
    · exact hz0
    · exact hz1
  · intro t ht
    refine hhead.trans ?_
    interval_cases t
    · exact hsw 0 hn hfit.head0
    · exact hs1
  · exact hhead.trans (hsw p.natDegree ha hfit.lead)

/-- **Arm semantics.** -/
theorem sturmArm_run {q S : ℕ} (p r : ℤ[X]) (hS : S + 1 ≤ 2 ^ q) (hq : 0 < q) (hn6 : 6 ≤ 2 ^ q)
    (hs : r.natDegree + p.natDegree ≤ S) (hlt : r.natDegree < p.natDegree)
    (ha2 : p.natDegree + 2 ≤ 2 ^ q) (hfit : SturmArmFits q S p r) {t : ℕ} (ht : t < 2) (bit
      : Fin (2 ^ q)) :
    (sturmArm q S p.natDegree r.natDegree).contents (remainderPairBits p r)
        (sturmArm q S p.natDegree r.natDegree).depth (t * (signVariationSchedule q).width +
          bit.val) =
      modularBit ((signVariation (orderedEvaluationSign
        ((sturmHeadValue p (p.natDegree - r.natDegree) t : ℤ) : ℚ) ::
          (orderedSturmSignList (p.map (Int.castRingHom ℚ)) (r.map (Int.castRingHom ℚ))
            ((t : ℤ) : ℚ)).tail) : ℕ) : Word q) bit := by
  rw [sturmArm_route, sturmArm_input, sturmLogic_run _ q _ _ hq (by omega) ht bit,
    (sturmArm_valid p r hS hq hs hlt hfit).variation_eq hlt (by omega) rfl hn6 ha2 (by omega) ht]

/-- Arm semantics with the head degree given by an equation. -/
theorem sturmArm_run_of_eq {q S a : ℕ} (p r : ℤ[X]) (ha : p.natDegree = a) (hS : S + 1 ≤ 2 ^ q)
    (hq : 0 < q) (hn6 : 6 ≤ 2 ^ q) (hs : r.natDegree + p.natDegree ≤ S) (hlt : r.natDegree
      < p.natDegree)
    (ha2 : p.natDegree + 2 ≤ 2 ^ q) (hfit : SturmArmFits q S p r) {t : ℕ} (ht : t < 2) (bit
      : Fin (2 ^ q)) :
    (sturmArm q S a r.natDegree).contents (remainderPairBits p r)
        (sturmArm q S a r.natDegree).depth (t * (signVariationSchedule q).width + bit.val) =
      modularBit ((signVariation (orderedEvaluationSign
        ((sturmHeadValue p (p.natDegree - r.natDegree) t : ℤ) : ℚ) ::
          (orderedSturmSignList (p.map (Int.castRingHom ℚ)) (r.map (Int.castRingHom ℚ))
            ((t : ℤ) : ℚ)).tail) : ℕ) : Word q) bit := by
  subst ha
  exact sturmArm_run p r hS hq hn6 hs hlt ha2 hfit ht bit

end RelativizedClasses
