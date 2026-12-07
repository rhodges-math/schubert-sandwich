import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandSpec
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandOut
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandShape

/-! # Candidate bank: the gadget

All `2 ^ candSlotBits q` slot arms run side by side on the node record; output wire
`s (1 + 2 ^ q)` is the valid bit of slot `s` (bit `0` of register 45) and the next `2 ^ q` wires are
its numerator word (register 46). -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Output wire `w`: slot `w / (1 + n)`, its valid bit or a bit of its numerator word. -/
def candGather (q d r c w : ℕ) : AddressedGate :=
  .copy (w / (1 + 2 ^ q) * (candArm q d r c 0).width + recordWidth q +
    (if w % (1 + 2 ^ q) = 0 then 45 * 2 ^ q else 46 * 2 ^ q + (w % (1 + 2 ^ q) - 1)))

/-- The candidate bank. -/
def candidateBank (q d r c : ℕ) : LayerSchedule :=
  (broadcastFamily (candArm q d r c) (2 ^ candSlotBits q)).routeInto
    (bitSource (2 ^ candSlotBits q * (1 + 2 ^ q))) (candGather q d r c)

/-- The candidate circuit reads one scaled polynomial record. -/
theorem candidateBank_literal (q d r c : ℕ) :
    (candidateBank q d r c).literalCount = scaledPolynomialRecordWidth q := rfl

/-- The candidate output has room for every slot's validity flag and integer word. -/
theorem candidateBank_result (q d r c : ℕ) :
    2 ^ candSlotBits q * (1 + 2 ^ q) ≤ (candidateBank q d r c).resultCount := le_rfl

/-! ## Directory and depth -/

/-- The candidate bank has a uniform directory in its shape parameters. -/
theorem candidateBank_directory {q d r c : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat d)
    (hr : DirectoryNat r) (hc : DirectoryNat c) :
    LayerDirectory (fun x => candidateBank (q x) (d x) (r x) (c x)) := by
  have hN : DirectoryNat (fun x => 2 ^ candSlotBits (q x)) :=
    (DirectoryNat.twoPow (((UnaryFn.const 2).mul hq).add (UnaryFn.const 5))).congr fun _ => rfl
  have h0 := candArm_directory hq hd hr hc (candCst 0)
  have hB : LayerDirectory (fun x => broadcastFamily (candArm (q x) (d x) (r x) (c x)) (2 ^
    candSlotBits (q x))) := by
    refine broadcastFamilyDirectory (family := fun x => candArm (q x) (d x) (r x) (c x)) hN h0 ?_
    intro shape block layer wire hs hblk hl hw
    exact (candArm_directory (hq.comp hs) (hd.comp hs) (hr.comp hs) (hc.comp hs) hblk).router
      id_mem_FP hl hw
  have hT := LayerDirectory.source (hN.mul ((candCst 1).add (DirectoryNat.twoPow hq)))
  refine hB.routeInto hT ?_
  intro shape layer wire hs _ hw
  let n := DirectoryNat.twoPow (hq.comp hs)
  let m := (candCst 1).add n
  let t := hw.mod m
  let base := ((hw.div m).mul (h0.width.comp hs)).add (selRecordWidth_dir (hq.comp hs))
  refine .equal (.branch (t.eq (candCst 0)) (.copy (base.add ((candCst 45).mul n)))
    (.copy (base.add (((candCst 46).mul n).add (t.sub (candCst 1)))))) fun x => ?_
  unfold candGather
  dsimp only
  split_ifs <;> rfl

/-- The candidate bank has unary-computable depth in its shape parameters. -/
theorem candidateBank_depth {q d r c : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat d)
    (hr : DirectoryNat r) (hc : DirectoryNat c) :
    UnaryFn (fun x => (candidateBank (q x) (d x) (r x) (c x)).depth) :=
  routeIntoDepth_unary (broadcastFamilyDepth_unary (candArm_depth hq hd hr hc (candCst 0)))
    (UnaryFn.const 0) _

/-! ## Arm sizes -/

/-- The candidate instruction program writes forty-seven additional words. -/
theorem candProg_size (q d r c s : ℕ) : progSize (candProg q d r c s) = 47 := by
  simp only [candProg, candInstrs, List.map_cons, List.map_nil, progSize, Instr.size]

/-- The executed program adds one word per register counted by its instruction sizes. -/
theorem runProg_resultCount (q : ℕ) : ∀ (prog : List Instr) (M : LayerSchedule) (k : ℕ),
    M.resultCount = recordWidth q + k * 2 ^ q →
      (runProg q prog M k).resultCount = recordWidth q + (k + progSize prog) * 2 ^ q
  | [], M, k, h => by
    show M.resultCount = recordWidth q + (k + 0) * 2 ^ q
    rw [Nat.add_zero]
    exact h
  | ι :: rest, M, k, h => by
    show (runProg q rest (ι.step M q k) (k + ι.size)).resultCount =
      recordWidth q + (k + (ι.size + progSize rest)) * 2 ^ q
    rw [runProg_resultCount q rest _ _ (by
      rw [Instr.step_eq]
      show recordWidth q + k * 2 ^ q + ι.size * 2 ^ q = _
      ring)]
    ring

/-- A candidate arm has room for the polynomial record and forty-seven output words. -/
theorem candArm_width_ge (q d r c s : ℕ) : recordWidth q + 47 * 2 ^ q ≤ (candArm q d r c
    s).width := by
  unfold candArm
  have h := runProg_resultCount q (candProg q d r c s) (bitSource (recordWidth q)) 0
    (by show recordWidth q = recordWidth q + 0 * 2 ^ q; ring)
  rw [candProg_size] at h
  have h3 := (runProg q (candProg q d r c s) (bitSource (recordWidth q)) 0).resultCount_le
  omega

/-! ## Evaluation -/

/-- Gathering a slot reads its validity flag or integer bit from that slot's candidate arm. -/
theorem candGather_eval (q d r c : ℕ) {w s t : ℕ} (hdiv : w / (1 + 2 ^ q) = s) (hmod : w %
    (1 + 2 ^ q) = t)
    (F : ℕ → Bool) :
    (candGather q d r c w).eval F =
      F (s * (candArm q d r c 0).width + (recordWidth q + (if t = 0 then 45 * 2 ^ q else 46 * 2 ^ q
        + (t - 1)))) := by
  unfold candGather
  rw [AddressedGate.eval, hdiv, hmod, Nat.add_assoc]

/-- The bank evaluates each addressed candidate slot bit as its exact validity or integer
encoding. -/
theorem candidateBank_eval {q d r c w : ℕ} {rec : GaussianScaledPolynomial} {P : ℚ[X]} (hd : 2 ≤ d)
    (hPd : P.natDegree = d) (hP : rec.value = P.map (algebraMap ℚ GaussianRational))
    (hdeg : rec.numerator.natDegree ≤ d) (hfit : rec.FitsPrefix (d + 1) w)
    (hq : candBits d r c w < 2 ^ q) (s : Fin (2 ^ candSlotBits q)) (t : ℕ) (ht : t < 1 + 2 ^ q) :
    (candidateBank q d r c).contents
        (fun i => scaledPolynomialRecordBits rec (Fin.cast (candidateBank_literal q d r c) i))
        (candidateBank q d r c).depth (s.val * (1 + 2 ^ q) + t) =
      armRead q (fun t => if h : t < recordWidth q then scaledPolynomialRecordBits (q :=
        q) rec ⟨t, h⟩
        else false) (candVal rec q d r c s.val) 47
        (recordWidth q + (if t = 0 then 45 * 2 ^ q else 46 * 2 ^ q + (t - 1))) := by
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  have hw : s.val * (1 + 2 ^ q) + t < 2 ^ candSlotBits q * (1 + 2 ^ q) := by
    have h1 : (s.val + 1) * (1 + 2 ^ q) ≤ 2 ^ candSlotBits q * (1 + 2 ^ q) :=
      Nat.mul_le_mul_right _ s.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hdiv : (s.val * (1 + 2 ^ q) + t) / (1 + 2 ^ q) = s.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  have hmod : (s.val * (1 + 2 ^ q) + t) % (1 + 2 ^ q) = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  have hX : recordWidth q + (if t = 0 then 45 * 2 ^ q else 46 * 2 ^ q + (t - 1)) <
      (candArm q d r c 0).width := by
    have := candArm_width_ge q d r c 0
    split_ifs <;> omega
  have hL : ∀ j : Fin (2 ^ candSlotBits q), (candArm q d r c j.val).literalCount =
      (candArm q d r c 0).literalCount := fun j => (candArm_same q d r c j.val 0).2.2.1
  have hW : ∀ j : Fin (2 ^ candSlotBits q), (candArm q d r c j.val).width =
      (candArm q d r c 0).width := fun j => (candArm_same q d r c j.val 0).1
  have hD : ∀ j : Fin (2 ^ candSlotBits q), (candArm q d r c j.val).depth =
      (candArm q d r c 0).depth := fun j => (candArm_same q d r c j.val 0).2.1
  unfold candidateBank
  rewrite [LayerSchedule.routeInto_contents]
  refine (bitSource_contents _ ⟨_, hw⟩).trans ?_
  show (candGather q d r c (s.val * (1 + 2 ^ q) + t)).eval _ = _
  refine (candGather_eval q d r c hdiv hmod _).trans ?_
  refine (broadcastFamily_contents hL hW hD _ s ⟨_, hX⟩).trans ?_
  let inp0 : Fin (recordWidth q) → Bool := fun i => scaledPolynomialRecordBits (q := q) rec ⟨i.val,
    i.isLt⟩
  have hM := bitSource_holds (recordWidth q) (2 ^ q) inp0 (wordFile q (candVal rec q d r c s.val))
  have hR := runProg_holds (baseWords_record q rec) (baseRecord_record q rec) (candProg q d
    r c s.val)
    (bitSource (recordWidth q)) inp0 0 hM (candProg_spec s.val _ hd hPd hP hdeg hfit hq)
  rewrite [candProg_size] at hR
  have hlt : recordWidth q + (if t = 0 then 45 * 2 ^ q else 46 * 2 ^ q + (t - 1)) <
      recordWidth q + (0 + 47) * 2 ^ q := by
    split_ifs <;> omega
  refine Eq.trans ?_ (hR _ hlt)
  exact congrArg₂ (fun i e => (candArm q d r c s.val).contents i e
    (recordWidth q + (if t = 0 then 45 * 2 ^ q else 46 * 2 ^ q + (t - 1)))) (funext fun i =>
      rfl) (hD s).symm

/-! ## The gadget -/

/-- The candidate bank satisfies the uniformity, bounds and exact slot conditions. -/
theorem candGadget_holds : CandGadget candidateBank candidateSlots candBits where
  literal := candidateBank_literal
  result := candidateBank_result
  directory := candidateBank_directory
  depth := candidateBank_depth
  bits_poly := candBits_poly
  bits_ge := candBits_ge
  list := fun q P r c hd hq => candidateSlots_list q P r c hd hq
  bound := fun _ _ _ _ _ _ h => slotValue_bound h
  eval := by
    intro q d r c w rec P hd hPd hP hdeg hfit hq s
    obtain ⟨h45, h46⟩ := cand_out (s := s.val) (q := q) (r := r) (c := c) hd hPd hP hdeg
    constructor
    · have h := candidateBank_eval hd hPd hP hdeg hfit hq s 0 (by omega)
      refine (congrArg ((candidateBank q d r c).contents
        (fun i => scaledPolynomialRecordBits rec (Fin.cast (candidateBank_literal q d r c) i))
        (candidateBank q d r c).depth) (Nat.add_zero (s.val * (1 + 2 ^ q))).symm).trans (h.trans ?_)
      rw [ite_eq_left rfl, armRead_reg0 _ _ (show 45 < 47 by norm_num),
        modularBit_01 (x := candVal rec q d r c s.val 45) (cv45_01 rec q d r c s.val)]
      change (decide (0 = 0) && decide (cv45 rec q d r c s.val = 1)) = (slotValue q P r c
        s.val).isSome
      by_cases h' : cv45 rec q d r c s.val = 1
      · simp [h', h45.mp h']
      · have h'' : ¬ (slotValue q P r c s.val).isSome = true := fun h3 => h' (h45.mpr h3)
        simp only [decide_true, Bool.true_and, h', decide_false]
        simpa using h''
    · intro bit
      have h := candidateBank_eval hd hPd hP hdeg hfit hq s (1 + bit.val) (by omega)
      refine (congrArg ((candidateBank q d r c).contents
        (fun i => scaledPolynomialRecordBits rec (Fin.cast (candidateBank_literal q d r c) i))
        (candidateBank q d r c).depth) (Nat.add_assoc (s.val * (1 + 2 ^ q)) 1 bit.val)).trans
          (h.trans ?_)
      rw [ite_eq_right (show ¬ 1 + bit.val = 0 by omega),
        show 1 + bit.val - 1 = bit.val by omega, ← Nat.add_assoc, armRead_reg _ _ (show 46 < 47 by
          norm_num) bit.isLt]
      change modularBit ((cv46 rec q d r c s.val : ℤ) : Word q) _ = _
      rw [h46]
      rfl

end RelativizedClasses
