import SchubertSandwich.RelativizedClasses.CircuitIteration.OracleBootCopyProof
import SchubertSandwich.RelativizedClasses.CircuitIteration.OracleBootSlots
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.UnaryRegisterPreparation

/-! # Run the bounded oracle startup from the fresh input -/

namespace RelativizedClasses.CircuitIteration.OracleBootLayout

open Complexity Complexity.TM

variable {query : List Bool → List Bool} {advance : Bool → List Bool → List Bool}
  {op : PackedOracleTransforms query advance} {bound : Polynomial ℕ}
  (s : OracleBootLayout op bound)

/-- The workspace covers only the header, the clipped copy, and the three short callback runs. -/
structure BootBudget (rank len tail : List Bool) (peak : ℕ) : Prop where
  /-- The full short header fits. -/
  headerFits : (pair rank (pair len [])).length + 1 ≤ peak
  /-- It survives the capped copy unchanged. -/
  headerSurvives : (pair rank (pair len [])).length ≤ bound.eval (pair rank (pair len [])).length
  /-- Both the unary copy count and the clip's moving head fit. -/
  quotaFits : bound.eval (pair rank (pair len [])).length + 2 ≤ peak
  /-- The prepared oracle-loop capacity fits. -/
  capacityFits : op.capacity (bound.eval (pair rank (pair len [])).length) + 1 ≤ peak
  /-- Time to write the quota. -/
  quotaTime : 1 + s.quota.timeBound.eval (pair rank (pair len [])).length ≤ peak
  /-- Time to write the reusable capacity. -/
  capacityTime : 1 + s.capacity.timeBound.eval (pair rank (pair len [])).length ≤ peak
  /-- Time to turn the clipped copy into the initial state. -/
  seedTime : 1 + s.seed.timeBound.eval
    ((pair rank (pair len tail)).take (bound.eval (pair rank (pair len [])).length + 1)).length ≤
      peak

/-- The startup places the exact loop boundary on the active tapes. The three completed
callback blocks remain parked on their own tapes. -/
theorem boot_run (rank len tail : List Bool) (peak : ℕ) (budgets : s.BootBudget rank len tail
  peak) :
    let raw := pair rank (pair len tail)
    let limit := bound.eval (pair rank (pair len [])).length
    let active := if limit < raw.length + 2 then finalWord false else pair [] raw
    ∃ last, WorkspaceBetween s.boot (initialMachineTapes s.count raw) last raw.length
        (3 * peak + 5) ∧ last.Parked ∧ last.RegistersFit peak ∧
      last = (op.boundary raw active (op.capacity limit)).embed s.activeSlots last.work := by
  intro raw limit active
  let header := pair rank (pair len [])
  let cap := op.capacity limit
  let base := parkedMachineTapes s.count raw
  let stage₁ := base.setWork s.headerTape (registerWord header)
  have pos : 1 ≤ peak := by have := budgets.headerFits; omega
  have headerFit : header.length ≤ peak := (Nat.le_succ _).trans budgets.headerFits
  have headerBound : oracleBootBound bound header = limit :=
    congrArg bound.eval (oracleBootHeaderSize_spec rank len [])
  have stage₁empty (i : Fin s.count) (ne : i ≠ s.headerTape) : stage₁.work i = parkedBlank :=
    MachineTapes.setWork_elsewhere base ne _
  obtain ⟨one, park₁, mark₁, fit₁⟩ := s.readHeader_run rank len tail peak pos budgets.headerFits
  have quotaOutside : s.quotaTape ∉ Set.range s.quotaSlots := by
    intro h
    obtain e | e | e := s.quotaSlots_range h
    · have := congrArg Fin.val e; simp at this
    · have := congrArg Fin.val e; simp at this
    · simp only [quota_val] at e
      omega
  have quotaNe : s.quotaTape ≠ s.headerTape := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have ready₁ := ready_applyPre s.quota.machine s.quotaSlots stage₁ header
    (by rw [quotaSlots_input, MachineTapes.setWork_at])
    (fun i _ h => stage₁empty i (by simpa only [quotaSlots_input] using h))
  obtain ⟨stage₂, two, park₂, mark₂, fit₂, input₂, out₂, header₂, quota₂, keep₂⟩ :=
    transformRegister_run s.quota s.quotaSlots s.quotaTape quotaOutside stage₁ raw.length peak
      header
      park₁ mark₁ fit₁ (by change 1 ≤ _; omega) rfl (stage₁empty _ quotaNe) ready₁
      headerFit budgets.quotaTime
      (by simpa only [headerBound, List.length_replicate] using budgets.quotaFits)
  rw [quotaSlots_input] at header₂
  have survives₂ (i : Fin s.count) (unseen : i ∉ Set.range s.quotaSlots)
      (ne : i ≠ s.quotaTape) (nh : i ≠ s.headerTape) : stage₂.work i = parkedBlank :=
    (keep₂ i unseen ne).trans (stage₁empty i nh)
  have low₁ (i : Fin op.tapeCount) :
      stage₂.work (s.activeSlots i) = parkedBlank := by
    apply survives₂
    · intro h; have := s.quotaSlots_low h; rw [active_val] at this; exact (not_le_of_gt i.isLt) this
    · intro eq; have h := congrArg Fin.val eq; simp only [active_val, quota_val] at h; omega
    · intro eq; have h := congrArg Fin.val eq; simp only [active_val, header_val] at h; omega
  have capOutside : s.activeSlots op.capacityTape ∉ Set.range s.capacitySlots := by
    intro h
    have := s.capacitySlots_low h
    rw [active_val] at this
    exact (not_le_of_gt op.capacityTape.isLt) this
  have ready₂ := ready_applyPre s.capacity.machine s.capacitySlots stage₂ header
    (by rwa [capacitySlots_input]) (by
      intro i used ne
      rw [capacitySlots_input] at ne
      apply survives₂ i _ _ ne
      · intro clash
        rcases s.quotaSlots_range clash with e | e | e
        · exact ne e
        · subst i
          rcases s.capacitySlots_range used with h | h | h
          · exact ne h
          · have := congrArg Fin.val h; simp at this
          · simp only [quotaRaw_val] at h; omega
        · rcases s.capacitySlots_range used with h | h | h
          · exact ne h
          · subst i; simp only [capacityRaw_val] at e; omega
          · omega
      · intro eq
        subst i
        rcases s.capacitySlots_range used with h | h | h
        · exact ne h
        · have := congrArg Fin.val h; simp at this
        · simp only [quota_val] at h; omega)
  obtain ⟨stage₃, three, park₃, mark₃, fit₃, input₃, out₃, _, cap₃, keep₃⟩ :=
    transformRegister_run s.capacity s.capacitySlots (s.activeSlots op.capacityTape) capOutside
      stage₂ raw.length peak header park₂ mark₂ fit₂ (by rw [input₂]; change 1 ≤ _; omega)
      out₂ (low₁ _) ready₂ headerFit budgets.capacityTime
      (by simpa only [headerBound, List.length_replicate] using budgets.capacityFits)
  have active₃ (i : Fin op.tapeCount) (h : i ≠ op.capacityTape) :
      stage₃.work (s.activeSlots i) = parkedBlank := by
    rw [keep₃ _ (fun h => (not_le_of_gt i.isLt) (s.capacitySlots_low h))
      (s.activeSlots.injective.ne h), low₁]
  have keepBand₃ (i : Fin s.count) (hi : op.tapeCount + 5 ≤ i.val)
      (higher : i.val = op.tapeCount + 5 ∨
        op.tapeCount + 6 + s.quota.workCount + s.capacity.workCount ≤ i.val) :
      stage₃.work i = parkedBlank := by
    rw [keep₃]
    · apply survives₂
      · intro h
        rcases s.quotaSlots_range h with e | e | e
        · subst i; simp only [header_val] at hi; omega
        · subst i; simp only [quotaRaw_val] at hi; omega
        · omega
      · intro eq; subst i; simp only [quota_val] at hi; omega
      · intro eq; subst i; simp only [header_val] at hi; omega
    · intro h
      rcases s.capacitySlots_range h with e | e | e
      · subst i; simp only [header_val] at hi; omega
      · subst i; simp only [capacityRaw_val] at hi; omega
      · omega
    · intro eq; subst i; simp only [active_val] at hi
      have h := op.capacityTape.isLt
      omega
  have rawEq : stage₃.work s.rawTape = parkedBlank := by
    rw [keep₃]
    · apply survives₂
      · intro h; rcases s.quotaSlots_range h with e | e | e
        · have := congrArg Fin.val e; simp at this
        · have := congrArg Fin.val e; simp at this
        · simp only [raw_val] at e; omega
      · intro e; have := congrArg Fin.val e; simp at this
      · intro e; have := congrArg Fin.val e; simp at this
    · intro h; rcases s.capacitySlots_range h with e | e | e
      · have := congrArg Fin.val e; simp at this
      · have := congrArg Fin.val e; simp at this
      · simp only [raw_val] at e; omega
    · intro e; have h := congrArg Fin.val e; simp only [raw_val, active_val] at h
      have := op.capacityTape.isLt; omega
  have quotaEq : stage₃.work s.quotaTape = registerWord (List.replicate (limit + 1) true) := by
    rw [keep₃, quota₂, headerBound]
    · intro h; rcases s.capacitySlots_range h with e | e | e
      · have := congrArg Fin.val e; simp at this
      · have := congrArg Fin.val e; simp at this
      · simp only [quota_val] at e; omega
    · intro e; have h := congrArg Fin.val e; simp only [quota_val, active_val] at h
      have := op.capacityTape.isLt; omega
  let clipped := raw.take (limit + 1)
  let copied := stage₃.cappedCopyExit s.rawTape s.quotaTape raw (limit + 1)
  let stage₄ : MachineTapes s.count :=
    { copied.setWork s.rawTape (registerWord clipped) with input := registerWord raw }
  obtain ⟨four, park₄, mark₄, fit₄, raw₄, keep₄⟩ := s.readCapped_run stage₃ raw (limit + 1)
    peak budgets.quotaFits park₃ mark₃ fit₃ (input₃.trans input₂) out₃ rawEq quotaEq
  have outsideRaw (i : Fin op.tapeCount) : s.activeSlots i ≠ s.rawTape := by
    intro h; have e := congrArg Fin.val h; simp only [active_val, raw_val] at e; omega
  have outsideQuota (i : Fin op.tapeCount) : s.activeSlots i ≠ s.quotaTape := by
    intro h; have e := congrArg Fin.val h; simp only [active_val, quota_val] at e; omega
  have stateBlank : stage₄.work (s.activeSlots op.stateTape) = parkedBlank :=
    (keep₄ _ (outsideRaw _) (outsideQuota _)).trans (active₃ _ (by
      intro e; have h := congrArg Fin.val e; change 0 = 1 at h; cases h))
  have ready₄ := ready_applyPre s.seed.machine s.seedSlots stage₄ clipped
    (by rwa [seedSlots_input]) (by
      intro i used ne
      rw [seedSlots_input] at ne
      have band : op.tapeCount + 5 ≤ i.val ∧
          (i.val = op.tapeCount + 5 ∨ op.tapeCount + 6 + s.quota.workCount + s.capacity.workCount
            ≤ i.val) := by
        rcases s.seedSlots_range used with h | h | h
        · exact (ne h).elim
        · subst i; simp
        · exact ⟨by omega, Or.inr h⟩
      rw [keep₄ i ne (by intro e; subst i; simp only [quota_val] at band; omega)]
      exact keepBand₃ i band.1 band.2)
  have seedFit : (oracleBootSeed bound clipped).length + 1 ≤ peak := by
    have h := s.seed.computes.output_length_le clipped
    have t := budgets.seedTime
    change 1 + s.seed.timeBound.eval clipped.length ≤ peak at t
    omega
  obtain ⟨last, five, park₅, mark₅, fit₅, input₅, out₅, _, stored, keep₅⟩ :=
    transformRegister_run s.seed s.seedSlots (s.activeSlots op.stateTape)
      (fun h => (not_le_of_gt op.stateTape.isLt) (s.seedSlots_low h)) stage₄ raw.length peak clipped
      park₄ mark₄ fit₄ (by change 1 ≤ _; omega) out₃ stateBlank ready₄
      (by dsimp only [clipped]; rw [List.length_take]; have := budgets.quotaFits; omega)
      budgets.seedTime seedFit
  rw [oracleBootSeed_take bound rank len tail budgets.headerSurvives] at stored
  have activeEq : last = (op.boundary raw active cap).embed s.activeSlots last.work := by
    refine MachineTapes.ext_work input₅ ?_ out₅
    intro i
    by_cases placed : i ∈ Set.range s.activeSlots
    · obtain ⟨j, rfl⟩ := placed
      rw [MachineTapes.embed_at]
      change last.work (s.activeSlots j) =
        if j = op.stateTape then registerWord active
        else if j = op.capacityTape then regTape cap else parkedBlank
      by_cases state : j = op.stateTape
      · subst j
        simpa only [ite_eq_left rfl, ite_true] using stored
      · rw [ite_eq_right state, keep₅ _ (fun h => (not_le_of_gt j.isLt) (s.seedSlots_low h))
          (s.activeSlots.injective.ne state), keep₄ _ (outsideRaw _) (outsideQuota _)]
        by_cases storage : j = op.capacityTape
        · subst j
          simpa only [ite_eq_left rfl, ite_true, headerBound, registerWord_replicate_true] using
            cap₃
        · rw [ite_eq_right storage]
          exact active₃ j storage
    · exact (MachineTapes.embed_outside _ _ _ placed).symm
  let S := 3 * peak + 5
  have prep : WorkspaceBetween s.parkedBoot base last raw.length S := by
    exact (one.mono (by omega)).seq_parked (by omega) (by
      exact ⟨registerWord_invariant _, fun _ => registerWord_invariant [], registerWord_invariant
        []⟩)
      park₁ (two.seq_parked (by omega) (mark₁.cfg _) park₂
        (three.seq_parked (by omega) (mark₂.cfg _) park₃
          ((four.mono (by omega)).seq_parked (by omega) (mark₃.cfg _) park₄ five)))
  have init := parkInitialMachineTapes_run s.count raw
  have parkInitial : base.Parked :=
    ⟨registerWord_parked _, fun _ => parked_parkedBlank, parked_parkedBlank⟩
  have run := (init.mono (by omega : 1 ≤ S)).seq_parked (by omega)
    ((initialMachineTapes_markers s.count raw).cfg _) parkInitial prep
  exact ⟨last, run, park₅, fit₅, activeEq⟩

end RelativizedClasses.CircuitIteration.OracleBootLayout
