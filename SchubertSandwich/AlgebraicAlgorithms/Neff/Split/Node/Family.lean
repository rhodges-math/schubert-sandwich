import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Bounds

/-! # Uniform width and depth bounds for the factor arms and the node arms

The factor arms `factor q d k r c m side` (all `k < 2 ^ q`, all `d`) are bounded by
`nodeWf … x d`, `nodeDf … x d`; the node arms (all `d < 2 ^ q`) by `nodeWb … x`, `nodeDb … x`.
Both come from `layer_power_bound` applied to the family over `pair x (index bits)`. -/

namespace RelativizedClasses

open Complexity

/-- Length scale of the factor family at `(x, d)`. -/
def nodeE (qf : List Bool → ℕ) (x : List Bool) (d : ℕ) : ℕ := 2 * x.length + 2 * d.size + qf x + 6

/-- The width budget adds the two exponential bounds for factor stages of the node arm. -/
def nodeWf (qf : List Bool → ℕ) (C0 k0 C1 k1 : ℕ) (x : List Bool) (d : ℕ) : ℕ :=
  2 ^ (C0 * nodeE qf x d ^ k0) + 2 ^ (C1 * nodeE qf x d ^ k1)

/-- The depth budget adds the two polynomial bounds for factor stages of the node arm. -/
def nodeDf (qf : List Bool → ℕ) (C0 k0 C1 k1 : ℕ) (x : List Bool) (d : ℕ) : ℕ :=
  C0 * nodeE qf x d ^ k0 + C1 * nodeE qf x d ^ k1

/-- Length scale of the node-arm family at `x`. -/
def nodeL (qf : List Bool → ℕ) (x : List Bool) : ℕ := 2 * x.length + qf x + 3

/-- The common width bound for all degree arms of a node. -/
def nodeWb (qf : List Bool → ℕ) (C k : ℕ) (x : List Bool) : ℕ := 2 ^ (C * nodeL qf x ^ k)

/-- The common depth bound for all degree arms of a node. -/
def nodeDb (qf : List Bool → ℕ) (C k : ℕ) (x : List Bool) : ℕ := C * nodeL qf x ^ k

section

variable {qf : List Bool → ℕ} (hq : UnaryFn qf)
include hq

/-- The scale for one degree arm is computable in unary from the encoded shape and arm index. -/
theorem nodeE_unary {shape : List Bool → List Bool} {block : List Bool → ℕ} (hf : shape ∈ FP)
    (hb : DirectoryNat block) : UnaryFn (fun x => nodeE qf (shape x) (block x)) :=
  ((((UnaryFn.const 2).mul (UnaryFn.length hf)).add ((UnaryFn.const 2).mul hb.size_unary)).add
    (hq.comp hf)).add (UnaryFn.const 6)

/-- The depth budget at the selected degree is computable in unary. -/
theorem nodeDf_unary (C0 k0 C1 k1 : ℕ) {shape : List Bool → List Bool} {block : List Bool → ℕ}
    (hf : shape ∈ FP) (hb : DirectoryNat block) :
    UnaryFn (fun x => nodeDf qf C0 k0 C1 k1 (shape x) (block x)) :=
  ((UnaryFn.const C0).mul ((nodeE_unary hq hf hb).pow_const k0)).add
    ((UnaryFn.const C1).mul ((nodeE_unary hq hf hb).pow_const k1))

/-- The width budget at the selected degree has a binary directory. -/
theorem nodeWf_directory (C0 k0 C1 k1 : ℕ) {shape : List Bool → List Bool}
    {block : List Bool → ℕ} (hf : shape ∈ FP) (hb : DirectoryNat block) :
    DirectoryNat (fun x => nodeWf qf C0 k0 C1 k1 (shape x) (block x)) :=
  (DirectoryNat.twoPow ((UnaryFn.const C0).mul ((nodeE_unary hq hf hb).pow_const k0))).add
    (DirectoryNat.twoPow ((UnaryFn.const C1).mul ((nodeE_unary hq hf hb).pow_const k1)))

/-- The full node scale is computable in unary from the shape and factor exponent. -/
theorem nodeL_unary : UnaryFn (nodeL qf) :=
  (((UnaryFn.const 2).mul (UnaryFn.length id_mem_FP)).add hq).add (UnaryFn.const 3)

/-- The common node depth budget is computable in unary. -/
theorem nodeDb_unary (C k : ℕ) : UnaryFn (nodeDb qf C k) :=
  (UnaryFn.const C).mul ((nodeL_unary hq).pow_const k)

/-- The common node width budget has a binary directory. -/
theorem nodeWb_directory (C k : ℕ) : DirectoryNat (nodeWb qf C k) :=
  DirectoryNat.twoPow (nodeDb_unary hq C k)

end

/-- A fixed nonnegative multiple of a natural power is monotone in its base. -/
theorem pow_scale_le {C k a b : ℕ} (h : a ≤ b) : C * a ^ k ≤ C * b ^ k :=
  Nat.mul_le_mul_left C (Nat.pow_le_pow_left h k)

/-- **Factor bounds.** -/
theorem factor_bounds {factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule}
    (hFU : FactorUniform factor) {qf r c m : List Bool → ℕ} (hq : UnaryFn qf)
    (hr : DirectoryNat r) (hc : DirectoryNat c) (hm : DirectoryNat m) :
    ∃ C0 k0 C1 k1 : ℕ, ∀ x d k side, k < 2 ^ qf x →
      (factor (qf x) d k (r x) (c x) (m x) side).width ≤ nodeWf qf C0 k0 C1 k1 x d ∧
      (factor (qf x) d k (r x) (c x) (m x) side).depth ≤ nodeDf qf C0 k0 C1 k1 x d := by
  have hd : DirectoryNat (fun y => Nat.fromBitsLE (pairFst (pairSnd y))) :=
    DirectoryNat.read (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)
  have hk : DirectoryNat (fun y => Nat.fromBitsLE (pairSnd (pairSnd y))) := DirectoryNat.read
    snd2_mem_FP
  have hbound : ∀ side : Bool, ∃ C k : ℕ, ∀ x d j, j < 2 ^ qf x →
      (factor (qf x) d j (r x) (c x) (m x) side).width ≤ 2 ^ (C * nodeE qf x d ^ k) ∧
      (factor (qf x) d j (r x) (c x) (m x) side).depth ≤ C * nodeE qf x d ^ k := by
    intro side
    obtain ⟨C, k, h⟩ := layer_power_bound
      (hFU.1 side (hq.comp pairFst_mem_FP) hd hk (hr.comp pairFst_mem_FP) (hc.comp pairFst_mem_FP)
        (hm.comp pairFst_mem_FP))
      (hFU.2 side (hq.comp pairFst_mem_FP) hd hk (hr.comp pairFst_mem_FP) (hc.comp pairFst_mem_FP)
        (hm.comp pairFst_mem_FP))
    refine ⟨C, k, fun x d j hj => ?_⟩
    have hy := h (pair x (pair d.bits j.bits))
    simp only [pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits] at hy
    have hlen : (pair x (pair d.bits j.bits)).length + 1 ≤ nodeE qf x d := by
      rw [pair_length, pair_bits_length, Nat.size_eq_bits_len]
      unfold nodeE
      have := size_le_of_lt_two_pow hj
      omega
    exact ⟨hy.1.trans (Nat.pow_le_pow_right (by norm_num) (pow_scale_le hlen)),
      hy.2.trans (pow_scale_le hlen)⟩
  obtain ⟨C0, k0, h0⟩ := hbound false
  obtain ⟨C1, k1, h1⟩ := hbound true
  refine ⟨C0, k0, C1, k1, fun x d j side hj => ?_⟩
  unfold nodeWf nodeDf
  cases side
  · have := h0 x d j hj
    exact ⟨this.1.trans (Nat.le_add_right _ _), this.2.trans (Nat.le_add_right _ _)⟩
  · have := h1 x d j hj
    exact ⟨this.1.trans (Nat.le_add_left _ _), this.2.trans (Nat.le_add_left _ _)⟩

/-- **Node-arm bounds.** -/
theorem nodeArm_bounds {select : ℕ → ℕ → ℕ → ℕ → LayerSchedule}
    {factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule}
    (hSU : SelectUniform select) (hFU : FactorUniform factor) {qf r c m : List Bool → ℕ}
    (hq : UnaryFn qf) (hr : DirectoryNat r) (hc : DirectoryNat c) (hm : DirectoryNat m)
    {C0 k0 C1 k1 : ℕ}
    (hfb : ∀ x d k side, k < 2 ^ qf x →
      (factor (qf x) d k (r x) (c x) (m x) side).depth ≤ nodeDf qf C0 k0 C1 k1 x d) :
    ∃ C k : ℕ, ∀ x d, d < 2 ^ qf x →
      (nodeArm select factor (qf x) d (r x) (c x) (m x) (nodeWf qf C0 k0 C1 k1 x d)
        (nodeDf qf C0 k0 C1 k1 x d)).width ≤ nodeWb qf C k x ∧
      (nodeArm select factor (qf x) d (r x) (c x) (m x) (nodeWf qf C0 k0 C1 k1 x d)
        (nodeDf qf C0 k0 C1 k1 x d)).depth ≤ nodeDb qf C k x := by
  have hd : DirectoryNat (fun y => Nat.fromBitsLE (pairSnd y)) := DirectoryNat.read pairSnd_mem_FP
  obtain ⟨C, k, h⟩ := layer_power_bound
    (nodeArm_directory hSU hFU (hq.comp pairFst_mem_FP) hd (hr.comp pairFst_mem_FP)
      (hc.comp pairFst_mem_FP) (hm.comp pairFst_mem_FP)
      (nodeWf_directory hq C0 k0 C1 k1 pairFst_mem_FP hd)
      (DirectoryNat.ofUnary (nodeDf_unary hq C0 k0 C1 k1 pairFst_mem_FP hd)))
    (nodeArm_depth_unary hSU (hq.comp pairFst_mem_FP) hd (hr.comp pairFst_mem_FP)
      (hc.comp pairFst_mem_FP) (nodeDf_unary hq C0 k0 C1 k1 pairFst_mem_FP hd)
      (fun y k side hk => hfb (pairFst y) _ k side hk))
  refine ⟨C, k, fun x d hd' => ?_⟩
  have hy := h (pair x d.bits)
  simp only [pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits] at hy
  have hlen : (pair x d.bits).length + 1 ≤ nodeL qf x := by
    rw [pair_bits_length]
    unfold nodeL
    have := size_le_of_lt_two_pow hd'
    omega
  exact ⟨hy.1.trans (Nat.pow_le_pow_right (by norm_num) (pow_scale_le hlen)),
    hy.2.trans (pow_scale_le hlen)⟩

end RelativizedClasses
