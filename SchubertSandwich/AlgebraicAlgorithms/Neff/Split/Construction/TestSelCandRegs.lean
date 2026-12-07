import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.ComposedDepth

/-! # Tests selection, candidate bank: a register-file combinator

A schedule *holds a file* `(base, F, k)` when its final layer carries the `L` base bits followed by
the registers `F 0, …, F (k - 1)` (`n` bits each). `fileStep` appends `m` registers selected from
the results of an operation fed by an arbitrary route from the file. -/

namespace RelativizedClasses

open Complexity

/-! ## Selections from an operation -/

/-- `m` words of `n` bits selected by `sel` from the results of `op`. -/
abbrev selOp (op : LayerSchedule) (n m : ℕ) (sel : ℕ → AddressedGate) : LayerSchedule :=
  op.routeInto (bitSource (m * n)) sel

/-- Selecting an operation's result bits evaluates the selector on its terminal registers. -/
theorem selOp_contents (op : LayerSchedule) (n m : ℕ) (sel : ℕ → AddressedGate)
    (input : Fin op.literalCount → Bool) {w : ℕ} (hw : w < m * n) :
    (selOp op n m sel).contents input (selOp op n m sel).depth w =
      (sel w).eval (op.contents input op.depth) := by
  rw [LayerSchedule.routeInto_contents]
  exact bitSource_contents (width := m * n)
    (fun i : Fin (bitSource (m * n)).literalCount => (sel i.val).eval (op.contents input op.depth))
    ⟨w, hw⟩

/-! ## Files -/

/-- The file: base bits, then the registers `F 0, …, F (k - 1)` of `n` bits each. -/
def fileRead (L n : ℕ) (base : ℕ → Bool) (F : ℕ → ℕ → Bool) (k w : ℕ) : Bool :=
  if w < L then base w
  else if w < L + k * n then F ((w - L) / n) ((w - L) % n)
  else false

/-- The final layer of `M` carries the file. -/
def HoldsFile (M : LayerSchedule) (input : Fin M.literalCount → Bool) (L n : ℕ) (base : ℕ → Bool)
    (F : ℕ → ℕ → Bool) (k : ℕ) : Prop :=
  ∀ w < L + k * n, M.contents input M.depth w = fileRead L n base F k w

/-- Identity on the file beside the selected operation. -/
abbrev fileStepCore (W n m : ℕ) (op : LayerSchedule) (sel route : ℕ → AddressedGate) :
    LayerSchedule :=
  (bitSource W).parallelPair ((bitSource W).routeInto (selOp op n m sel) route)

/-- Append `m` registers computed by `op` fed by `route`. -/
abbrev fileStep (M : LayerSchedule) (W n m : ℕ) (op : LayerSchedule) (sel route : ℕ →
    AddressedGate) :
    LayerSchedule :=
  M.routeInto (fileStepCore W n m op sel route) AddressedGate.copy

/-- The value computed by one step at register `j`, bit `b`. -/
def stepValue (L n : ℕ) (base : ℕ → Bool) (F : ℕ → ℕ → Bool) (k : ℕ) (op : LayerSchedule)
    (sel route : ℕ → AddressedGate) (j b : ℕ) : Bool :=
  (sel (j * n + b)).eval
    (op.contents (fun t => (route t.val).eval (fileRead L n base F k)) op.depth)

/-- Extending the visible file leaves earlier bit addresses unchanged. -/
theorem fileRead_low {L n : ℕ} (base : ℕ → Bool) (F : ℕ → ℕ → Bool) {k k' w : ℕ} (hk : k ≤ k')
    (hw : w < L + k * n) : fileRead L n base F k' w = fileRead L n base F k w := by
  unfold fileRead
  by_cases hL : w < L
  · rw [ite_eq_left hL, ite_eq_left hL]
  · have h' : w < L + k' * n := lt_of_lt_of_le hw (by have := Nat.mul_le_mul_right n hk; omega)
    rw [ite_eq_right hL, ite_eq_right hL, ite_eq_left hw, ite_eq_left h']

/-- The one-instruction update preserves the old file and appends the new results. -/
theorem fileStep_holds {M : LayerSchedule} {input : Fin M.literalCount → Bool} {L n : ℕ}
    {base : ℕ → Bool} {F : ℕ → ℕ → Bool} {k : ℕ} (hM : HoldsFile M input L n base F k) {W : ℕ}
    (hW : W = L + k * n) (hn : 0 < n) (m : ℕ) (op : LayerSchedule) (sel route : ℕ → AddressedGate)
    (hstep : ∀ j < m, ∀ b < n, stepValue L n base F k op sel route j b = F (k + j) b) :
    HoldsFile (fileStep M W n m op sel route) input L n base F (k + m) := by
  intro w hw
  rw [LayerSchedule.routeInto_contents]
  let A := bitSource W
  let B := (bitSource W).routeInto (selOp op n m sel) route
  let next : Fin (fileStepCore W n m op sel route).literalCount → Bool :=
    fun i => (AddressedGate.copy i.val).eval (M.contents input M.depth)
  have hnext : ∀ v (hv : v < W), next ⟨v, hv⟩ = fileRead L n base F k v := fun v hv =>
    hM v (hW ▸ hv)
  have hfile : (fun v => (bitSource W).contents (next ∘ Fin.cast rfl) 0 v) =
      fileRead L n base F k := by
    funext v
    change (if h : v < W then next ⟨v, h⟩ else false) = _
    split_ifs with h
    · exact hnext v h
    · unfold fileRead
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases hlow : w < W
  · have h := LayerSchedule.parallelPair_left (a := A) (b := B) rfl next ⟨w, hlow⟩
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at h
    change (A.parallelPair B).contents next (A.parallelPair B).depth w = _
    refine h.trans ?_
    refine (bitSource_contents next ⟨w, hlow⟩).trans ?_
    exact (hnext w hlow).trans (fileRead_low base F (Nat.le_add_right k m) (hW ▸ hlow)).symm
  · have hw' : w < L + (k + m) * n := hw
    have hk : w - W < m * n := by rw [hW] at hlow ⊢; rw [Nat.add_mul] at hw'; omega
    have hres : A.resultCount + (w - W) = w := by change W + (w - W) = w; omega
    have h := LayerSchedule.parallelPair_right (a := A) (b := B) rfl next
      ⟨w - W, by change w - W < m * n; exact hk⟩
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at h
    change (A.parallelPair B).contents next (A.parallelPair B).depth w = _
    refine (congrArg (fun v => (A.parallelPair B).contents next (A.parallelPair B).depth v)
      hres.symm).trans (h.trans ?_)
    change B.contents (next ∘ Fin.cast rfl) B.depth (w - W) = _
    rw [LayerSchedule.routeInto_contents]
    have hroute : (fun t : Fin (selOp op n m sel).literalCount =>
        (route t.val).eval ((bitSource W).contents (next ∘ Fin.cast rfl) (bitSource W).depth)) =
        fun t => (route t.val).eval (fileRead L n base F k) := by
      funext t
      exact congrArg (fun f => (route t.val).eval f) hfile
    rw [hroute, selOp_contents op n m sel _ hk]
    have hL : ¬ w < L := by rw [hW] at hlow; omega
    have e : w - L = k * n + (w - W) := by rw [hW] at hlow ⊢; omega
    have hidx : (w - L) / n = k + (w - W) / n := by
      rw [e, Nat.add_comm (k * n), Nat.add_mul_div_right _ _ hn, Nat.add_comm]
    have hmod : (w - L) % n = (w - W) % n := by
      rw [e, Nat.add_comm (k * n), Nat.add_mul_mod_self_right]
    have hj : (w - W) / n < m := by rw [Nat.div_lt_iff_lt_mul hn]; exact hk
    unfold fileRead
    rw [ite_eq_right hL, ite_eq_left hw', hidx, hmod]
    rw [← hstep _ hj _ (Nat.mod_lt _ hn)]
    unfold stepValue
    rw [Nat.div_add_mod' (w - W) n]
    rfl

/-- The initial file: just the input bits. -/
theorem bitSource_holds (L n : ℕ) (input : Fin L → Bool) (F : ℕ → ℕ → Bool) :
    HoldsFile (bitSource L) input L n (fun w => if h : w < L then input ⟨w, h⟩ else false) F 0 := by
  intro w hw
  simp only [Nat.zero_mul, Nat.add_zero] at hw
  refine (bitSource_contents input ⟨w, hw⟩).trans ?_
  unfold fileRead
  rw [ite_eq_left hw]
  exact (dite_eq_left (c := w < L) (t := fun h => input ⟨w, h⟩) hw).symm

/-! ## Uniformity -/

/-- The result selector has a uniform directory from its operation, shape and routing gates. -/
theorem selOp_directory {op : List Bool → LayerSchedule} (hop : LayerDirectory op)
    {n m : List Bool → ℕ} (hn : DirectoryNat n) (hm : DirectoryNat m)
    {sel : List Bool → ℕ → AddressedGate}
    (hsel : DirectoryRouter (fun shape _ wire => sel shape wire)) :
    LayerDirectory (fun x => selOp (op x) (n x) (m x) (sel x)) :=
  hop.routeInto (LayerDirectory.source (hm.mul hn)) hsel

/-- A register-file step has a uniform directory from its operand and selector routes. -/
theorem fileStep_directory {M op : List Bool → LayerSchedule} (hM : LayerDirectory M)
    (hop : LayerDirectory op) {W n m : List Bool → ℕ} (hW : DirectoryNat W) (hn : DirectoryNat n)
    (hm : DirectoryNat m) {sel route : List Bool → ℕ → AddressedGate}
    (hsel : DirectoryRouter (fun shape _ wire => sel shape wire))
    (hroute : DirectoryRouter (fun shape _ wire => route shape wire)) :
    LayerDirectory (fun x => fileStep (M x) (W x) (n x) (m x) (op x) (sel x) (route x)) := by
  have hB := (LayerDirectory.source hW).routeInto (selOp_directory hop hn hm hsel) hroute
  refine hM.routeInto ((LayerDirectory.source hW).parallelPair hB) ?_
  intro shape layer wire _ _ hw
  exact .copy hw

/-- A register-file step has unary-computable depth when the source and operation do. -/
theorem fileStep_depth_unary {M op : List Bool → LayerSchedule}
    (hM : UnaryFn (fun x => (M x).depth)) (hop : UnaryFn (fun x => (op x).depth))
    (W n m : List Bool → ℕ) (sel route : List Bool → ℕ → AddressedGate) :
    UnaryFn (fun x => (fileStep (M x) (W x) (n x) (m x) (op x) (sel x) (route x)).depth) := by
  have h0 : UnaryFn (fun x => (bitSource (W x)).depth) := (UnaryFn.const 0).of_eq fun _ => rfl
  have h0' : UnaryFn (fun x => (bitSource (m x * n x)).depth) :=
    (UnaryFn.const 0).of_eq fun _ => rfl
  have hA : UnaryFn (fun x => (selOp (op x) (n x) (m x) (sel x)).depth) :=
    routeIntoDepth_unary hop h0' _
  exact routeIntoDepth_unary hM (parallelPairDepth_unary h0 (routeIntoDepth_unary h0 hA route)) _

end RelativizedClasses
