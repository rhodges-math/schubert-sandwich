import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.IndexedDerivativeTable
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelDerivative
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleFamilyInputAt
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Dense derivative coefficient words for the final one-variable projection rows -/

namespace RelativizedClasses

open PolynomialSystems Polynomial Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem derivativeWidth_eq (q order : ℕ) :
    (parallelDerivativeSchedule q order).width = (parallelDerivativeSchedule q 0).width := by
  dsimp only [parallelDerivativeSchedule, derivativeTensor, wordProductSums, wordProductsStage,
    LayerSchedule.routeInto, LayerSchedule.append, LayerSchedule.zeroExtend]

private theorem derivativeDepth_eq (q order : ℕ) :
    (parallelDerivativeSchedule q order).depth = (parallelDerivativeSchedule q 0).depth := by
  dsimp only [parallelDerivativeSchedule, derivativeTensor, wordProductSums, wordProductsStage,
    LayerSchedule.routeInto, LayerSchedule.append, LayerSchedule.zeroExtend]

/-- One derivative circuit per pair of a projected polynomial and an order. -/
abbrev qeFreeDerivativeFamily (q polys degree : ℕ) : LayerSchedule :=
  parallelScheduleFamily (fun i => parallelDerivativeSchedule q (i % (degree + 1)))
    (polys * (degree + 1)) (parallelDerivativeSchedule q 0).width
    (parallelDerivativeSchedule q 0).depth

/-- All derivatives of a polynomial read the same dense modular coefficient row. -/
def qeFreeDerivativeLoadGate (q degree : ℕ) (base : ℕ → AddressedGate) (wire : ℕ) :
    AddressedGate :=
  let width := (parallelDerivativeSchedule q 0).width
  let i := wire / width
  let j := wire % width
  let n := 2 ^ q * 2 ^ q
  if j < n then base (i / (degree + 1) * n + j) else .constant false

/-- Compute all derivative words while retaining the sign and Boolean state needed later. -/
abbrev qeFreeDerivativeBank (source : LayerSchedule) (q polys degree kept : ℕ)
    (base retain : ℕ → AddressedGate) : LayerSchedule :=
  let F := qeFreeDerivativeFamily q polys degree
  source.routeInto (F.carryAlong kept) (F.carryRoute (qeFreeDerivativeLoadGate q degree
    base) retain)

private noncomputable def freeDerivativeArguments {q m : ℕ} (p : Fin m → Polynomial ℤ) (D : ℕ)
    (i : Fin (m * (D + 1))) :
    Fin (parallelDerivativeSchedule q (i.val % (D + 1))).literalCount → Bool :=
  polynomialPrefixBits ((p ⟨i.val / (D + 1),
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos D)).mpr i.isLt⟩).map (Int.castRingHom (Word q)))

private theorem qeFreeDerivativeLoadGate_pack {source : LayerSchedule} {q m D : ℕ}
    {base : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (p : Fin m → Polynomial ℤ)
    (hBase : ∀ (i : Fin m) (j : Fin (2 ^ q * 2 ^ q)),
      (base (i.val * (2 ^ q * 2 ^ q) + j.val)).eval (source.contents input source.depth) =
        polynomialPrefixBits ((p i).map (Int.castRingHom (Word q))) j) :
    (fun j : Fin (qeFreeDerivativeFamily q m D).literalCount =>
      (qeFreeDerivativeLoadGate q D base j.val).eval (source.contents input source.depth)) =
      parallelScheduleInputs (family := fun a => parallelDerivativeSchedule q (a % (D + 1)))
        (width := (parallelDerivativeSchedule q 0).width)
        (freeDerivativeArguments (q := q) p D) := by
  let S := parallelDerivativeSchedule q 0
  let run := fun i => parallelDerivativeSchedule q (i % (D + 1))
  have hw (i : Fin (m * (D + 1))) : (run i.val).width = S.width :=
    derivativeWidth_eq q (i.val % (D + 1))
  have hd (i : Fin (m * (D + 1))) : (run i.val).depth = S.depth :=
    derivativeDepth_eq q (i.val % (D + 1))
  funext wire
  obtain ⟨i, j, he⟩ := exists_block_address wire
  have hi : wire = ⟨i.val * S.width + j.val, block_address_lt i j⟩ := Fin.ext he
  conv_rhs => rw [hi, parallelScheduleInputs_at hw hd]
  rw [qeFreeDerivativeLoadGate, he, block_address_div i j, block_address_mod i j]
  by_cases hj : j.val < 2 ^ q * 2 ^ q
  · rw [ite_eq_left hj, LayerSchedule.contents, dite_eq_left hj]
    exact hBase ⟨i.val / (D + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos D)).mpr i.isLt⟩ ⟨j.val, hj⟩
  · rw [ite_eq_right hj, AddressedGate.eval, LayerSchedule.contents, dite_eq_right hj]

/-- The array stores the exact modular coefficients of the integer derivative tests,
and the appended registers keep the input side state. -/
theorem qeFreeDerivativeBank_contents {source : LayerSchedule} {q m D kept : ℕ}
    {base retain : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (p : Fin m → Polynomial ℤ) (side : Fin kept → Bool)
    (hBase : ∀ (i : Fin m) (j : Fin (2 ^ q * 2 ^ q)),
      (base (i.val * (2 ^ q * 2 ^ q) + j.val)).eval (source.contents input source.depth) =
        polynomialPrefixBits ((p i).map (Int.castRingHom (Word q))) j)
    (hSide : ∀ j : Fin kept, (retain j.val).eval (source.contents input source.depth) = side j)
    (hDegree : D + 1 ≤ 2 ^ q) (hp : ∀ i, (p i).natDegree ≤ D) :
    let F := qeFreeDerivativeFamily q m D
    let S := qeFreeDerivativeBank source q m D kept base retain
    let read := S.contents input S.depth
    (∀ (i : Fin (m * (D + 1))) (j bit : Fin (2 ^ q)),
      read (i.val * (parallelDerivativeSchedule q 0).width + (polynomialPrefixAddress j bit).val) =
        modularBit (((indexedDerivativeTest p D i).coeff j.val : ℤ) : Word q) bit) ∧
    ∀ j : Fin kept, read (F.width + j.val) = side j := by
  let F := qeFreeDerivativeFamily q m D
  let args := freeDerivativeArguments (q := q) p D
  let packed := parallelScheduleInputs (family := fun a => parallelDerivativeSchedule q
    (a % (D + 1)))
    (width := (parallelDerivativeSchedule q 0).width) args
  let S := qeFreeDerivativeBank source q m D kept base retain
  have hFrame : S.contents input S.depth =
      (F.carryAlong kept).contents (F.carryInputs packed side) F.depth := by
    rw [LayerSchedule.routeCarryAlong_contents, qeFreeDerivativeLoadGate_pack input p hBase,
      funext hSide]
  change (∀ (i : Fin (m * (D + 1))) (j bit : Fin (2 ^ q)),
      S.contents input S.depth _ = _) ∧ _
  rw [hFrame]
  constructor
  · intro i j bit
    let order := i.val % (D + 1)
    let f : Fin m := ⟨i.val / (D + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos D)).mpr i.isLt⟩
    let T := parallelDerivativeSchedule q order
    let slot := polynomialPrefixAddress j bit
    let k : Fin (parallelDerivativeSchedule q 0).width :=
      slot.castLE (T.resultCount_le.trans (derivativeWidth_eq q order).le)
    have hk : i.val * (parallelDerivativeSchedule q 0).width + slot.val < F.width :=
      block_address_lt i k
    rw [F.carryAlong_core packed side hk]
    have h := parallelScheduleFamily_contents
      (family := fun a => parallelDerivativeSchedule q (a % (D + 1)))
      (fun a => derivativeWidth_eq q (a.val % (D + 1)))
      (fun a => derivativeDepth_eq q (a.val % (D + 1))) args F.depth i k
    have hTail : T.contents (args i) F.depth slot.val = T.contents (args i) T.depth slot.val :=
      congrArg (fun t => T.contents (args i) t slot.val) (derivativeDepth_eq q order).symm
    refine h.trans (hTail.trans ((T.eval_eq_contents (args i) slot).symm.trans ?_))
    have hd : ((p f).map (Int.castRingHom (Word q))).natDegree < 2 ^ q :=
      (Polynomial.natDegree_map_le.trans (hp f)).trans_lt
        (Nat.lt_of_succ_le hDegree)
    have ho : order < 2 ^ q := (Nat.mod_lt _ (Nat.succ_pos D)).trans_le hDegree
    change T.circuit.eval (polynomialPrefixBits ((p f).map (Int.castRingHom (Word q)))) slot = _
    refine (parallelDerivativeSchedule_eval _ hd ho j bit).trans ?_
    exact congrArg (fun v : Word q => modularBit v bit)
      (indexedDerivativeTest_map_coeff (Int.castRingHom (Word q)) p D i j.val).symm
  · intro j
    exact F.carryAlong_retained packed side le_rfl j

/-- All derivative arms and the broadcast and carry addresses have compact descriptions. -/
theorem qeFreeDerivativeBank_directory {source : List Bool → LayerSchedule} (hs : LayerDirectory
    source)
    {q polys degree kept : List Bool → ℕ} (hq : UnaryFn q)
    (hm : DirectoryNat polys) (hd : DirectoryNat degree) (hk : DirectoryNat kept)
    {base retain : List Bool → ℕ → AddressedGate}
    (hb : DirectoryRouter (fun x _ i => base x i))
    (hr : DirectoryRouter (fun x _ i => retain x i)) :
    LayerDirectory (fun x => qeFreeDerivativeBank (source x) (q x) (polys x) (degree x)
      (kept x) (base x) (retain x)) := by
  let orders := hd.add (DirectoryNat.constant 1)
  let scalar := parallelDerivativeDirectory hq (DirectoryNat.constant 0)
  have hFamily : LayerDirectory (fun x => qeFreeDerivativeFamily (q x) (polys x) (degree x)) := by
    apply parallelScheduleFamilyDirectory (hm.mul orders) scalar.width scalar.depth
    intro shape block layer wire hShape hBlock hLayer hWire
    let hOrder := hBlock.mod (orders.comp hShape)
    exact (parallelDerivativeDirectory (hq.comp hShape) hOrder).router id_mem_FP hLayer hWire
  apply hs.routeCarryAlong hFamily hk ?_ hr
  intro shape layer wire hShape hLayer hWire
  let W := scalar.width.comp hShape
  let bytes := scalar.literalCount.comp hShape
  let j := hWire.mod W
  let p := (hWire.div W).div (orders.comp hShape)
  exact .branch (j.lt bytes) (hb hShape hLayer ((p.mul bytes).add j)) (DirectoryGate.constant false)

end RelativizedClasses
