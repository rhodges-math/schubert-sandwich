import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.DispatchCoreDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.FirstPassingDirectory

/-! # Degree dispatch: select `branch (P.natDegree)` from a node record

Flags (slot `i` tests the real coefficient word `2 ^ q - 1 - i` for a set bit), the first passing
flag is the slot of the degree, and the indexed dispatch over the reversed branch family returns
the result of `branch P.natDegree`. -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- Slot `i`, bit `b` reads bit `b` of the real coefficient word `2 ^ q - 1 - i`. -/
def degFlagRoute (q wire : ℕ) : AddressedGate :=
  .copy ((2 ^ q - 1 - wire / 2 ^ q) * 2 ^ q + wire % 2 ^ q)

/-- The coefficient flag bank tests numerator words in descending degree order. -/
abbrev degFlagBank (q : ℕ) : LayerSchedule :=
  (bitSource (scaledPolynomialRecordWidth q)).routeInto ((balancedDisjunction q).replicate (2 ^ q))
    (degFlagRoute q)

/-- The one-hot slot of the highest nonzero coefficient (in reversed order). -/
abbrev degreeMask (q : ℕ) : LayerSchedule :=
  (degFlagBank q).routeInto (firstPassingSchedule q) (fun i => .copy (i * 2 ^ q))

/-- The degree dispatch over `branch d`, `d < 2 ^ q`. -/
abbrev degreeDispatch (branch : ℕ → LayerSchedule) (q Wb Db R : ℕ) : LayerSchedule :=
  indexedDispatch (degreeMask q) (fun i => branch (2 ^ q - 1 - i)) q Wb Db R

/-- Changing the degree index along an equality preserves the addressed circuit contents. -/
theorem LayerSchedule.contents_index_congr (branch : ℕ → LayerSchedule) {L d d' : ℕ} (e : d = d')
    (input : Fin L → Bool) (h1 : (branch d).literalCount = L) (h2 : (branch d').literalCount = L) :
    (branch d).contents (fun i => input (Fin.cast h1 i)) (branch d).depth =
      (branch d').contents (fun i => input (Fin.cast h2 i)) (branch d').depth := by
  subst e
  rfl

section

variable {q n B : ℕ} {rec : GaussianScaledPolynomial} {P : ℚ[X]}

/-- The flag for a coefficient in descending degree order records whether it is nonzero. -/
theorem degFlagBank_flag (hB : B < 2 ^ q) (h : NeffNodeRecord n B rec P) (i : Fin (2 ^ q)) :
    (degFlagBank q).contents (scaledPolynomialRecordBits rec) (degFlagBank q).depth
      (i.val * 2 ^ q) =
      decide (P.coeff (2 ^ q - 1 - i.val) ≠ 0) := by
  have h0 : 0 < 2 ^ q := Nat.two_pow_pos q
  let j : Fin (2 ^ q) := ⟨2 ^ q - 1 - i.val, by omega⟩
  let inputs : Fin (2 ^ q) → Fin (balancedDisjunction q).literalCount → Bool := fun _ b =>
    modularBit (((rec.numerator.coeff j.val).re : ℤ) : ZMod (2 ^ (2 ^ q))) b
  let inputs' : Fin (2 ^ q) → Fin (balancedDisjunction q).literalCount → Bool := fun i' b =>
    modularBit (((rec.numerator.coeff (2 ^ q - 1 - i'.val)).re : ℤ) : ZMod (2 ^ (2 ^ q))) b
  rw [LayerSchedule.routeInto_contents]
  have hnext : (fun w : Fin ((balancedDisjunction q).replicate (2 ^ q)).literalCount =>
      (degFlagRoute q w.val).eval ((bitSource (scaledPolynomialRecordWidth q)).contents
        (scaledPolynomialRecordBits rec) (bitSource (scaledPolynomialRecordWidth q)).depth)) =
      (balancedDisjunction q).packBlocks inputs' := by
    funext w
    unfold degFlagRoute LayerSchedule.packBlocks
    rw [dite_eq_left (show w.val % (balancedDisjunction q).width < (balancedDisjunction
      q).literalCount
      from Nat.mod_lt _ h0), AddressedGate.eval]
    have hw : w.val < 2 ^ q * 2 ^ q := w.isLt
    let i' : Fin (2 ^ q) := ⟨w.val / 2 ^ q, (Nat.div_lt_iff_lt_mul h0).mpr hw⟩
    let j' : Fin (2 ^ q) := ⟨2 ^ q - 1 - i'.val, by omega⟩
    let b : Fin (2 ^ q) := ⟨w.val % 2 ^ q, Nat.mod_lt _ h0⟩
    have e := scaledPolynomialRecordBits_real (q := q) rec j' b
    have hlt : j'.val * 2 ^ q + b.val < scaledPolynomialRecordWidth q := by
      have := block_address_lt j' b
      simp only [scaledPolynomialRecordWidth, gaussianCoefficientCapacity]
      omega
    exact (bitSource_contents _ ⟨_, hlt⟩).trans e
  rw [hnext]
  have e := LayerSchedule.replicate_contents (balancedDisjunction q) inputs'
    (balancedDisjunction q).depth i ⟨0, h0⟩
  rw [Nat.add_zero] at e
  refine e.trans ?_
  rw [← LayerSchedule.eval_eq_contents (balancedDisjunction q) _ ⟨0, Nat.one_pos⟩,
    show (⟨0, Nat.one_pos⟩ : Fin (balancedDisjunction q).resultCount) = 0 from rfl,
    balancedDisjunction_eval]
  congr 1
  exact propext (h.exists_bit_iff hB (2 ^ q - 1 - i.val))

/-- The degree mask marks the first nonzero coefficient in descending order. -/
theorem degreeMask_contents (hB : B < 2 ^ q) (h : NeffNodeRecord n B rec P) (j : Fin (2 ^ q)) :
    (degreeMask q).contents (scaledPolynomialRecordBits rec) (degreeMask q).depth j.val =
      (decide (P.coeff (2 ^ q - 1 - j.val) ≠ 0) &&
        !(decide (∃ i : Fin (2 ^ q), i.val < j.val ∧ decide (P.coeff (2 ^ q - 1 - i.val) ≠ 0)
          = true))) := by
  rw [LayerSchedule.routeInto_contents]
  have hnext : (fun i : Fin (firstPassingSchedule q).literalCount =>
      (AddressedGate.copy (i.val * 2 ^ q)).eval
        ((degFlagBank q).contents (scaledPolynomialRecordBits rec) (degFlagBank q).depth)) =
      fun i : Fin (2 ^ q) => decide (P.coeff (2 ^ q - 1 - i.val) ≠ 0) := by
    funext i
    rw [AddressedGate.eval]
    exact degFlagBank_flag hB h i
  rw [hnext, ← LayerSchedule.eval_eq_contents (firstPassingSchedule q) _ j,
    firstPassingSchedule_eval]

/-- The degree mask is one-hot at slot `2 ^ q - 1 - P.natDegree`. -/
theorem degreeMask_onehot (hn : n < 2 ^ q) (hB : B < 2 ^ q) (h : NeffNodeRecord n B rec P)
    (hP : P ≠ 0) (j : Fin (2 ^ q)) :
    (degreeMask q).contents (scaledPolynomialRecordBits rec) (degreeMask q).depth j.val = true ↔
      j.val = 2 ^ q - 1 - P.natDegree := by
  have hd : P.natDegree < 2 ^ q := lt_of_le_of_lt h.natDegree_le' hn
  have hlead : P.coeff P.natDegree ≠ 0 := by
    rw [← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have hzero : ∀ i : ℕ, P.natDegree < i → P.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt hi
  rw [degreeMask_contents hB h j]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    not_exists, not_and]
  constructor
  · rintro ⟨hj, hbefore⟩
    have h1 : 2 ^ q - 1 - j.val ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hj
    by_contra hne
    have hlt : 2 ^ q - 1 - P.natDegree < j.val := by omega
    exact hbefore ⟨2 ^ q - 1 - P.natDegree, by omega⟩ hlt
      (by rw [show 2 ^ q - 1 - (2 ^ q - 1 - P.natDegree) = P.natDegree by omega]; exact hlead)
  · intro hj
    refine ⟨by rw [show 2 ^ q - 1 - j.val = P.natDegree by omega]; exact hlead, ?_⟩
    intro i hi
    exact not_not.mpr (hzero (2 ^ q - 1 - i.val) (by have := i.isLt; omega))

/-- **Degree dispatch.** On the record of a nonzero node polynomial `P` (degree and record bits
below `2 ^ q`), the dispatch returns the result bits of `branch P.natDegree`. -/
theorem degreeDispatch_contents (branch : ℕ → LayerSchedule) (Wb Db R : ℕ)
    (hL : ∀ d, d < 2 ^ q → (branch d).literalCount = scaledPolynomialRecordWidth q)
    (hR : ∀ d, d < 2 ^ q → (branch d).resultCount = R)
    (hW : ∀ d, d < 2 ^ q → (branch d).width ≤ Wb)
    (hD : ∀ d, d < 2 ^ q → (branch d).depth ≤ Db)
    (hn : n < 2 ^ q) (hB : B < 2 ^ q) (h : NeffNodeRecord n B rec P) (hP : P ≠ 0)
    (b : ℕ) (hb : b < R) :
    (degreeDispatch branch q Wb Db R).contents (scaledPolynomialRecordBits rec)
        (degreeDispatch branch q Wb Db R).depth b =
      (branch P.natDegree).contents
        (fun i => scaledPolynomialRecordBits rec
          (Fin.cast (hL P.natDegree (lt_of_le_of_lt h.natDegree_le' hn)) i))
        (branch P.natDegree).depth b := by
  have hd : P.natDegree < 2 ^ q := lt_of_le_of_lt h.natDegree_le' hn
  have hlt : ∀ j, j < 2 ^ q → 2 ^ q - 1 - j < 2 ^ q := fun j _ => by omega
  let k : Fin (2 ^ q) := ⟨2 ^ q - 1 - P.natDegree, by omega⟩
  have e := indexedDispatch_contents (degreeMask q) (fun i => branch (2 ^ q - 1 - i)) q Wb Db R rfl
    (fun j hj => hL _ (hlt j hj)) (fun j hj => hR _ (hlt j hj)) (fun j hj => hW _ (hlt j hj))
    (fun j hj => hD _ (hlt j hj)) (scaledPolynomialRecordBits rec) k
    (fun j => (degreeMask_onehot hn hB h hP j).trans ⟨fun e => Fin.ext e, fun e =>
      congrArg Fin.val e⟩)
    b hb
  refine e.trans ?_
  have hk : 2 ^ q - 1 - k.val = P.natDegree := by simp only [k]; omega
  exact congrFun (LayerSchedule.contents_index_congr branch hk (scaledPolynomialRecordBits
    rec) _ _) b

end

end RelativizedClasses
