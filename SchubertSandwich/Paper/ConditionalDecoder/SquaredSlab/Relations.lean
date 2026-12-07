import SchubertSandwich.Paper.ConditionalDecoder.SquaredSlab.Formula
import SchubertSandwich.Paper.ConditionalDecoder.SlabAtomRouter

/-! # Relation tags distinguish the derivative link from its squared bound -/

namespace Sandwich
open Complexity RelativizedClasses PolynomialSystems MvPolynomial

private def equalityCode : List Bool := [false, true, false]
private def weakCode : List Bool := [false, false, true]

private def derivativeRelationCode (word : List Bool) : List Bool :=
  if word[0]?.getD false then weakCode else equalityCode

/-- The atom tag determines equality or nonnegativity, reading the derivative flag when needed. -/
def squaredSlabRelationCode (address : List Bool) : List Bool :=
  resolveSlabAtomWord (fun _ => equalityCode) (fun _ => equalityCode)
    (fun _ => equalityCode) (fun _ => weakCode) derivativeRelationCode
    (fun _ => weakCode) (fun _ => equalityCode) address

/-- The numerical tag gives the same comparison relation as the atom. -/
def squaredSlabAddressSign : SlabAtomAddress → SignTest
  | .box _ _ | .derivative _ true | .bin _ _ => .ge
  | _ => .eq

private theorem squaredSlabRelationCode_case (r : SlabAtomAddress) :
    squaredSlabRelationCode r.code =
      if squaredSlabAddressSign r = .ge then weakCode else equalityCode := by
  cases r with
  | derivative _ flag => cases flag <;> rfl
  | _ => rfl

/-- Writing the relation bits needs a fixed tag lookup and at most one payload bit. -/
theorem squaredSlabRelationCode_mem_FP {C : List Bool → List Bool} (hc : C ∈ FP) :
    (fun x => squaredSlabRelationCode (C x)) ∈ FP := by
  have hd : (fun x => derivativeRelationCode (pairSnd x)) ∈ FP :=
    FPPred.ite_mem_FP (FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0))
      (constFn_mem_FP weakCode) (constFn_mem_FP equalityCode)
  have h := resolveSlabAtomWord_mem_FP (constFn_mem_FP equalityCode)
    (constFn_mem_FP equalityCode) (constFn_mem_FP equalityCode) (constFn_mem_FP weakCode)
    hd (constFn_mem_FP weakCode) (constFn_mem_FP equalityCode) hc
  simpa only [squaredSlabRelationCode, pairSnd_pair] using h

/-- The indexed relation literal returns only the requested bit. -/
def squaredSlabRelationLiteral (free gates d atom bit : ℕ) : Bool :=
  (squaredSlabRelationCode (slabAtomAddress free gates d atom).code)[bit]?.getD false

/-- A binary index outside the three-bit relation word returns the default bit. -/
theorem squaredSlabRelationLiteral_mem_FP {F G D A B : List Bool → List Bool}
    (hf : F ∈ FP) (hg : G ∈ FP) (hd : D ∈ FP) (ha : A ∈ FP) (hb : B ∈ FP) :
    (fun x => [squaredSlabRelationLiteral (Nat.fromBitsLE (F x)) (Nat.fromBitsLE (G x))
      (Nat.fromBitsLE (D x)) (Nat.fromBitsLE (A x)) (Nat.fromBitsLE (B x))]) ∈ FP := by
  have hcode := squaredSlabRelationCode_mem_FP (slabAtomAddressCode_mem_FP hf hg hd ha)
  have hlen : ∀ word, (squaredSlabRelationCode word).length ≤ 3 := by
    intro word
    unfold squaredSlabRelationCode resolveSlabAtomWord
    dsimp only
    split <;> try rfl
    all_goals
      repeat' split
      all_goals try decide
    all_goals
      unfold derivativeRelationCode
      split <;> decide
  refine mem_FP_of_eq (getBit_mem_FP hcode (UnaryFn.fromBitsLE_min hb (UnaryFn.const 3)))
    fun x => ?_
  unfold squaredSlabRelationLiteral
  congr 1
  by_cases h : Nat.fromBitsLE (B x) ≤ 3
  · rw [min_eq_left h]
  · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h)), List.getElem?_eq_none (hlen _),
      List.getElem?_eq_none ((hlen _).trans (by omega))]

private theorem squaredSlabAddressSign_spec {ι : Type*} {f d : ℕ} (p : TargetRationalProgram ι)
    (free : ι ≃ Fin f) (label : TargetSlabAtomLabel p d) :
    squaredSlabAddressSign (slabAtomAddressOfLabel free p label) = squaredSlabAtomSign p label := by
  rcases label with ⟨⟨i, sign⟩, g | (_ | j)⟩ | ((⟨j, upper⟩ | (⟨j, square⟩ | ⟨j, t⟩)) | _)
  all_goals try rfl
  cases square <;> rfl

/-- The relation reader matches the formula's exact serialized bit at every atom ordinal. -/
theorem squaredSlabRelation_spec {ι : Type*} {f d : ℕ} (p : TargetRationalProgram ι)
    (free : ι ≃ Fin f)
    (q : TargetSlabAtomLabel p d → MvPolynomial (Fin (squaredSlabVars f p.size d + 1)) ℤ)
    (i : Fin (squaredChartSlabFormula p free q).atomCount) {bit : ℕ} (hbit : bit < 3) :
    squaredSlabRelationLiteral f p.size d i.val bit =
      ((squaredChartSlabFormula p free q).addressBit 2 (.relation i.val bit)).getD false := by
  let order := slabAtomOrder (d := d) free p
  let label := order.symm i
  have hi : (order label).val = i.val := congrArg Fin.val (order.apply_symm_apply i)
  have hr := slabAtomAddress_spec free p label
  change slabAtomAddress f p.size d (order label).val = _ at hr
  rw [hi] at hr
  rw [squaredSlabRelationLiteral, hr, squaredSlabRelationCode_case, squaredSlabAddressSign_spec]
  simp only [RealQEFormula.addressBit, dite_eq_left i.isLt, Option.getD_some]
  change (if squaredSlabAtomSign p label = .ge then weakCode else equalityCode)[bit]?.getD
    false = (signTag (squaredSlabAtomSign p label)).testBit bit
  rw [← squaredSlabAddressSign_spec p free label]
  generalize slabAtomAddressOfLabel free p label = adr
  cases adr with
  | derivative _ flag =>
    cases flag <;> simp [squaredSlabAddressSign, signTag, equalityCode, weakCode] <;>
      interval_cases bit <;> decide
  | _ =>
    simp [squaredSlabAddressSign, signTag, equalityCode, weakCode]
    interval_cases bit <;> decide

end Sandwich
