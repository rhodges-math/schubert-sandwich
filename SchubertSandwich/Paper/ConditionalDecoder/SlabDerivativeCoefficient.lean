import SchubertSandwich.Paper.ConditionalDecoder.SlabOrderedPowers

/-! # Reading one coefficient of a shifted derivative row -/

namespace Sandwich

open Complexity RelativizedClasses PolynomialSystems

/-- Count the summands of a normal-times-derivative row that use the requested monomial. -/
def slabRowMultiplicity (dimension slot : ℕ) (normal derivative : ℕ → ℕ) : ℕ :=
  ((Finset.range dimension).filter fun i => slot = normal i + derivative i).card

/-- A polynomial number of binary monomial comparisons yields the exact row multiplicity. -/
theorem slabRowMultiplicity_unary {D Slot : List Bool → ℕ} {N G : List Bool → ℕ → ℕ}
    (hd : UnaryFn D) (hs : (fun x => (Slot x).bits) ∈ FP)
    (hn : (fun x => (N (pairFst x) (pairSnd x).length).bits) ∈ FP)
    (hg : (fun x => (G (pairFst x) (pairSnd x).length).bits) ∈ FP) :
    UnaryFn (fun x => slabRowMultiplicity (D x) (Slot x) (N x) (G x)) := by
  have htest := slabQuadraticSlot_fpPred (mem_FP_comp pairFst_mem_FP hs) hn hg
  refine (hd.count htest).of_eq fun x => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, Function.comp_apply,
    Nat.fromBitsLE_bits, slabQuadraticSlot, slabRowMultiplicity]

/-- The constant has the radius shift. The variable part carries the common shift. -/
def slabRowCoefficientWord (slot dimension multiplicity radiusShift fullShift : ℕ) (upper : Bool) :
    List Bool :=
  if slot = 0 then false :: pair dimension.bits radiusShift.bits
  else (upper && decide (multiplicity ≠ 0)) :: pair multiplicity.bits fullShift.bits

/-- Every signed coefficient uses just a binary shift and a polynomial-size magnitude. -/
theorem slabRowCoefficientWord_mem_FP {S D M R F : List Bool → List Bool}
    (hs : S ∈ FP) (hd : D ∈ FP) (hm : M ∈ FP) (hr : R ∈ FP) (hf : F ∈ FP)
    {upper : List Bool → Prop} [DecidablePred upper] (hu : FPPred upper) :
    (fun x => slabRowCoefficientWord (Nat.fromBitsLE (S x)) (Nat.fromBitsLE (D x))
      (Nat.fromBitsLE (M x)) (Nat.fromBitsLE (R x)) (Nat.fromBitsLE (F x)) (decide (upper
        x))) ∈ FP := by
  have normalize {Fields : List Bool → List Bool} (h : Fields ∈ FP) :
      (fun x => (Nat.fromBitsLE (Fields x)).bits) ∈ FP := by
    exact mem_FP_of_eq (binaryAddressAdd_mem_FP h (constFn_mem_FP [])) (fun _ => rfl)
  have hz := (binaryAddressLt_fpPred (constFn_mem_FP []) hs).not
  have hnonzero := binaryAddressLt_fpPred (constFn_mem_FP []) hm
  have hsign := FPPred.flag_mem_FP (hu.and hnonzero)
  have constant := Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (mem_FP_pair (normalize hd)
    (normalize hr))
  have other := Cobham.appendFn_mem_FP hsign (mem_FP_pair (normalize hm) (normalize hf))
  refine mem_FP_of_eq (FPPred.ite_mem_FP hz constant other) fun x => ?_
  change (if ¬0 < Nat.fromBitsLE (S x) then _ else _) = _
  simp only [slabRowCoefficientWord, Nat.not_lt, Nat.le_zero, List.singleton_append]
  split <;> rename_i h
  · rfl
  · have hn : (0 < Nat.fromBitsLE (M x)) ↔ Nat.fromBitsLE (M x) ≠ 0 := by omega
    change decide (upper x ∧ 0 < Nat.fromBitsLE (M x)) :: _ =
      (decide (upper x) && decide (Nat.fromBitsLE (M x) ≠ 0)) :: _
    by_cases ht : upper x <;> simp [ht, hn]

end Sandwich
