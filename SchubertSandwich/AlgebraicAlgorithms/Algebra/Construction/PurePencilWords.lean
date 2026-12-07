import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.Layout
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Subtract
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentConstraintWords
import SchubertSandwich.PolynomialSystems.Elimination.IsolatedZeroResultantEncoding

/-! # Literal coefficients of the negative pure-power perturbation -/

namespace PolynomialSystems

open MvPolynomial

/-- The number of pure powers at the given radix address, including the degree-zero case. -/
def purePowerMultiplicity (n base degree address : ℕ) : ℕ :=
  diagonalMomentWord n base degree 1 address - (if address = 0 then 1 else 0)

/-- The coefficient of the negative pure-power sum is the negative count of collisions at that radix
address. -/
theorem purePowerMultiplicity_coeff (n base degree address : ℕ) :
    (radixPolynomial base (negativePurePowers (K := ℤ) (n := n) degree)).coeff address =
      -(purePowerMultiplicity n base degree address : ℤ) := by
  have hp : (negativePurePowers degree : MvPolynomial (Fin n) ℤ) =
      1 - diagonalMomentConstraint degree (1 : ℤ) := by
    simp only [negativePurePowers, diagonalMomentConstraint, one_pow, map_one, one_mul]
    abel
  have hle : (if address = 0 then 1 else 0) ≤ diagonalMomentWord n base degree 1 address :=
    Nat.le_add_right _ _
  have hCoeff : (radixPolynomial base (diagonalMomentConstraint degree (1 : ℤ) :
      MvPolynomial (Fin n) ℤ)).coeff address = (diagonalMomentWord n base degree 1 address
        : ℤ) := by
    simpa only [Nat.cast_one] using diagonalMomentWord_coeff n base degree 1 address
  rw [hp, map_sub, map_one, Polynomial.coeff_sub, hCoeff, purePowerMultiplicity,
    Nat.cast_sub hle, neg_sub]
  simp only [Polynomial.coeff_one, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The binary directory computes the pure-power multiplicity at a radix address. -/
theorem purePowerMultiplicity_directory {n base degree address : List Bool → ℕ}
    (hn : UnaryFn n) (hb : DirectoryNat base) (hd : DirectoryNat degree) (ha : DirectoryNat
      address) :
    DirectoryNat (fun x => purePowerMultiplicity (n x) (base x) (degree x) (address x)) :=
  (diagonalMomentWord_directory hn hb hd (.constant 1) ha (.const 0) (fun _ => le_rfl)).sub
    (DirectoryNat.branch (ha.eq (.constant 0)) (.constant 1) (.constant 0))

/-- A negative count is read in fixed-width two's complement. -/
def negativeNatBit (count bit : ℕ) : Bool :=
  if count = 0 then false else !(count - 1).testBit bit

/-- The negative-integer bit formula gives the modular bit of a negated natural. -/
theorem modularBit_negativeNat {q : ℕ} (count : ℕ) (bit : Fin (2 ^ q)) :
    modularBit (-(count : Word q)) bit = negativeNatBit count bit.val := by
  by_cases hc : count = 0
  · subst count
    simp only [negativeNatBit, ite_true, Nat.cast_zero, neg_zero, modularBit, ZMod.val_zero,
      Nat.zero_testBit]
  · have h : (count : Word q) = ((count - 1 : ℕ) : Word q) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (fun v : ℕ => (v : Word q)) (Nat.sub_add_cancel (Nat.pos_of_ne_zero hc)).symm
    have h' : -(count : Word q) = -((count - 1 : ℕ) : Word q) - 1 := by rw [h]; ring
    rw [negativeNatBit, ite_eq_right hc, h', modularBit_complement, modularBit_natCast]

/-- In the perturbation, the inner parameter and all base variables have exponent zero. -/
def outerPurePencilGate (q n base degree position spatial bit : ℕ) : AddressedGate :=
  let a := outerPencilAddress q n base position
  let rest := position % (2 ^ q) / base ^ (n + 1) / base / base
  if a.inner = 0 ∧ rest = 0 then
    .constant (negativeNatBit (purePowerMultiplicity n base degree spatial) bit)
  else .constant false

/-- The perturbation coefficient selected by the address, including zero base padding. -/
def outerPurePencilValue {q : ℕ} (n base degree position : ℕ) : Word q :=
  let a := outerPencilAddress q n base position
  let rest := position % (2 ^ q) / base ^ (n + 1) / base / base
  if a.inner = 0 ∧ rest = 0 then -(purePowerMultiplicity n base degree a.shiftedSpatial : Word q)
  else 0

/-- The pure-power gate returns the selected modular bit of the outer pencil term. -/
theorem outerPurePencilGate_eval {q n base degree : ℕ} (read : ℕ → Bool)
    (position : ℕ) (bit : Fin (2 ^ q)) :
    (outerPurePencilGate q n base degree position
      (outerPencilAddress q n base position).shiftedSpatial bit.val).eval read =
      modularBit (outerPurePencilValue n base degree position) bit := by
  dsimp only [outerPurePencilGate, outerPurePencilValue]
  split_ifs
  · exact (modularBit_negativeNat _ _).symm
  · simp only [AddressedGate.eval, modularBit, ZMod.val_zero, Nat.zero_testBit]

/-- The numeric pencil fields determine a directory for the pure-power gate. -/
theorem outerPurePencilGate_directory {q n base degree position spatial bit : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hb : DirectoryNat base) (hd : DirectoryNat degree)
    (hp : DirectoryNat position) (hs : DirectoryNat spatial) (hi : DirectoryNat bit) :
    DirectoryGate (fun x => outerPurePencilGate (q x) (n x) (base x) (degree x)
      (position x) (spatial x) (bit x)) := by
  let count := purePowerMultiplicity_directory hn hb hd hs
  let N := DirectoryNat.twoPow hq
  let r := (((hp.mod N).div (hb.powUnary (hn.add (.const 1)))).div hb).div hb
  obtain ⟨_, _, inner, _, _, _, _⟩ := outerPencilAddress_directory hq hn hb hp
  refine .equal (.branch ((inner.eq (.constant 0)).and (r.eq (.constant 0)))
    (.branch (count.eq (.constant 0)) (.constant false) (.test (((count.sub (.constant
      1)).testBit hi).not)))
    (.constant false)) ?_
  intro x
  dsimp only [outerPurePencilGate]
  split_ifs <;> simp [negativeNatBit, *]

end RelativizedClasses
