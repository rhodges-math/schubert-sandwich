import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerLayout

/-! # Address calculations for the determinant operand blocks -/

namespace PolynomialSystems.Berkowitz

open Complexity RelativizedClasses Matrix

/-- Compute an identity matrix bit as a constant gate from its row, column and bit indices. -/
theorem matrixIdentity_literal_directory {q : List Bool → ℕ}
    {i j b : (x : List Bool) → Fin (2 ^ q x)}
    (hi : DirectoryNat (fun x => (i x).val)) (hj : DirectoryNat (fun x => (j x).val))
    (hb : DirectoryNat (fun x => (b x).val)) :
    DirectoryGate (fun x => .constant (modularBit ((1 : MatrixWord (q x)) (i x) (j x)) (b x))) := by
  exact (DirectoryGate.branch (hi.eq hj) (DirectoryGate.test (hb.eq (DirectoryNat.constant 0)))
    (DirectoryGate.constant false)).equal fun x => by
      by_cases h : (i x).val = (j x).val
      · have he : i x = j x := Fin.ext h
        simp only [ite_true, Matrix.one_apply, he, modularBit_one]
      · have he : i x ≠ j x := fun he => h (congrArg Fin.val he)
        simp only [h, ite_false, Matrix.one_apply, ite_eq_right he, modularBit, ZMod.val_zero,
          Nat.zero_testBit]

/-- Compute the source or constant gate for one bit of a padded moment factor. -/
theorem momentFactorBitGate_directory {q n r k t : List Bool → ℕ} (hq : UnaryFn q)
    (hn : DirectoryNat n) (hr : DirectoryNat r) (hk : DirectoryNat k) (ht : DirectoryNat t)
    {i j b : (x : List Bool) → Fin (2 ^ q x)}
    (hi : DirectoryNat (fun x => (i x).val)) (hj : DirectoryNat (fun x => (j x).val))
    (hb : DirectoryNat (fun x => (b x).val)) :
    DirectoryGate (fun x => momentFactorBitGate (q x) (n x) (r x) (k x) (t x) (i x) (j x)
      (b x)) := by
  let N := DirectoryNat.twoPow hq
  let one := DirectoryNat.constant 1
  let head := hr.add one
  let tail := hn.sub head
  let copy (a c : List Bool → ℕ) (ha : DirectoryNat a) (hc : DirectoryNat c) :
      DirectoryGate (fun x => .copy (((a x * 2 ^ q x + c x) * 2 ^ q x) + (b x).val)) :=
    .copy ((((ha.mul N).add hc).mul N).add hb)
  let zero := DirectoryGate.constant false
  let row := DirectoryGate.branch (hi.lt one) (.branch (hj.lt tail)
    (copy _ _ hr (head.add hj)) zero) zero
  let block := DirectoryGate.branch (hi.lt tail) (.branch (hj.lt tail)
    (copy _ _ (head.add hi) (head.add hj)) zero) zero
  let col := DirectoryGate.branch (hi.lt tail) (.branch (hj.lt one)
    (copy _ _ (head.add hi) hr) zero) zero
  exact .branch (ht.eq (DirectoryNat.constant 0)) row
    (.branch (ht.le hk) block (.branch (ht.eq (hk.add one)) col (matrixIdentity_literal_directory
      hi hj hb)))

private theorem matrixOperandIdentity_directory {q wire : List Bool → ℕ} (hq : UnaryFn q)
    (hw : DirectoryNat wire)
    {j : (x : List Bool) → Fin (matrixBitWidth (q x))}
    (hj : ∀ x, (j x).val = wire x) :
    DirectoryGate (fun x => .constant (matrixWordBits (1 : MatrixWord (q x)) (j x))) := by
  let N := DirectoryNat.twoPow hq
  let c (x : List Bool) := wire x / 2 ^ q x
  let hc : DirectoryNat c := hw.div N
  let idMat := matrixIdentity_literal_directory (i := fun x => ⟨c x / 2 ^ q x, by
      have hwire : wire x < matrixBitWidth (q x) := hj x ▸ (j x).isLt
      have h : c x < 2 ^ q x * 2 ^ q x := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hwire
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr h⟩)
    (j := fun x => ⟨c x % 2 ^ q x, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
    (b := fun x => ⟨wire x % 2 ^ q x, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) (hc.div N) (hc.mod N)
      (hw.mod N)
  refine idMat.equal fun x => ?_
  let v : Fin (matrixBitWidth (q x)) := ⟨wire x, hj x ▸ (j x).isLt⟩
  have he : v = j x := Fin.ext (hj x).symm
  change AddressedGate.constant (matrixWordBits (1 : MatrixWord (q x)) v) = _
  rw [he]

/-- Lift a directory for matrix entry bits to a directory indexed by packed operand wires. -/
theorem matrixOperandGate_directory {q wire : List Bool → ℕ} (hq : UnaryFn q)
    (hw : DirectoryNat wire)
    (g : (x : List Bool) → Fin (2 ^ q x) → Fin (2 ^ q x) → Fin (2 ^ q x) → AddressedGate)
    (hg : ∀ {i j b : (x : List Bool) → Fin (2 ^ q x)},
      DirectoryNat (fun x => (i x).val) → DirectoryNat (fun x => (j x).val) →
      DirectoryNat (fun x => (b x).val) → DirectoryGate (fun x => g x (i x) (j x) (b x))) :
    DirectoryGate (fun x => matrixOperandGate (q x) (g x) (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let W := (N.mul N).mul N
  let w (x : List Bool) : Fin (matrixBitWidth (q x)) :=
    ⟨wire x % matrixBitWidth (q x), Nat.mod_lt _ (matrixBitWidth_pos _)⟩
  let wNat := hw.mod W
  let cell (x : List Bool) := (w x).val / 2 ^ q x
  let cellNat := wNat.div N
  let i (x : List Bool) : Fin (2 ^ q x) :=
    ⟨cell x / 2 ^ q x, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (w x).isLt)⟩
  let j (x : List Bool) : Fin (2 ^ q x) := ⟨cell x % 2 ^ q x, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let b (x : List Bool) : Fin (2 ^ q x) := ⟨(w x).val % 2 ^ q x, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  exact .branch (hw.lt ((DirectoryNat.constant 2).mul W))
    (.branch (hw.lt W) (hg (i := i) (j := j) (b := b) (cellNat.div N) (cellNat.mod N) (wNat.mod N))
      (matrixOperandIdentity_directory hq wNat (j := w) (fun _ => rfl)))
    (DirectoryGate.constant false)

end PolynomialSystems.Berkowitz
