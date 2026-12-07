import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Readout.SpecializedReadProjGuards
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadLocalGather
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadProduct

/-! # The local-factor table is an addressed copy of earlier polynomial signs -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- A register satisfying a projected sign readback supplies either bit of its sign encoding. -/
theorem SturmProjectionSignAt.signBit {read : ℕ → Bool} {base column : ℕ} {sign : SignType}
    (h : SturmProjectionSignAt read base column sign) (i : Fin 2) :
    (sturmProjectionSignRoute base column i.val).eval read = sturmSignBit sign i := by
  fin_cases i
  · refine h.present.trans ?_
    cases sign <;> rfl
  · refine h.positive.trans ?_
    cases sign <;> rfl

/-- Reverse each factor coordinate so it agrees with the descending pivot rank bank. -/
def sturmProjectionLocalRoute (q base : ℕ) (C : SturmEndpointColumns) (wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let t := wire / 2
  let u := N - (t / N / N + 1)
  let v := N - (t / N % N + 1)
  let w := N - (t % N + 1)
  sturmProjectionSignRoute base (C.localLeading u v w) (wire % 2)

/-- All local leading tests appear consecutively in the triple-major factor bank. -/
def sturmProjectionLocalTable (S : LayerSchedule) (q base : ℕ) (C : SturmEndpointColumns)
    : LayerSchedule :=
  S.routeInto (bitSource (2 ^ (q + q + q) * 2)) (sturmProjectionLocalRoute q base C)

/-- Pack three local degrees into their row-major address in the cubic table. -/
def sturmLocalTableIndex {q : ℕ} (u v w : Fin (2 ^ q)) : Fin (2 ^ (q + q + q)) :=
  ⟨sturmTriplePosition (2 ^ q) u.val v.val w.val, by
    rw [pow_add, pow_add]
    exact block_address_lt (⟨u.val * 2 ^ q + v.val, block_address_lt u v⟩ :
      Fin (2 ^ q * 2 ^ q)) w⟩

/-- The two source flags read the sign of the declared symbolic remainder test. -/
theorem sturmProjectionLocalTable_read {R : Type*} [CommRing R] (f : R →+* ℝ) (a b
    : SymbolicSturmRow R)
    {S : LayerSchedule} {q base m n : ℕ} (C : SturmEndpointColumns) (input : Fin S.literalCount
      → Bool)
    (h : SturmEndpointSignReads f a b m n (2 ^ q) C (S.contents input S.depth) base)
    (u v w : Fin (2 ^ q)) (bit : Fin 2) :
    let k := sturmLocalTableIndex u v w
    (sturmProjectionLocalTable S q base C).circuit.eval input
      ⟨k.val * 2 + bit.val, block_address_lt k bit⟩ =
      sturmSignBit (SignType.sign (f (sturmLocalDegreeTest a b m n u.rev.val v.rev.val
        w.rev.val))) bit := by
  intro k
  let i : Fin (2 ^ (q + q + q) * 2) := ⟨k.val * 2 + bit.val, block_address_lt k bit⟩
  unfold sturmProjectionLocalTable
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents (i := i)]
  change (sturmProjectionLocalRoute q base C i.val).eval (S.contents input S.depth) = _
  unfold sturmProjectionLocalRoute
  rw [block_address_div k bit, block_address_mod k bit]
  let uv : Fin (2 ^ q * 2 ^ q) := ⟨u.val * 2 ^ q + v.val, block_address_lt u v⟩
  change (sturmProjectionSignRoute base (C.localLeading
    (2 ^ q - ((uv.val * 2 ^ q + w.val) / 2 ^ q / 2 ^ q + 1))
    (2 ^ q - ((uv.val * 2 ^ q + w.val) / 2 ^ q % 2 ^ q + 1))
    (2 ^ q - ((uv.val * 2 ^ q + w.val) % 2 ^ q + 1))) bit.val).eval (S.contents input S.depth) = _
  rw [block_address_div uv w, block_address_mod uv w]
  change (sturmProjectionSignRoute base (C.localLeading
    (2 ^ q - ((u.val * 2 ^ q + v.val) / 2 ^ q + 1))
    (2 ^ q - ((u.val * 2 ^ q + v.val) % 2 ^ q + 1)) (2 ^ q - (w.val + 1))) bit.val).eval
    (S.contents input S.depth) = _
  rw [block_address_div u v, block_address_mod u v]
  exact (h.localLeading u.rev v.rev w.rev).signBit bit

/-- There are two leading-coefficient signs before the parity-prefix computation. -/
def sturmProjectionLeadingRoute (base : ℕ) (C : SturmEndpointColumns) (wire : ℕ) : AddressedGate :=
  sturmProjectionSignRoute base (if wire < 2 then C.leftLeading else C.rightLeading) (wire % 2)

/-- The leading-sign registers read the two specialized leading coefficient signs. -/
theorem sturmProjectionLeadingRoute_read {R : Type*} [CommRing R] (f : R →+* ℝ) (a b
    : SymbolicSturmRow R)
    {capacity base m n : ℕ} (C : SturmEndpointColumns) (read : ℕ → Bool)
    (h : SturmEndpointSignReads f a b m n capacity C read base) (side bit : Fin 2) :
    (sturmProjectionLeadingRoute base C (side.val * 2 + bit.val)).eval read =
      sturmSignBit (if side.val = 0 then SignType.sign (f (a.coefficientSign m))
        else SignType.sign (f (b.coefficientSign n))) bit := by
  rw [sturmProjectionLeadingRoute, block_address_mod side bit]
  by_cases hs : side.val = 0
  · have hBit : side.val * 2 + bit.val < 2 := by rw [hs, Nat.zero_mul, Nat.zero_add]; exact bit.isLt
    rw [ite_eq_left hBit, ite_eq_left hs]
    exact h.leftLeading.signBit bit
  · have hSide : side.val = 1 := by have := side.isLt; omega
    have hBit : ¬ side.val * 2 + bit.val < 2 := by rw [hSide, Nat.one_mul]; omega
    rw [ite_eq_right hBit, ite_eq_right hs]
    exact h.rightLeading.signBit bit

/-- Routing the two leading signs from the endpoint columns is polynomial-time computable. -/
theorem sturmProjectionLeadingRouteDirectory {base : List Bool → ℕ} (hb : DirectoryNat base)
    {C : List Bool → SturmEndpointColumns} (hC : SturmEndpointColumnDirectory C) :
    DirectoryRouter (fun x _ i => sturmProjectionLeadingRoute (base x) (C x) i) := by
  intro shape layer wire hs _ hi
  let two := DirectoryNat.constant 2
  let column := DirectoryNat.branch (hi.lt two) (hC.leftLeading.comp hs) (hC.rightLeading.comp hs)
  exact sturmProjectionSignRoute_directory (hb.comp hs) column (hi.mod two)

end RelativizedClasses
