import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.PowerBasis

/-! # The two Taylor basis banks and the retained original coefficients -/

namespace RelativizedClasses

open Complexity Polynomial
open scoped Polynomial

/-- Capacity of one modular Gaussian polynomial coefficient prefix. -/
abbrev gaussianCoefficientCapacity (q : ℕ) : ℕ := 2 * (2 ^ q * 2 ^ q)

/-- Read the selected component, coefficient and position of a prefix. -/
def gaussianCoefficientAddress (q : ℕ) (imag : Bool) (degree bit : ℕ) : ℕ :=
  imag.toNat * (2 ^ q * 2 ^ q) + (degree * 2 ^ q + bit)

/-- Each valid Gaussian coefficient bit address fits in the coefficient bank. -/
theorem gaussianCoefficientAddress_lt {q : ℕ} (imag : Bool) (degree bit : Fin (2 ^ q)) :
    gaussianCoefficientAddress q imag degree.val bit.val < gaussianCoefficientCapacity q := by
  have h := block_address_lt degree bit
  cases imag <;> simp only [gaussianCoefficientAddress, gaussianCoefficientCapacity,
    Bool.toNat_true,
    Bool.toNat_false, zero_mul, zero_add, one_mul] <;> omega

/-- Decode an addressed Gaussian component, coefficient, and bit. -/
theorem gaussianCoeffAddress_decode {q : ℕ}
    (imag : Bool) (j bit : Fin (2 ^ q)) :
    let k := gaussianCoefficientAddress q imag j.val bit.val
    (decide (2 ^ q * 2 ^ q ≤ k) = imag) ∧
      (k % (2 ^ q * 2 ^ q) / 2 ^ q = j.val) ∧ (k % 2 ^ q = bit.val) := by
  intro k
  let n := 2 ^ q
  let a : Fin (n * n) := ⟨j.val * n + bit.val, block_address_lt j bit⟩
  let b : Fin 2 := ⟨imag.toNat, by cases imag <;> decide⟩
  have h : k = b.val * (n * n) + a.val := rfl
  have hk : k % (n * n) = a.val := h ▸ block_address_mod b a
  have hj : a.val / n = j.val := block_address_div j bit
  have hb : a.val % n = bit.val := block_address_mod j bit
  constructor
  · cases imag
    · have hlt : k < n * n := by
        simpa only [k, gaussianCoefficientAddress, Bool.toNat_false, zero_mul, zero_add] using
          (block_address_lt j bit)
      exact decide_eq_false (not_le.mpr hlt)
    · have hge : n * n ≤ k := by change n * n ≤ 1 * (n * n) + a.val; omega
      exact decide_eq_true hge
  · constructor
    · rw [hk]
      exact hj
    · have hp : k % n = (k % (n * n)) % n :=
        (Nat.mod_mod_of_dvd k (dvd_mul_left n n)).symm
      rw [hp, hk]
      exact hb

/-- Every Gaussian prefix address has a component, coefficient, and bit. -/
theorem exists_gaussianCoefficientAddress {q : ℕ} (k : Fin (gaussianCoefficientCapacity q)) :
    ∃ (imag : Bool) (j bit : Fin (2 ^ q)), k.val = gaussianCoefficientAddress q imag j.val
      bit.val := by
  obtain ⟨component, part, hk⟩ := exists_block_address (show Fin (2 * (2 ^ q * 2 ^ q)) from k)
  obtain ⟨j, bit, hp⟩ := exists_block_address part
  let im := decide (component.val = 1)
  have hc : im.toNat = component.val := by
    have h := component.isLt
    by_cases h1 : component.val = 1
    · simp [im, h1]
    · have h0 : component.val = 0 := by omega
      simp [im, h0]
  exact ⟨im, j, bit, by rw [gaussianCoefficientAddress, hc, hk, hp]⟩

/-- The Gaussian prefix is compatible with word addressing within either component. -/
theorem gaussianPolynomialBits_component {q : ℕ} (p : GaussianModPolynomial q) (imag : Bool)
    (degree bit : Fin (2 ^ q)) :
    gaussianPolynomialBits p
      ⟨gaussianCoefficientAddress q imag degree.val bit.val, gaussianCoefficientAddress_lt
        imag degree bit⟩ =
      modularBit (PolynomialSystems.QuadraticComponents.component imag (p.coeff degree.val))
        bit := by
  calc
    _ = polynomialPrefixBits (PolynomialSystems.QuadraticComponents.componentPolynomial imag p)
      (polynomialPrefixAddress degree bit) :=
      gaussianPolynomialBits_at p imag (polynomialPrefixAddress degree bit)
    _ = _ := by rw [polynomialPrefixBits_at,
      PolynomialSystems.QuadraticComponents.coeff_componentPolynomial]

/-- The input consists of the two homogeneous bases and the original polynomial. -/
abbrev taylorPowerSource (q : ℕ) : LayerSchedule := bitSource (3 * gaussianCoefficientCapacity q)

/-- Choose the Gaussian polynomial stored in a packed basis or coefficient slot. -/
def taylorPowerInputPolynomials {q : ℕ} (L D p : GaussianModPolynomial q)
    (slot : Fin 3) : GaussianModPolynomial q :=
  if slot.val = 0 then L else if slot.val = 1 then D else p

/-- Place the linear base, the constant denominator base, and the source
polynomial in that order. -/
noncomputable def taylorPowerInputs {q : ℕ} (L D p : GaussianModPolynomial q) :
    Fin (taylorPowerSource q).literalCount → Bool :=
  (bitSource (gaussianCoefficientCapacity q)).packBlocks
    (fun slot => gaussianPolynomialBits (taylorPowerInputPolynomials L D p slot))

/-- Get one packed polynomial bit in the common input frame. -/
theorem taylorPowerSource_read {q : ℕ} (L D p : GaussianModPolynomial q)
    (slot : Fin 3) (bit : Fin (gaussianCoefficientCapacity q)) :
    (taylorPowerSource q).contents (taylorPowerInputs L D p) 0
      (slot.val * gaussianCoefficientCapacity q + bit.val) =
      gaussianPolynomialBits (taylorPowerInputPolynomials L D p slot) bit := by
  let i : Fin (3 * gaussianCoefficientCapacity q) :=
    ⟨slot.val * gaussianCoefficientCapacity q + bit.val, block_address_lt slot bit⟩
  change (bitSource _).contents _ 0 i.val = _
  rw [bitSource_contents]
  simp only [taylorPowerInputs, LayerSchedule.packBlocks, i, block_address_div slot bit,
    block_address_mod slot bit, dite_eq_left bit.isLt]

/-- The two exponent arrays are disjoint and keep a copy of the old coefficients. -/
abbrev taylorPowerBank (q : ℕ) : LayerSchedule := (gaussianPowerBasis q).replicate 2

/-- Each basis register receives the polynomial at the corresponding leading input slot. -/
def taylorPowerRoute (q wire : ℕ) : AddressedGate :=
  let width := (gaussianPowerBasis q).width
  let bit := wire % width
  if bit < gaussianCoefficientCapacity q then
    .copy (wire / width * gaussianCoefficientCapacity q + bit) else .constant false

/-- Both basis arrays occupy the active frame and the source coefficients occupy the carried
prefix. -/
abbrev taylorPowerFrame (q : ℕ) : LayerSchedule :=
  let B := taylorPowerBank q
  let n := gaussianCoefficientCapacity q
  (taylorPowerSource q).routeInto (B.carryAlong n)
    (B.carryRoute (taylorPowerRoute q) (fun wire => .copy (2 * n + wire)))

private theorem taylorPowerFrame_contents {q : ℕ} (L D p : GaussianModPolynomial q) :
    let P := gaussianPowerBasis q
    let B := taylorPowerBank q
    let inputs := P.packBlocks (fun i : Fin 2 => gaussianPolynomialBits (if i.val
      = 0 then L else D))
    let T := taylorPowerFrame q
    T.contents (taylorPowerInputs L D p) T.depth =
      (B.carryAlong _).contents (B.carryInputs inputs (gaussianPolynomialBits p)) B.depth := by
  intro P B inputs T
  let n := gaussianCoefficientCapacity q
  have run := LayerSchedule.routeCarryAlong_contents (taylorPowerSource q) B n (taylorPowerRoute q)
    (fun wire => .copy (2 * n + wire)) (taylorPowerInputs L D p)
  have hcore : (fun i : Fin B.literalCount => (taylorPowerRoute q i.val).eval
    ((taylorPowerSource q).contents (taylorPowerInputs L D p) 0)) = inputs := by
    funext wire
    obtain ⟨slot, bit, h⟩ := exists_block_address wire
    simp only [taylorPowerRoute, inputs, P, LayerSchedule.packBlocks, h, block_address_div slot bit,
      block_address_mod slot bit]
    by_cases hk : bit.val < gaussianCoefficientCapacity q
    · rw [ite_eq_left hk, dite_eq_left hk, AddressedGate.eval]
      let i : Fin 3 := slot.castLE (by decide)
      have hr := taylorPowerSource_read L D p i ⟨bit.val, hk⟩
      change (taylorPowerSource q).contents (taylorPowerInputs L D p) 0
        (slot.val * gaussianCoefficientCapacity q + bit.val) =
          gaussianPolynomialBits (if slot.val = 0 then L else if slot.val = 1 then D else p)
            ⟨bit.val, hk⟩ at hr
      by_cases hz : slot.val = 0
      · rw [ite_eq_left hz] at hr ⊢
        exact hr
      · have h1 : slot.val = 1 := by have hb := slot.isLt; omega
        rw [ite_eq_right hz, ite_eq_left h1] at hr
        rw [ite_eq_right hz]
        exact hr
    · rw [ite_eq_right hk, dite_eq_right hk, AddressedGate.eval]
  have hhold : (fun i : Fin n => (AddressedGate.copy (2 * n + i.val)).eval
    ((taylorPowerSource q).contents (taylorPowerInputs L D p) 0)) = gaussianPolynomialBits p := by
    funext bit
    change (taylorPowerSource q).contents (taylorPowerInputs L D p) 0
      ((2 : Fin 3).val * gaussianCoefficientCapacity q + bit.val) = _
    rw [taylorPowerSource_read]
    rfl
  rw [hcore, hhold] at run
  exact run

/-- Read any retained component coefficient after the two power banks. -/
theorem taylorPowerFrame_readOriginal {q : ℕ} (L D p : GaussianModPolynomial q)
    (imag : Bool) (degree bit : Fin (2 ^ q)) :
    (taylorPowerFrame q).contents (taylorPowerInputs L D p) (taylorPowerFrame q).depth
      ((taylorPowerBank q).width + gaussianCoefficientAddress q imag degree.val bit.val) =
        modularBit (PolynomialSystems.QuadraticComponents.component imag (p.coeff degree.val))
          bit := by
  rw [taylorPowerFrame_contents]
  let s := taylorPowerBank q
  let i : Fin (gaussianCoefficientCapacity q) := ⟨_, gaussianCoefficientAddress_lt imag degree bit⟩
  change (s.carryAlong _).contents _ s.depth (s.width + i.val) = _
  rw [s.carryAlong_retained _ _ le_rfl i]
  exact gaussianPolynomialBits_component p imag degree bit

/-- Read a coefficient of one power of either basis. -/
theorem taylorPowerFrame_readPower {q : ℕ} (L D p : GaussianModPolynomial q)
    (basis : Fin 2) (exponent degree bit : Fin (2 ^ q)) (imag : Bool) :
    (taylorPowerFrame q).contents (taylorPowerInputs L D p) (taylorPowerFrame q).depth
      (basis.val * (gaussianPowerBasis q).width + (exponent.val * gaussianBasisWord q +
        gaussianCoefficientAddress q imag degree.val bit.val)) =
        modularBit (PolynomialSystems.QuadraticComponents.component imag
          (((if basis.val = 0 then L else D) ^ exponent.val).coeff degree.val)) bit := by
  let G := gaussianPowerBasis q
  let B := taylorPowerBank q
  let k : Fin (gaussianCoefficientCapacity q) := ⟨_, gaussianCoefficientAddress_lt imag degree bit⟩
  let j : Fin (gaussianBasisWord q) := ⟨k.val, k.isLt.trans_le (gaussianPolynomialPower q q
    0).resultCount_le⟩
  let i : Fin G.width := ⟨exponent.val * gaussianBasisWord q + j.val,
    (block_address_lt exponent j).trans_le (le_max_right _ _)⟩
  rw [taylorPowerFrame_contents]
  rw [B.carryAlong_core _ _ (block_address_lt basis i),
    G.replicate_contents _ G.depth basis i]
  change (gaussianPowerBasis q).contents (gaussianPolynomialBits (if basis.val = 0 then L else D))
    (gaussianPowerBasis q).depth (exponent.val * gaussianBasisWord q + k.val) = _
  rw [gaussianPowerBasis_contents _ exponent k]
  exact gaussianPolynomialBits_component _ imag degree bit

/-- Uniform instruction descriptions for the input-coefficient and basis banks. -/
theorem taylorPowerFrameDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => taylorPowerFrame (q x)) := by
  let n := DirectoryNat.twoPow hq
  let C := (DirectoryNat.constant 2).mul (n.mul n)
  let G := gaussianPowerBasisDirectory hq
  let B := G.replicate (DirectoryNat.constant 2)
  apply (LayerDirectory.source ((DirectoryNat.constant 3).mul C)).routeCarryAlong B C
  · intro shape layer wire hs _ hw
    let bits := C.comp hs
    let width := G.width.comp hs
    let bit := hw.mod width
    exact .branch (bit.lt bits) (.copy (((hw.div width).mul bits).add bit)) (DirectoryGate.constant
      false)
  · intro shape layer wire hs _ hw
    exact .copy (((DirectoryNat.constant 2).mul (C.comp hs)).add hw)

end RelativizedClasses
