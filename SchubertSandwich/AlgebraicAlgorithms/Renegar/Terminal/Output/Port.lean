import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.DerivativeCoefficientRoute
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.QEDNFResultRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.DerivativeBank

/-! # The final output word from projected coefficients and compact accepted profiles -/

namespace RelativizedClasses

open PolynomialSystems Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Use one coefficient slot for degree zero through the largest projection degree. -/
def qeFreeOutputShape (q polys degree rows factor inputWidth : ℕ) : QEDNFShape :=
  ⟨rows, polys * (degree + 1), degree + 1, 2 ^ q, factor, inputWidth⟩

/-- Derive the integer test polynomials, encode their coefficients, and write the DNF. -/
abbrev qeFreeOutputPort (source : LayerSchedule) (q polys degree rows factor inputWidth : ℕ)
    (base retain : ℕ → AddressedGate) : LayerSchedule :=
  let s := qeFreeOutputShape q polys degree rows factor inputWidth
  let F := qeFreeDerivativeFamily q polys degree
  let S := qeFreeDerivativeBank source q polys degree s.rowLength base retain
  let B := qeCoefficientBankSchedule S q s (qeDerivativeCoefficientGate q s)
    (fun wire => .copy (F.width + wire))
  qeDNFOutputSchedule B s

private theorem presenceWire_lt (s : QEDNFShape) (r : Fin s.rowCount) :
    s.presenceWire r.val < s.rowLength := by
  let zero : Fin s.rowStride := ⟨0, by unfold QEDNFShape.rowStride; omega⟩
  simpa only [zero, Nat.add_zero, QEDNFShape.presenceWire, QEDNFShape.rowLength] using
    block_address_lt r zero

private theorem signWire_lt (s : QEDNFShape) (r : Fin s.rowCount) (a : Fin s.atomCount)
    (b : Fin 2) :
    s.signWire r.val a.val b.val < s.rowLength := by
  have hb : 2 * a.val + b.val < 2 * s.atomCount := by
    simpa only [Nat.mul_comm] using block_address_lt a b
  let i : Fin s.rowStride := ⟨1 + (2 * a.val + b.val), Nat.add_lt_add_left hb _⟩
  exact block_address_lt r i

private theorem magnitude_lt_from_signed {q : ℕ} {z : ℤ} (h : signedWordFits (2 ^ q) z) :
    z.natAbs < 2 ^ (2 ^ q) := by
  have hN : 0 < 2 ^ q := Nat.two_pow_pos q
  have hPow : (2 : ℤ) ^ (2 ^ q - 1) < (2 : ℤ) ^ (2 ^ q) :=
    pow_lt_pow_right₀ (by decide) (by omega)
  have ha : |z| < (2 : ℤ) ^ (2 ^ q) := abs_lt.mpr ⟨by linarith [h.1], h.2.trans hPow⟩
  rw [← Int.natCast_natAbs] at ha
  exact_mod_cast ha

/-- The physical final port emits precisely the original Renegar output word.
The incoming profile table has its stable row order and the incoming
projection bank contains the original dense integer polynomials modulo the word width. -/
theorem qeFreeOutputPort_eval {source : LayerSchedule} {q m D capacity factor inputWidth : ℕ}
    {base retain : ℕ → AddressedGate} (input : Fin source.literalCount → Bool)
    (p : Fin m → Polynomial ℤ) (rows : List (Fin (m * (D + 1)) → SignType))
    (rowRead : ℕ → Bool)
    (hBase : ∀ (i : Fin m) (j : Fin (2 ^ q * 2 ^ q)),
      (base (i.val * (2 ^ q * 2 ^ q) + j.val)).eval (source.contents input source.depth) =
        polynomialPrefixBits ((p i).map (Int.castRingHom (Word q))) j)
    (hRetain : ∀ j : Fin (qeFreeOutputShape q m D capacity factor inputWidth).rowLength,
      (retain j.val).eval (source.contents input source.depth) = rowRead j.val)
    (hRows : rows.length ≤ capacity)
    (hPresence : ∀ r : Fin capacity,
      rowRead ((qeFreeOutputShape q m D capacity factor inputWidth).presenceWire r.val) =
        (rows[r.val]?).isSome)
    (hSigns : ∀ (r : Fin capacity) (a : Fin (m * (D + 1))) (profile : Fin (m * (D + 1)) → SignType),
      rows[r.val]? = some profile →
      let s := qeFreeOutputShape q m D capacity factor inputWidth
      rowRead (s.signWire r.val a.val 0) = decide (profile a = .pos) ∧
      rowRead (s.signWire r.val a.val 1) = decide (profile a = .zero))
    (hDegree : D + 1 ≤ 2 ^ q) (hp : ∀ i, (p i).natDegree ≤ D)
    (hFit : ∀ (a : Fin (m * (D + 1))) (i : ℕ),
      signedWordFits (2 ^ q) ((indexedDerivativeTest p D a).coeff i)) :
    List.ofFn ((qeFreeOutputPort source q m D capacity factor inputWidth base retain).circuit.eval
      input) =
      (indexedSignDNF (indexedDerivativeTest p D) rows).outputWord factor inputWidth := by
  let s := qeFreeOutputShape q m D capacity factor inputWidth
  let F := qeFreeDerivativeFamily q m D
  let S := qeFreeDerivativeBank source q m D s.rowLength base retain
  let C := qeDerivativeCoefficientGate q s
  let R := fun wire : ℕ => AddressedGate.copy (F.width + wire)
  let B := qeCoefficientBankSchedule S q s C R
  let polynomials := indexedDerivativeTest p D
  obtain ⟨hDeriv, hSide⟩ := qeFreeDerivativeBank_contents input p
    (fun j : Fin s.rowLength => rowRead j.val) hBase hRetain hDegree hp
  have hWords : ∀ (a : Fin s.atomCount) (d : Fin s.coefficientCount) (b : Fin (2 ^ q)),
      S.contents input S.depth (a.val * (parallelDerivativeSchedule q 0).width +
        (d.val * 2 ^ q + b.val)) =
      modularBit (((polynomials a).coeff d.val : ℤ) : Word q) b :=
    fun a d b => hDeriv a (d.castLE hDegree) b
  have hInput := congrFun (qeDerivativeCoefficientGate_pack (q := q) (s := s) polynomials hWords)
  obtain ⟨hRowBank, hCoefficientBank⟩ :=
    qeCoefficientBankSchedule_reads (source := S) (q := q) (s := s) (coefficients := C)
      (rows := R) input polynomials
      (fun j : Fin s.rowLength => rowRead j.val) hInput
      (fun j => hSide j) (fun a d => hFit a d.val) (le_rfl : s.coefficientWidth ≤ 2 ^ q)
  have hBanks : QEDNFBanks s (B.contents input B.depth) polynomials rows := by
    refine ⟨hRows, ?_, ?_, hCoefficientBank, ?_, fun a d => magnitude_lt_from_signed (hFit a d)⟩
    · intro r
      exact (hRowBank ⟨_, presenceWire_lt s r⟩).trans (hPresence r)
    · intro r a profile hr
      exact ⟨(hRowBank ⟨_, signWire_lt s r a 0⟩).trans (hSigns r a profile hr).1,
        (hRowBank ⟨_, signWire_lt s r a 1⟩).trans (hSigns r a profile hr).2⟩
    · intro a d hd
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((indexedDerivativeTest_degree p D hp a).trans_lt (Nat.lt_of_succ_le hd))
  exact qeDNFOutputSchedule_eval B s input polynomials rows hBanks

/-- The entire final port shares the uniform directories of its derivative,
signed magnitude and output routing stages. -/
theorem qeFreeOutputPort_directory {source : List Bool → LayerSchedule} (hs : LayerDirectory source)
    {q polys degree rows factor inputWidth : List Bool → ℕ} (hq : UnaryFn q)
    (hm : DirectoryNat polys) (hd : DirectoryNat degree) (hr : DirectoryNat rows)
    (hf : DirectoryNat factor) (hi : DirectoryNat inputWidth)
    {base retain : List Bool → ℕ → AddressedGate}
    (hb : DirectoryRouter fun x _ j => base x j)
    (ht : DirectoryRouter fun x _ j => retain x j) :
    LayerDirectory (fun x => qeFreeOutputPort (source x) (q x) (polys x) (degree x) (rows x)
      (factor x) (inputWidth x) (base x) (retain x)) := by
  let s := fun x => qeFreeOutputShape (q x) (polys x) (degree x) (rows x) (factor x) (inputWidth x)
  let orders := hd.add (DirectoryNat.constant 1)
  let N := DirectoryNat.twoPow hq
  let d : QEDNFShapeDirectory s := ⟨hr, hm.mul orders, orders, N, hf, hi⟩
  let D := qeFreeDerivativeBank_directory hs hq hm hd d.rowLength hb ht
  have hRows : DirectoryRouter (fun x _ wire => AddressedGate.copy
      ((qeFreeDerivativeFamily (q x) (polys x) (degree x)).width + wire)) := by
    let scalar := parallelDerivativeDirectory hq (DirectoryNat.constant 0)
    let F := (hm.mul orders).mul scalar.width
    intro packet _ wire hp _ hw
    exact .copy ((F.comp hp).add hw)
  exact qeDNFOutputSchedule_directory
    (qeCoefficientBankSchedule_directory D hq d (qeDerivativeCoefficientGate_directory hq
      d) hRows) d

end RelativizedClasses
