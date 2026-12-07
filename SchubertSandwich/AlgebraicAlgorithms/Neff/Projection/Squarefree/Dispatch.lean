import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Fixed
import SchubertSandwich.AlgebraicAlgorithms.Algebra.PairDegreeMasks
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.MaskedBankGather
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity

/-! # Select the Cramer numerator by the signed integer degrees -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Join the separate degree masks into a flattened selector. -/
abbrev squarefreeDegreePairMask (q : ℕ) : LayerSchedule :=
  (pairDegreeMaskSchedule q).routeInto (bitSource (2 ^ (q + q))) (gcdMask q)
where
  /-- The conjunction of the two degree-mask bits at the decoded address. -/
  gcdMask q w := AddressedGate.conj (w / 2 ^ q) ((parallelDegreeMask q).width + w % 2 ^ q)

/-- The mask has exactly one true entry under the signed leading-coefficient bounds. -/
theorem squarefreeDegreePairMask_eval {q : ℕ} {p r : ℤ[X]}
    (hp : p ≠ 0) (hr : r ≠ 0) (ha : p.natDegree < 2 ^ q) (hb : r.natDegree < 2 ^ q)
    (hf : signedWordFits (2 ^ q) p.leadingCoeff) (hg : signedWordFits (2 ^ q) r.leadingCoeff)
    (j : Fin (2 ^ (q + q))) :
    (squarefreeDegreePairMask q).circuit.eval (remainderPairBits p r) j =
      decide (j.val = p.natDegree * 2 ^ q + r.natDegree) := by
  let D := pairDegreeMaskSchedule q
  let T := bitSource (2 ^ (q + q))
  let input := remainderPairBits (q := q) p r
  let j' : Fin (2 ^ q * 2 ^ q) := j.cast (pow_add 2 q q)
  obtain ⟨a, b, he⟩ := exists_block_address j'
  have ej : j.val = a.val * 2 ^ q + b.val := he
  have ed : j.val / 2 ^ q = a.val := ej ▸ block_address_div a b
  have em : j.val % 2 ^ q = b.val := ej ▸ block_address_mod a b
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change T.contents _ 0 j.val = _
  rw [bitSource_contents, squarefreeDegreePairMask.gcdMask, AddressedGate.eval, ed, em]
  have left := pairDegreeMaskSchedule_run p r (0 : Fin 2) a
  have right := pairDegreeMaskSchedule_run p r (1 : Fin 2) b
  change D.contents input D.depth (0 * (parallelDegreeMask q).width + a.val) =
    (parallelDegreeMask q).circuit.eval (polynomialPrefixBits (p.map (Int.castRingHom (Word
      q)))) a at left
  change D.contents input D.depth (1 * (parallelDegreeMask q).width + b.val) =
    (parallelDegreeMask q).circuit.eval (polynomialPrefixBits (r.map (Int.castRingHom (Word
      q)))) b at right
  rw [zero_mul, zero_add] at left
  rw [one_mul] at right
  change (D.contents input D.depth a.val && D.contents input D.depth ((parallelDegreeMask
    q).width + b.val)) = _
  rw [left, right, parallelIntegerDegreeMask_eval hp hf ha, parallelIntegerDegreeMask_eval hr hg hb]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  let x : Fin (2 ^ q) := ⟨p.natDegree, ha⟩
  let y : Fin (2 ^ q) := ⟨r.natDegree, hb⟩
  refine ⟨fun h => ej.trans (by rw [h.1, h.2]), ?_⟩
  intro h
  exact ⟨ed.symm.trans (h ▸ block_address_div x y), em.symm.trans (h ▸ block_address_mod x y)⟩

private theorem squarefreeDegreePairMaskDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => squarefreeDegreePairMask (q x)) := by
  let D := parallelDegreeMaskDirectory hq
  apply (pairDegreeMaskDirectory hq).routeInto (LayerDirectory.source (DirectoryNat.twoPow
    (hq.add hq)))
  intro shape layer wire hf _ hw
  let n := DirectoryNat.twoPow (hq.comp hf)
  exact .conj (hw.div n) ((D.width.comp hf).add (hw.mod n))

/-- The degree pair determines one fixed-geometry quotient arm. -/
abbrev squarefreeQuotientDegreeArm (q size j : ℕ) : LayerSchedule :=
  squarefreeFixedQuotientSchedule q size (j / 2 ^ q) (j % 2 ^ q)

/-- All possible degree pairs run on the same two polynomial operands. -/
abbrev squarefreeQuotientDegreeBank (q size : ℕ) : LayerSchedule :=
  broadcastFamily (squarefreeQuotientDegreeArm q size) (2 ^ (q + q))

/-- Preserve both input polynomial prefixes while evaluating the independent quotient arms. -/
abbrev squarefreeQuotientInputFrame (q size : ℕ) : LayerSchedule :=
  let B := squarefreeQuotientDegreeBank q size
  let L := 2 * (2 ^ q * 2 ^ q)
  (bitSource L).routeInto (B.carryAlong L) (B.carryRoute AddressedGate.copy AddressedGate.copy)

/-- Put the one-hot mask ahead of the independently computed quotient arms. -/
abbrev squarefreeQuotientDispatchFrame (q size : ℕ) : LayerSchedule :=
  let B := squarefreeQuotientDegreeBank q size
  let M := squarefreeDegreePairMask q
  (squarefreeQuotientInputFrame q size).routeInto (M.carryAlong B.width)
    (M.carryRoute (fun w => .copy (B.width + w)) AddressedGate.copy)

/-- Select the exact numerator and keep its natural coefficient-major stride. -/
abbrev squarefreeQuotientSchedule (q size : ℕ) : LayerSchedule :=
  let M := squarefreeDegreePairMask q
  (squarefreeQuotientDispatchFrame q size).routeInto
    (maskedBankSchedule (q + q) (2 ^ q * 2 ^ q))
    (maskedBankGatherRoute (q + q) id
      (fun j b => M.width + (j * (squarefreeQuotientDegreeArm q size 0).width + b)))

private theorem squarefreeQuotientDispatchFrame_read {q size : ℕ}
    (input : Fin (2 * (2 ^ q * 2 ^ q)) → Bool) :
    let B := squarefreeQuotientDegreeBank q size
    let M := squarefreeDegreePairMask q
    let D := squarefreeQuotientDispatchFrame q size
    (∀ t : Fin (2 ^ (q + q)), D.contents input D.depth t.val = M.circuit.eval input t) ∧
    (∀ w : Fin B.width, D.contents input D.depth (M.width + w.val) = B.contents input B.depth
      w.val) := by
  intro B M D
  let n := 2 ^ q
  let L := 2 * (n*n)
  let X := bitSource L
  let F := squarefreeQuotientInputFrame q size
  have hF := X.routeCarryAlong_contents B L AddressedGate.copy AddressedGate.copy input
  change F.contents input F.depth = _ at hF
  have load : (fun t : Fin L => (AddressedGate.copy t.val).eval (X.contents input 0)) = input :=
    funext (bitSource_contents input)
  rw [load] at hF
  have hD := F.routeCarryAlong_contents M B.width (fun w => .copy (B.width + w)) AddressedGate.copy
    input
  change D.contents input D.depth = _ at hD
  have hM : (fun t : Fin L => (AddressedGate.copy (B.width + t.val)).eval (F.contents input
    F.depth)) = input :=
    funext fun t => congrFun hF (B.width + t.val) |>.trans (B.carryAlong_retained _ _ le_rfl t)
  rw [hM] at hD
  constructor
  · intro t
    rw [hD, M.carryAlong_core _ _ (t.isLt.trans_le M.resultCount_le), ← M.eval_eq_contents input t]
  · intro w
    rw [hD, M.carryAlong_retained _ _ le_rfl w]
    change F.contents input F.depth w.val = _
    rw [hF, B.carryAlong_core _ _ w.isLt]

private theorem squarefreeQuotientDegreeBank_read {q size : ℕ}
    (input : Fin (2 * (2 ^ q * 2 ^ q)) → Bool) (j : Fin (2 ^ (q + q))) (k : Fin (2 ^ q * 2 ^ q)) :
    let C := squarefreeQuotientDegreeArm q size
    let B := squarefreeQuotientDegreeBank q size
    B.contents input B.depth (j.val * (C 0).width + k.val) =
      (C j.val).circuit.eval input k := by
  intro C B
  let z := k.castLE (C 0).resultCount_le
  have hL (i : Fin (2 ^ (q + q))) : (C i.val).literalCount = (C 0).literalCount :=
    (squarefreeFixedQuotient_literals q size _ _).trans (squarefreeFixedQuotient_literals q
      size _ _).symm
  have hW (i : Fin (2 ^ (q + q))) : (C i.val).width = (C 0).width :=
    (squarefreeFixedQuotient_width q size _ _).trans (squarefreeFixedQuotient_width q size _ _).symm
  have hD (i : Fin (2 ^ (q + q))) : (C i.val).depth = (C 0).depth :=
    (squarefreeFixedQuotient_depth q size _ _).trans (squarefreeFixedQuotient_depth q size _ _).symm
  have run := broadcastFamily_contents (family := C) (blocks := 2 ^ (q + q)) hL hW hD input j z
  have hargs : input ∘ Fin.cast (hL j) = input := by funext i; rfl
  rw [hargs, ← hD j] at run
  exact run.trans ((C j.val).eval_eq_contents input k).symm
/-- Degree dispatch returns the raw quotient even when the returned determinant scale is signed. -/
theorem squarefreeQuotientSchedule_eval {q size : ℕ} {p r : ℤ[X]}
    (hp : p ≠ 0) (hr : r ≠ 0) (hpd : p.natDegree + 1 ≤ size) (hrd : r.natDegree ≤ p.natDegree)
    (hsize : size + 1 ≤ 2 ^ q) (hf : signedWordFits (2 ^ q) p.leadingCoeff)
    (hg : signedWordFits (2 ^ q) r.leadingCoeff) (i bit : Fin (2 ^ q)) :
    (squarefreeQuotientSchedule q size).circuit.eval
      (remainderPairBits p r) (polynomialPrefixAddress i bit) =
      modularBit ((symbolicSturmQuotient p r p.natDegree r.natDegree).coeff i.val : Word q)
        bit := by
  let n := 2 ^ q
  let B := squarefreeQuotientDegreeBank q size
  let M := squarefreeDegreePairMask q
  let D := squarefreeQuotientDispatchFrame q size
  let C := squarefreeQuotientDegreeArm q size
  let input := remainderPairBits (q := q) p r
  have ha : p.natDegree < n := by change size + 1 ≤ n at hsize; omega
  have hb : r.natDegree < n := hrd.trans_lt ha
  let a : Fin n := ⟨p.natDegree, ha⟩
  let b : Fin n := ⟨r.natDegree, hb⟩
  let j : Fin (2 ^ (q + q)) := ⟨a.val * n + b.val, (pow_add 2 q q).symm ▸ block_address_lt a b⟩
  let k := polynomialPrefixAddress i bit
  obtain ⟨hmask, hkeep⟩ := squarefreeQuotientDispatchFrame_read (size := size) input
  have hM (t : Fin (2 ^ (q + q))) :
      D.contents input D.depth t.val = true ↔ t = j := by
    rw [hmask, squarefreeDegreePairMask_eval hp hr ha hb hf hg, decide_eq_true_eq]
    change t.val = j.val ↔ t = j
    exact Fin.ext_iff.symm
  have read := maskedBankGather_single (source := D) input id
    (fun t w => M.width + (t * (C 0).width + w)) j hM k
  change (squarefreeQuotientSchedule q size).contents input (squarefreeQuotientSchedule q
    size).depth k.val =
    D.contents input D.depth (M.width + (j.val * (C 0).width + k.val)) at read
  let z := k.castLE (C 0).resultCount_le
  let w : Fin B.width := ⟨j.val * (C 0).width + z.val, (block_address_lt j z).trans_le
    (le_max_right _ _)⟩
  have keep := hkeep w
  have bank := squarefreeQuotientDegreeBank_read (size := size) input j k
  rw [LayerSchedule.eval_eq_contents]
  refine read.trans (keep.trans (bank.trans ?_))
  have hd : j.val / n = p.natDegree := block_address_div a b
  have hm : j.val % n = r.natDegree := block_address_mod a b
  change (squarefreeFixedQuotientSchedule q size (j.val / n) (j.val % n)).circuit.eval input k = _
  rw [hd, hm]
  exact squarefreeFixedQuotientSchedule_eval p r hpd hrd hsize i bit

/-- The dispatched schedule has a compact directory of selectors and determinant arms. -/
theorem squarefreeQuotientDirectory {q size : List Bool → ℕ} (hq : UnaryFn q)
    (hs : DirectoryNat size) : LayerDirectory (fun x => squarefreeQuotientSchedule (q x)
      (size x)) := by
  let n := DirectoryNat.twoPow hq
  let n2 := DirectoryNat.twoPow (hq.add hq)
  let z := DirectoryNat.constant 0
  let C := squarefreeFixedQuotientDirectory hq hs (z.div n) (z.mod n)
  have B : LayerDirectory (fun x => squarefreeQuotientDegreeBank (q x) (size x)) := by
    apply broadcastFamilyDirectory (family := fun x i => squarefreeQuotientDegreeArm (q x)
      (size x) i) n2 C
    intro shape block layer wire hf hb hl hw
    let N := n.comp hf
    exact (squarefreeFixedQuotientDirectory (hq.comp hf) (hs.comp hf) (hb.div N) (hb.mod N)).router
      id_mem_FP hl hw
  let L := (DirectoryNat.constant 2).mul (n.mul n)
  let M := squarefreeDegreePairMaskDirectory hq
  have F : LayerDirectory (fun x => squarefreeQuotientInputFrame (q x) (size x)) := by
    apply (LayerDirectory.source L).routeCarryAlong B L
    · intro shape layer wire hf hl hw
      exact .copy hw
    · intro shape layer wire hf hl hw
      exact .copy hw
  have D : LayerDirectory (fun x => squarefreeQuotientDispatchFrame (q x) (size x)) := by
    apply F.routeCarryAlong M B.width
    · intro shape layer wire hf hl hw
      exact .copy ((B.width.comp hf).add hw)
    · intro shape layer wire hf hl hw
      exact .copy hw
  apply maskedBankGatherDirectory D (hq.add hq) (n.mul n)
  · intro shape slot hf hj
    exact hj
  · intro shape slot bit hf hj hb
    exact (M.width.comp hf).add ((hj.mul (C.width.comp hf)).add hb)

end RelativizedClasses
