import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.GuardedCompactTarskiDimensions

/-! # Contiguous words for a parallel bank of guarded sparse queries -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- Run one guarded query on a copy of the shared source using the column addresses for that
query. -/
abbrev sturmGuardedCompactTarskiWorker (S : LayerSchedule) (e q base : ℕ)
    (columnStart : ℕ → ℕ) (columns : ℕ → ℕ → ℕ → SturmEndpointColumns) (query : ℕ)
      : LayerSchedule :=
  sturmGuardedCompactTarskiQuery (bitSource S.width) e q base (columnStart query) (columns query)

/-- Allocate one guarded query workspace for each of the `2^t` queries and copy in their shared
source. -/
abbrev sturmGuardedCompactTarskiWorkspaces (S : LayerSchedule) (e q t base : ℕ)
    (columnStart : ℕ → ℕ) (columns : ℕ → ℕ → ℕ → SturmEndpointColumns) : LayerSchedule :=
  sturmSharedInputBank S (2 ^ t) (sturmGuardedCompactTarskiWorker S e q base columnStart columns)

/-- Copy an output bit from the beginning of the corresponding circuit workspace, using `width` as
the workspace stride. -/
def sturmGuardedCompactTarskiBankRoute (q width wire : ℕ) : AddressedGate :=
  .copy (wire / 2 ^ q * width + wire % 2 ^ q)

/-- Run the guarded queries in parallel and gather their results into contiguous `2^q`-bit words. -/
def sturmGuardedCompactTarskiWordBank (S : LayerSchedule) (e q t base : ℕ)
    (columnStart : ℕ → ℕ) (columns : ℕ → ℕ → ℕ → SturmEndpointColumns) : LayerSchedule :=
  let width := (sturmGuardedCompactTarskiWorker S e q base columnStart columns 0).width
  (sturmGuardedCompactTarskiWorkspaces S e q t base columnStart columns).routeInto
    (bitSource (2 ^ t * 2 ^ q)) (sturmGuardedCompactTarskiBankRoute q width)

/-- At `query * 2^q + bit`, read that circuit's output on the source's final registers. -/
theorem sturmGuardedCompactTarskiWordBank_read (S : LayerSchedule) (e q t base : ℕ)
    (columnStart : ℕ → ℕ) (columns : ℕ → ℕ → ℕ → SturmEndpointColumns)
    (input : Fin S.literalCount → Bool) (query : Fin (2 ^ t)) (bit : Fin (2 ^ q)) :
    let T := sturmGuardedCompactTarskiWordBank S e q t base columnStart columns
    T.contents input T.depth (query.val * 2 ^ q + bit.val) =
      (sturmGuardedCompactTarskiWorker S e q base columnStart columns query.val).circuit.eval
        (fun j => S.contents input S.depth j.val) bit := by
  intro T
  let worker := sturmGuardedCompactTarskiWorker S e q base columnStart columns
  let B := sturmGuardedCompactTarskiWorkspaces S e q t base columnStart columns
  let i : Fin (2 ^ t * 2 ^ q) := ⟨query.val * 2 ^ q + bit.val, block_address_lt query bit⟩
  have hRoute := LayerSchedule.routeInto_contents B (bitSource (2 ^ t * 2 ^ q))
    (sturmGuardedCompactTarskiBankRoute q (worker 0).width) input
  refine (congrFun hRoute i.val).trans ((bitSource_contents _ i).trans ?_)
  have hd : i.val / 2 ^ q = query.val := block_address_div query bit
  have hm : i.val % 2 ^ q = bit.val := block_address_mod query bit
  rw [sturmGuardedCompactTarskiBankRoute, hd, hm, AddressedGate.eval]
  have hDims (j : Fin (2 ^ t)) : (worker j.val).width = (worker 0).width ∧ (worker j.val).depth =
    (worker 0).depth :=
    guardedCompactTarskiQuery_dimensions (bitSource S.width) e q base base (columnStart j.val)
      (columnStart 0) (columns j.val) (columns 0)
  exact sturmSharedInputBank_read S worker (fun _ => rfl) (fun j => (hDims j).1) (fun j =>
    (hDims j).2)
    input query bit

/-- The bank has a polynomial-time directory from the indexed column starts and endpoint column
directories. -/
theorem guardedTarskiWordBankDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {e q t base : List Bool → ℕ} (he : UnaryFn e) (hq : UnaryFn q) (ht : UnaryFn t)
      (hb : DirectoryNat base)
    {columnStart : List Bool → ℕ → ℕ} (hStart : SturmBitAddress columnStart)
    {columns : List Bool → ℕ → ℕ → ℕ → SturmEndpointColumns}
    (hCols : ∀ {shape : List Bool → List Bool} {query : List Bool → ℕ},
      shape ∈ FP → DirectoryNat query → SturmIndexedQueryColumns (fun x => columns (shape x)
        (query x))) :
    LayerDirectory (fun x => sturmGuardedCompactTarskiWordBank (S x) (e x) (q x) (t x) (base x)
      (columnStart x) (columns x)) := by
  let worker := fun x j => sturmGuardedCompactTarskiWorker (S x) (e x) (q x) (base x) (columnStart
    x) (columns x) j
  have hWorker {shape : List Bool → List Bool} {query : List Bool → ℕ}
      (hs : shape ∈ FP) (hj : DirectoryNat query) : LayerDirectory (fun x => worker (shape x)
        (query x)) :=
    sturmGuardedCompactTarskiQueryDirectory (LayerDirectory.source (hS.width.comp hs))
      (he.comp hs) (hq.comp hs) (hb.comp hs) (hStart hs hj) (hCols hs hj)
  let hZero := hWorker id_mem_FP (DirectoryNat.constant 0)
  let W := sturmSharedInputBankDirectory (worker := worker) hS (DirectoryNat.twoPow ht) hZero
      (fun hs hj => hWorker hs hj)
  let bits := DirectoryNat.twoPow hq
  refine W.routeInto (LayerDirectory.source ((DirectoryNat.twoPow ht).mul bits)) ?_
  intro shape layer wire hs _ hw
  let size := bits.comp hs
  exact .copy (((hw.div size).mul (hZero.width.comp hs)).add (hw.mod size))

/-- Each query block stores its guarded determinant Tarski word, with all bits false when its
parameter polynomial specializes to zero. -/
theorem guardedTarskiWordBank_reads {R : Type*} [CommRing R] (f : R →+* ℝ)
    (p g : Polynomial R) (S : LayerSchedule) {e q t : ℕ} (base : ℕ)
    (columnStart : ℕ → ℕ) (columns : ℕ → ℕ → ℕ → SturmEndpointColumns)
    (input : Fin S.literalCount → Bool) (query : Fin (2 ^ t)) (bit : Fin (2 ^ q))
    (hFit : p.map f ≠ 0 → (SymbolicSturmRow.tarskiTags (p.map f) (g.map f)).Fits (2 ^ e))
    (hSign : ∀ site : SturmProjectionSite (2 ^ e), SturmProjectionSignAt (S.contents input
      S.depth) base
      (columnStart query.val + ((sturmProjectionSiteOrdinal (2 ^ e)).index site).val)
      (SignType.sign (f (sturmProjectionColumn p g site))))
    (hEndpoint : ∀ hp : p.map f ≠ 0,
      let a := SymbolicSturmRow.ofPolynomial p
      let b := SymbolicSturmRow.ofPolynomial g
      let tags := SymbolicSturmRow.tarskiTags (p.map f) (g.map f)
      let left := a.tarskiFirst b tags
      let right := a.tarskiSecond b tags
      let key := sturmPreprocessKeyOfTags (p.map f) (g.map f) (hFit hp)
      ((left.specialize f).natDegree < 2 ^ e ∧ (right.specialize f).natDegree < 2 ^ e) ∧
        ∀ arm : Fin (2 ^ (e + e)), SturmEndpointSignReads f left right (arm.val / 2 ^ e)
          (arm.val % 2 ^ e)
          (2 ^ e) (columns query.val (sturmPreprocessKeyAddress key).val arm.val) (S.contents input
            S.depth) base) :
    let T := sturmGuardedCompactTarskiWordBank S e q t base columnStart columns
    T.contents input T.depth (query.val * 2 ^ q + bit.val) =
      if p.map f ≠ 0 then modularBit (determinantRealQuery (p.map f) (g.map f) : ZMod (2 ^
        (2 ^ q))) bit
      else false := by
  intro T
  let V := bitSource S.width
  let args : Fin V.literalCount → Bool := fun j => S.contents input S.depth j.val
  have hOld : V.contents args V.depth = S.contents input S.depth := sturmCopySource_contents S input
  refine (sturmGuardedCompactTarskiWordBank_read S e q t base columnStart columns input query
    bit).trans ?_
  apply sturmGuardedCompactTarskiQuery_eval f p g V base (columnStart query.val) (columns
    query.val) args bit hFit
  · rw [hOld]
    exact hSign
  · intro hp
    dsimp only
    rw [hOld]
    exact hEndpoint hp

/-- The bank adds two routing layers and one circuit depth to the source depth. -/
theorem sturmGuardedCompactTarskiWordBank_depth (S : LayerSchedule) (e q t base : ℕ)
    (columnStart : ℕ → ℕ) (columns : ℕ → ℕ → ℕ → SturmEndpointColumns) :
    let W := sturmGuardedCompactTarskiWorker S e q base columnStart columns 0
    (sturmGuardedCompactTarskiWordBank S e q t base columnStart columns).depth = S.depth +
      W.depth + 2 := by
  intro W
  change S.depth + (1 + W.depth) + (1 + 0) = _
  omega

end RelativizedClasses
