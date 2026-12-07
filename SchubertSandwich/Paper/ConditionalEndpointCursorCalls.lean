import SchubertSandwich.Paper.ConditionalEndpointEliminationCall
import SchubertSandwich.Paper.ConditionalDecoder.RecordDegreeWords

/-! # Starting the output presence and coefficient scans -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses

private abbrev cursorContext (x : List Bool) := pairFst (pairFst x)
private abbrev cursorFields (x : List Bool) := pairSnd (pairFst x)
private abbrev cursorFactor (x : List Bool) := Nat.fromBitsLE (pairFst (cursorFields x))
private abbrev cursorWidth (x : List Bool) := Nat.fromBitsLE (pairFst (pairSnd (cursorFields x)))

private theorem cursorFields_mem_FP : cursorFields ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
private theorem cursorFactor_directory : DirectoryNat cursorFactor :=
  .read (mem_FP_comp cursorFields_mem_FP pairFst_mem_FP)
private theorem cursorWidth_directory : DirectoryNat cursorWidth :=
  .read (mem_FP_comp (mem_FP_comp cursorFields_mem_FP pairSnd_mem_FP) pairFst_mem_FP)

/-- Translate a linear cursor to the padded row and column and read its presence tag. -/
def endpointPresenceCall {k : ℕ} (machine : TM k) (b : Polynomial ℕ)
    (allow : List Bool → ℕ) (x : List Bool) : List Bool :=
  let t := Nat.fromBitsLE (pairSnd x)
  let F := cursorFactor x
  let W := cursorWidth x
  let address := endpointAtomPresenceAddress F W (t / F) (t % F)
  endpointQEPhase machine b allow (pair (cursorContext x) address.bits)

/-- A presence-tag lookup needs quotient and remainder on two compact indices. -/
theorem endpointPresenceCall_mem_FP {k : ℕ} (machine : TM k) (b : Polynomial ℕ)
    {allow : List Bool → ℕ} (space : UnaryFn allow) : endpointPresenceCall machine b allow ∈ FP :=
      by
  let t := DirectoryNat.read pairSnd_mem_FP
  let F := cursorFactor_directory
  let W := cursorWidth_directory
  let address := endpointAtomPresenceAddress_directory F W (t.div F) (t.mod F)
  have context : cursorContext ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  exact mem_FP_comp (g := endpointQEPhase machine b allow) (mem_FP_pair context address)
    (endpointQEPhase_mem_FP machine b space)

/-- Once the location is known, the degree cursor starts at the padded degree bound. -/
def endpointStartDegreeScan (x : List Bool) : List Bool :=
  let factor := cursorFactor x
  let width := cursorWidth x
  let coefficient := pair (cursorContext x) (pair factor.bits (pair width.bits (pairSnd x)))
  let remaining := pairSnd (pairSnd (cursorFields x))
  degreeScanFrame 0 factor ((width + 1) * factor) 0 (pair coefficient remaining) false

/-- Entering the degree scan makes one compact record with the chosen coefficient context. -/
theorem endpointStartDegreeScan_mem_FP : endpointStartDegreeScan ∈ FP := by
  let F := cursorFactor_directory
  let W := cursorWidth_directory
  let count := (W.add (.constant 1)).mul F
  have context : cursorContext ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have left := mem_FP_pair context (mem_FP_pair F (mem_FP_pair W pairSnd_mem_FP))
  have right := mem_FP_comp (mem_FP_comp cursorFields_mem_FP pairSnd_mem_FP) pairSnd_mem_FP
  have data := mem_FP_pair left right
  have body := Cobham.appendFn_mem_FP (constFn_mem_FP [false, false])
    (mem_FP_pair data (mem_FP_pair F (mem_FP_pair count (constFn_mem_FP []))))
  exact phasedRecordFrame_mem_FP true true (R := fun _ => 0) (constFn_mem_FP []) body

/-- Read a coefficient from the chosen padded position while retaining the root parameters
in the degree scan's saved metadata. -/
def endpointScanDegreeCall {k : ℕ} (machine : TM k) (b : Polynomial ℕ)
    (allow : List Bool → ℕ) (x : List Bool) : List Bool :=
  endpointDegreeCoefficientCall machine b allow (pair (pairFst (pairFst x)) (pairSnd x))

/-- The presence and degree scans share the same elimination reader. -/
theorem endpointScanDegreeCall_mem_FP {k : ℕ} (machine : TM k) (b : Polynomial ℕ)
    {allow : List Bool → ℕ} (space : UnaryFn allow) : endpointScanDegreeCall machine b allow ∈ FP :=
  mem_FP_comp (g := endpointDegreeCoefficientCall machine b allow)
    (mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP)
    (endpointDegreeCoefficientCall_mem_FP machine b space)

/-- A canonical presence request uses the padded row and column of its cursor. -/
theorem endpointPresenceCall_spec {k : ℕ} (machine : TM k) (b : Polynomial ℕ)
    (allow : List Bool → ℕ) (context fields : List Bool) (factor width cursor : ℕ) :
    let metadata := pair context (pair factor.bits (pair width.bits fields))
    endpointPresenceCall machine b allow (pair metadata cursor.bits) =
      endpointQEPhase machine b allow (pair context
        (endpointAtomPresenceAddress factor width (cursor / factor) (cursor % factor)).bits) := by
  simp only [endpointPresenceCall, cursorContext, cursorFactor, cursorWidth, cursorFields,
    pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits]

/-- The degree scan starts at the advertised bound and saves the selected coefficient address. -/
theorem endpointStartDegreeScan_spec (context fields : List Bool) (factor width cursor : ℕ) :
    let metadata := pair context (pair factor.bits (pair width.bits fields))
    let coefficient := pair context (pair factor.bits (pair width.bits cursor.bits))
    endpointStartDegreeScan (pair metadata cursor.bits) =
      degreeScanFrame 0 factor ((width + 1) * factor) 0 (pair coefficient fields) false := by
  simp only [endpointStartDegreeScan, cursorContext, cursorFactor, cursorWidth, cursorFields,
    pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits]

end Sandwich
