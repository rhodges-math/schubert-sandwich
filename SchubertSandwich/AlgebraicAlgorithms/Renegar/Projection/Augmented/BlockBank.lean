import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.OriginalBank
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.SparseProjectionWorker
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchCount

/-! # Place the original and sparse columns in the augmented state's order -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The unchanged connected-component columns precede the additional sparse tests. -/
noncomputable def augmentedProjectionColumn (S : LayerSchedule)
    (q n b m d base scale size weight ordinal : ℕ) : LayerSchedule :=
  let left := (samplingProjectionOrdinal m n d).size
  if ordinal < left then originalProjectionWorker S q n b m d base scale size weight ordinal
  else sparseProjectionWorker S q n b m d base scale size weight (ordinal - left)

/-- An augmented projection column consumes exactly the source literals. -/
theorem augmentedProjectionColumn_literalCount (S : LayerSchedule)
    (q n b m d base scale size weight ordinal : ℕ) :
    (augmentedProjectionColumn S q n b m d base scale size weight ordinal).literalCount
      = S.literalCount := by
  dsimp only [augmentedProjectionColumn]
  split
  · exact originalProjectionWorker_literalCount _ _ _ _ _ _ _ _ _ _ _
  · exact sparseProjectionWorker_literalCount _ _ _ _ _ _ _ _ _ _ _

/-- Give both alternatives the input frame's standard literal type. -/
noncomputable abbrev augmentedProjectionColumnWorker (S : LayerSchedule)
    (q n b m d base scale size weight ordinal : ℕ) : LayerSchedule :=
  (augmentedProjectionColumn S q n b m d base scale size weight ordinal).withInputCount
    S.literalCount
    (augmentedProjectionColumn_literalCount S q n b m d base scale size weight ordinal)

/-- Every augmented projection circuit produces one packed polynomial prefix of length `2^q *
2^q`. -/
theorem augmentedColumnWorker_resultCount (S : LayerSchedule)
    (q n b m d base scale size weight ordinal : ℕ) :
    (augmentedProjectionColumnWorker S q n b m d base scale size weight ordinal).resultCount
      = 2 ^ q * 2 ^ q := by
  change (augmentedProjectionColumn S q n b m d base scale size weight ordinal).resultCount = _
  dsimp only [augmentedProjectionColumn]
  split
  · exact originalProjectionWorker_resultCount _ _ _ _ _ _ _ _ _ _ _
  · exact sturmSiteDispatchSchedule_resultCount _ _ _ _ _ _ _ _

/-- Each augmented projection circuit has a polynomial-time directory for a sufficiently large
moment width. -/
theorem augmentedColumnWorker_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q n b m d base scale size weight ordinal momentBits : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hb : UnaryFn b) (hm : DirectoryNat m) (hd : DirectoryNat d)
    (hBase : DirectoryNat base) (ht : UnaryFn scale) (hL : UnaryFn size) (hW : DirectoryNat weight)
    (hi : DirectoryNat ordinal) (ha : UnaryFn momentBits) (hMoment : ∀ x, 6 * m x + 3 ≤ 2 ^
      momentBits x) :
    LayerDirectory (fun x => augmentedProjectionColumnWorker (S x) (q x) (n x) (b x) (m x)
      (d x) (base x) (scale x) (size x) (weight x) (ordinal x)) := by
  let left := DirectoryNat.samplingProjectionOrdinal_size hm hn hd
  let A := originalProjectionWorker_directory hS hq hn hb hm hd hBase ht hL hW hi ha hMoment
  let B := sparseProjectionWorker_directory hS hq hn hb hm hd hBase ht hL hW (hi.sub left)
    ha hMoment
  have h := LayerDirectory.ite (hi.lt left) A B
  exact h.withInputCount (fun x => (S x).literalCount) (fun x =>
    augmentedProjectionColumn_literalCount (S x) (q x) (n x) (b x) (m x)
      (d x) (base x) (scale x) (size x) (weight x) (ordinal x))

/-- Pack the complete family at one depth so the next block can read it as its input. -/
noncomputable def augmentedBlockProjectionBank (S : LayerSchedule)
    (q n b m d base scale size weight workspace clock : ℕ) : LayerSchedule :=
  let count := (samplingProjectionOrdinal m n d).size + (sparseProjectionOrdinal m n d).size
  projectionPrefixBank S count (2 ^ q * 2 ^ q) workspace clock
    (augmentedProjectionColumnWorker (bitSource S.width) q n b m d base scale size weight)

/-- The combined bank of original and Sturm projection columns has a polynomial-time directory with
the reserved workspace and clock. -/
theorem augmentedBlockProjectionBank_directory {S : List Bool → LayerSchedule}
    (hS : LayerDirectory S)
    {q n b m d base scale size weight workspace clock momentBits : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hb : UnaryFn b) (hm : DirectoryNat m) (hd : DirectoryNat d)
    (hBase : DirectoryNat base) (ht : UnaryFn scale) (hL : UnaryFn size) (hW : DirectoryNat weight)
    (hWork : DirectoryNat workspace) (hClock : DirectoryNat clock)
    (ha : UnaryFn momentBits) (hMoment : ∀ x, 6 * m x + 3 ≤ 2 ^ momentBits x) :
    LayerDirectory (fun x => augmentedBlockProjectionBank (S x) (q x) (n x) (b x) (m x)
      (d x) (base x)
      (scale x) (size x) (weight x) (workspace x) (clock x)) := by
  let N := DirectoryNat.twoPow hq
  let count := (DirectoryNat.samplingProjectionOrdinal_size hm hn hd).add
    (DirectoryNat.sparseProjectionOrdinal_size hm hn hd)
  apply projectionPrefixBank_directory hS count (N.mul N) hWork hClock
  intro shape i hf hi
  exact augmentedColumnWorker_directory (LayerDirectory.source (hS.width.comp hf))
    (hq.comp hf) (hn.comp hf) (hb.comp hf) (hm.comp hf) (hd.comp hf) (hBase.comp hf)
    (ht.comp hf) (hL.comp hf) (hW.comp hf) hi (ha.comp hf) (fun x => hMoment (shape x))

end RelativizedClasses
