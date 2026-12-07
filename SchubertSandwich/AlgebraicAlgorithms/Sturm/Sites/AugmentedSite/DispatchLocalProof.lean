import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchLayout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadCapacity
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadLocalChoice

/-! # Exact leading-test readback for the terminal augmented Sturm site -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev D (vars : ℕ) := mvTotalDegreeMeasure (Fin vars) ℤ
private noncomputable abbrev M (vars : ℕ) := intMagnitudeMeasure.mvCoefficients (Fin vars)

private theorem sturmSiteDispatch_read_worker (S C : LayerSchedule) (q count ec width : ℕ)
    (site : SturmSiteFields) (rows : Fin 7 → SturmRowPrefixLayout) (kind : ℕ)
    (hWorker : sturmSiteDispatchWorker S q count ec width site rows kind = C)
    (hCount : C.literalCount = S.literalCount)
    (input : Fin S.literalCount → Bool) (wire : ℕ) :
    let T := sturmSiteDispatchSchedule S q count ec width site rows kind
    T.contents input T.depth wire = C.contents (fun i => input (i.cast hCount)) C.depth wire := by
  intro T
  let A := sturmSiteDispatchWorker S q count ec width site rows kind
  have hA := sturmSiteDispatchWorker_literalCount S q count ec width site rows kind
  exact (LayerSchedule.withInputCount_contents_congr A C hWorker S.literalCount hA hCount
    input wire).trans
    (LayerSchedule.withInputCount_contents C S.literalCount hCount input C.depth wire)

private theorem sturmSiteDispatchLocal_read (S : LayerSchedule) (q count ec width : ℕ)
    (F : SturmSiteFields) (rows : Fin 7 → SturmRowPrefixLayout)
    (input : Fin S.literalCount → Bool) (wire : ℕ) :
    let T := sturmSiteDispatchSchedule S q count ec width F rows 12
    let C := sturmSiteLocalSchedule S q count ec width F.armLeft F.armRight F.firstPosition
      F.secondPosition F.thirdPosition (rows 4) (rows 6)
    T.contents input T.depth wire = C.contents input C.depth wire := by
  intro T C
  exact sturmSiteDispatch_read_worker S C q count ec width F rows 12 rfl rfl input wire

private theorem sturmSiteDispatchLocalTransport (S : LayerSchedule) (q count ec width : ℕ)
    (F : SturmSiteFields) (rows : Fin 7 → SturmRowPrefixLayout)
    (input : Fin S.literalCount → Bool) (wire : ℕ) (value : Bool)
    (h : let C := sturmSiteLocalSchedule S q count ec width F.armLeft F.armRight F.firstPosition
          F.secondPosition F.thirdPosition (rows 4) (rows 6)
      C.contents input C.depth wire = value) :
    let T := sturmSiteDispatchSchedule S q count ec width F rows 12
    T.contents input T.depth wire = value :=
  (sturmSiteDispatchLocal_read S q count ec width F rows input wire).trans h

/-- The local branch computes the addressed leading test on two given symbolic rows. -/
theorem sturmSiteDispatchLocalPacked {S : LayerSchedule} {q vars base cap B W slack : ℕ}
    {p r : SymbolicSturmRow (Coeff vars)}
    (h : SturmColumnPrecisionBounds q base vars cap B W slack)
    (hp : SturmRowBounds.InColumn (D vars) (M vars) p cap B W)
    (hr : SturmRowBounds.InColumn (D vars) (M vars) r cap B W)
    (tags : SymbolicSturmRow.TarskiTags) (m n u v w : Fin cap) (secondZero : Bool)
    (hNorm : ∀ j : Fin cap, SturmRowBounds.InColumn (D vars) (M vars)
      (p.normalizedAt r m.val n.val j.val) cap B W)
    (rows : Fin 7 → SturmRowPrefixLayout) (input : Fin S.literalCount → Bool)
    (ha : (rows 4).Reads q base (sturmColumnPrefixCount cap) (S.contents input S.depth) p)
    (hb : (rows 6).Reads q base (sturmColumnPrefixCount cap) (S.contents input S.depth) r)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let count := sturmColumnPrefixCount cap
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec (sturmColumnSampleBits vars cap W base)
    let F : SturmSiteFields := ⟨tags, m.val, n.val, u.val, v.val, w.val, secondZero⟩
    let T := sturmSiteDispatchSchedule S q count ec width F rows 12
    T.contents input T.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (sturmLocalDegreeTest p r m.val n.val u.val
        v.val w.val)) bit := by
  intro count ec width F T
  have hLocal := sturmSiteLocalSchedule_columnPrefix (S := S) (a := rows 4) (b := rows 6)
    h hp hr m n u v w hNorm input ha hb bit
  dsimp only at hLocal
  apply sturmSiteDispatchLocalTransport S q count ec width F rows input bit.val
  dsimp only [F, count, ec, width]
  exact hLocal

end RelativizedClasses
