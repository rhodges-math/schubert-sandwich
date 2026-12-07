import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchLayout

/-! # Compact case selection for the thirteen site circuits -/

namespace RelativizedClasses

open Complexity

/-- The dispatcher needs only the selected degree and position fields. -/
structure SturmSiteFieldDirectory (site : List Bool → SturmSiteFields) : Prop where
  rootDegree : DirectoryNat (fun x => (site x).tags.rootDegree)
  derivativeDegree : DirectoryNat (fun x => (site x).tags.derivativeDegree)
  squarefreeDegree : DirectoryNat (fun x => (site x).tags.squarefreeDegree)
  testDegree : DirectoryNat (fun x => (site x).tags.testDegree)
  armLeft : DirectoryNat (fun x => (site x).armLeft)
  armRight : DirectoryNat (fun x => (site x).armRight)
  firstPosition : DirectoryNat (fun x => (site x).firstPosition)
  secondPosition : DirectoryNat (fun x => (site x).secondPosition)
  thirdPosition : DirectoryNat (fun x => (site x).thirdPosition)
  secondZero : FPPred (fun x => (site x).secondZero = true)

/-- The schedule that tests a single row coefficient has a polynomial-time directory. -/
theorem sturmSiteDirectSchedule_directory {S : List Bool → LayerSchedule}
    {q index : List Bool → ℕ} {row : List Bool → SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hi : DirectoryNat index)
    (hRow : SturmRowPrefixLayout.Directory row) :
    LayerDirectory (fun x => sturmSiteDirectSchedule (S x) (q x) (index x) (row x)) := by
  let N := DirectoryNat.twoPow hq
  let offset := hRow.numerator.add (hi.mul hRow.stride)
  apply hS.routeInto (LayerDirectory.source (N.mul N))
  intro shape layer wire hf _ hw
  exact .copy ((offset.comp hf).add hw)

private theorem sturmSiteDispatchDirectory_ite {s t : List Bool → LayerSchedule} {p : List
    Bool → Prop}
    [DecidablePred p] (hp : FPPred p) (hs : LayerDirectory s) (ht : LayerDirectory t) :
    LayerDirectory (fun x => if p x then s x else t x) := by
  have field (f : LayerSchedule → ℕ) (hS : DirectoryNat (fun x => f (s x)))
      (hT : DirectoryNat (fun x => f (t x))) : DirectoryNat (fun x => f (if p x then s x
        else t x)) :=
    mem_FP_of_eq (FPPred.ite_mem_FP hp hS hT) fun x => by by_cases h : p x <;> simp [h]
  refine ⟨field _ hs.literalCount ht.literalCount, field _ hs.resultCount ht.resultCount,
    field _ hs.depth ht.depth, field _ hs.width ht.width, ?_⟩
  intro shape layer wire hf hl hw
  exact (DirectoryGate.branch (hp.comp hf) (hs.router hf hl hw) (ht.router hf hl hw)).equal
    (fun x => by by_cases h : p (shape x) <;> simp [h])

private def sturmSiteScheduleSelect (kind : ℕ) (worker : ℕ → LayerSchedule) : ℕ → LayerSchedule
  | 0 => worker 0
  | n + 1 => if kind = n + 1 then worker (n + 1) else sturmSiteScheduleSelect kind worker n

private theorem sturmSiteScheduleSelect_eq (worker : ℕ → LayerSchedule) {kind limit : ℕ}
    (h : kind ≤ limit) : sturmSiteScheduleSelect kind worker limit = worker kind := by
  induction limit with
  | zero =>
    have hk : kind = 0 := by omega
    simp [hk, sturmSiteScheduleSelect]
  | succ limit ih =>
    by_cases hk : kind = limit + 1
    · subst kind
      simp [sturmSiteScheduleSelect]
    · rw [sturmSiteScheduleSelect, ite_eq_right hk]
      exact ih (by omega)

private theorem sturmSiteScheduleSelect_directory {kind : List Bool → ℕ}
    {worker : List Bool → ℕ → LayerSchedule} {limit : ℕ}
    (hk : DirectoryNat kind) (h : ∀ j ≤ limit, LayerDirectory (fun x => worker x j)) :
    LayerDirectory (fun x => sturmSiteScheduleSelect (kind x) (worker x) limit) := by
  induction limit with
  | zero => exact h 0 le_rfl
  | succ limit ih =>
    exact sturmSiteDispatchDirectory_ite (hk.eq (.constant (limit + 1))) (h (limit + 1) le_rfl)
      (ih (fun j hj => h j (hj.trans (Nat.le_succ _))))

private theorem sturmSiteDispatchWorker_first_directory
    {S : List Bool → LayerSchedule} {q count ec width : List Bool → ℕ}
    {site : List Bool → SturmSiteFields} {rows : List Bool → Fin 7 → SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hc : DirectoryNat count) (he : DirectoryNat ec)
    (hw : DirectoryNat width) (hs : SturmSiteFieldDirectory site)
    (hRows : ∀ i : Fin 7, SturmRowPrefixLayout.Directory (fun x => rows x i))
    (k : ℕ) (hk : k ≤ 4) :
    LayerDirectory (fun x => sturmSiteDispatchWorker (S x) (q x) (count x) (ec x) (width x)
      (site x) (rows x) k) := by
  have hT : FPPred (fun _ : List Bool => true = true) := FPPred.const _
  have direct (i : Fin 7) :
      LayerDirectory (fun x => sturmSiteDirectSchedule (S x) (q x) (site x).firstPosition
        (rows x i)) :=
    sturmSiteDirectSchedule_directory hS hq hs.firstPosition (hRows i)
  interval_cases k
  · exact direct 0
  · exact direct 1
  · exact direct 2
  · exact sturmSitePivotSchedule_directory hS hq hc he hw hs.rootDegree hs.derivativeDegree
      hs.firstPosition hT hs.secondZero (hRows 0) (hRows 1)
  · exact direct 3

private theorem sturmSiteDispatchWorker_middle_directory
    {S : List Bool → LayerSchedule} {q count ec width : List Bool → ℕ}
    {site : List Bool → SturmSiteFields} {rows : List Bool → Fin 7 → SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hc : DirectoryNat count) (he : DirectoryNat ec)
    (hw : DirectoryNat width) (hs : SturmSiteFieldDirectory site)
    (hRows : ∀ i : Fin 7, SturmRowPrefixLayout.Directory (fun x => rows x i))
    (k : ℕ) (hLo : 5 ≤ k) (hHi : k ≤ 9) :
    LayerDirectory (fun x => sturmSiteDispatchWorker (S x) (q x) (count x) (ec x) (width x)
      (site x) (rows x) k) := by
  have hT : FPPred (fun _ : List Bool => true = true) := FPPred.const _
  have hF : FPPred (fun _ : List Bool => false = true) := FPPred.const _
  have direct (i : Fin 7) :
      LayerDirectory (fun x => sturmSiteDirectSchedule (S x) (q x) (site x).firstPosition
        (rows x i)) :=
    sturmSiteDirectSchedule_directory hS hq hs.firstPosition (hRows i)
  interval_cases k
  · exact sturmSitePivotSchedule_directory hS hq hc he hw hs.squarefreeDegree hs.testDegree
      hs.firstPosition hT hs.secondZero (hRows 3) (hRows 2)
  · exact direct 4
  · exact direct 5
  · exact direct 6
  · exact sturmSitePivotSchedule_directory hS hq hc he hw hs.armLeft hs.armRight
      hs.firstPosition hF hF (hRows 4) (hRows 6)

private theorem sturmSiteDispatchWorker_last_directory
    {S : List Bool → LayerSchedule} {q count ec width : List Bool → ℕ}
    {site : List Bool → SturmSiteFields} {rows : List Bool → Fin 7 → SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hc : DirectoryNat count) (he : DirectoryNat ec)
    (hw : DirectoryNat width) (hs : SturmSiteFieldDirectory site)
    (hRows : ∀ i : Fin 7, SturmRowPrefixLayout.Directory (fun x => rows x i))
    (k : ℕ) (hLo : 10 ≤ k) (hHi : k ≤ 12) :
    LayerDirectory (fun x => sturmSiteDispatchWorker (S x) (q x) (count x) (ec x) (width x)
      (site x) (rows x) k) := by
  interval_cases k
  · exact sturmSiteCoefficientSign_directory hS hq hs.armLeft (hRows 4)
  · exact sturmSiteCoefficientSign_directory hS hq hs.armRight (hRows 6)
  · exact sturmSiteLocalSchedule_directory hS hq hc he hw hs.armLeft hs.armRight hs.firstPosition
      hs.secondPosition hs.thirdPosition (hRows 4) (hRows 6)

/-- The selected physical site inherits the directory of its fixed arithmetic circuit. -/
theorem sturmSiteDispatchSchedule_directory {S : List Bool → LayerSchedule}
    {q count ec width : List Bool → ℕ} {site : List Bool → SturmSiteFields}
    {rows : List Bool → Fin 7 → SturmRowPrefixLayout} {kind : List Bool → Fin 13}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hc : DirectoryNat count) (he : DirectoryNat ec)
    (hw : DirectoryNat width) (hs : SturmSiteFieldDirectory site)
    (hRows : ∀ i : Fin 7, SturmRowPrefixLayout.Directory (fun x => rows x i))
    (hKind : DirectoryNat (fun x => (kind x).val)) :
    LayerDirectory (fun x => sturmSiteDispatchSchedule (S x) (q x) (count x) (ec x) (width x)
      (site x) (rows x) (kind x).val) := by
  let worker := fun x j => sturmSiteDispatchWorker (S x) (q x) (count x) (ec x) (width x)
    (site x) (rows x) j
  have hWorkers (j : ℕ) (hj : j ≤ 12) : LayerDirectory (fun x => worker x j) := by
    by_cases hFirst : j ≤ 4
    · exact sturmSiteDispatchWorker_first_directory hS hq hc he hw hs hRows j hFirst
    by_cases hMiddle : j ≤ 9
    · exact sturmSiteDispatchWorker_middle_directory hS hq hc he hw hs hRows j (by omega) hMiddle
    · exact sturmSiteDispatchWorker_last_directory hS hq hc he hw hs hRows j (by omega) hj
  have hEq : (fun x => sturmSiteScheduleSelect (kind x).val (worker x) 12) = fun x => worker x
    (kind x).val := by
    funext x
    exact sturmSiteScheduleSelect_eq _ (Nat.le_of_lt_succ (kind x).isLt)
  have hRaw : LayerDirectory (fun x => worker x (kind x).val) :=
    hEq ▸ sturmSiteScheduleSelect_directory hKind hWorkers
  exact hRaw.withInputCount (fun x => (S x).literalCount)
    (fun x => sturmSiteDispatchWorker_literalCount (S x) (q x) (count x) (ec x) (width x)
      (site x) (rows x) (kind x).val)

end RelativizedClasses
