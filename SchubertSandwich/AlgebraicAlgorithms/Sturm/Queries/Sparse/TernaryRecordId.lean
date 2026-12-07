import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernaryCanonicalDigits
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernarySturm

/-! # The exact query ID selected by the canonical literal test -/

namespace PolynomialSystems

/-- A selected ternary literal has exponent two with a true flag and exponent one with a false
flag. -/
theorem sparseTernaryLiteralFlag_iff {x : Fin 3} {flag : Bool} :
    (x ≠ 0 ∧ decide (x = 2) = flag) ↔ x = (if flag then 2 else 1) := by
  fin_cases x <;> cases flag <;> decide

/-- The numeric record matching a row is unique and its ID evaluates that row's exact moment. -/
theorem sparseSturmRecord_eq_id {m D : ℕ} (e : Fin m → Fin 3)
    (h : (ternaryQuerySupport e).card ≤ sparseSturmSupport D)
    (a : Fin (sparseSturmQueryCount m D)) :
    sparseTernaryRecordCanonical m (sparseSturmSupport D) a.val ∧
      (∀ i : Fin m, ∀ flag : Bool,
        sparseTernaryRecordLiteral m (sparseSturmSupport D) a.val i.val flag ↔
          e i = (if flag then 2 else 1)) ↔
      a = sparseSturmQueryId D e h := by
  let c : Fin (sparseTernaryQueryOrdinal m (sparseSturmSupport D)).size :=
    a.cast (sparseSturmQueryOrdinal_size m D).symm
  have hOrd := sparseTernaryRecord_eq_encode e h c
  constructor
  · intro he
    have he' := hOrd.mp ⟨he.1, fun i flag => (he.2 i flag).trans sparseTernaryLiteralFlag_iff.symm⟩
    apply Fin.ext
    exact (congrArg Fin.val he').trans (sparseSturmQueryId_val e h).symm
  · intro he
    have he' : c =
        (sparseTernaryQueryOrdinal m (sparseSturmSupport D)).index (sparseTernaryQueryEncode e h) :=
      Fin.ext ((congrArg Fin.val he).trans (sparseSturmQueryId_val e h))
    have hbits := hOrd.mpr he'
    exact ⟨hbits.1, fun i flag => (hbits.2 i flag).trans sparseTernaryLiteralFlag_iff⟩

end PolynomialSystems
