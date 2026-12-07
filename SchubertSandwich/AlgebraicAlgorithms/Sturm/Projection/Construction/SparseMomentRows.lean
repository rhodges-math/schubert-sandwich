import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Moment.CramerDirectory
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.StablePair
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.MergeNetwork.PairDirectory
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Sparse.TernarySturm

/-! # A selected sparse address computes the candidate row's moment -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- Extend the mixed-radix query bank to the register array's binary capacity. -/
noncomputable def sturmSparseMomentWords {R : Type*} [CommRing R] {m D : ℕ}
    (f : R →+* ℝ) (p : Polynomial R) (tests : Fin m → Polynomial R) (q t : ℕ)
    (j : Fin (2 ^ t)) : ZMod (2 ^ (2 ^ q)) :=
  if hj : j.val < sparseSturmQueryCount m D then
    determinantRealQuery (p.map f) ((sparseSturmPolynomial tests (sparseSturmQueryAt m D ⟨j.val,
      hj⟩)).map f)
  else 0

/-- The key of a candidate exponent row is its canonical mixed-radix address. -/
def sturmSparseMomentKey {m D t : ℕ} (hSize : sparseSturmQueryCount m D ≤ 2 ^ t)
    (e : Fin m → Fin 3) (h : (ternaryQuerySupport e).card ≤ sparseSturmSupport D) : Fin (2 ^ t) :=
  (sparseSturmQueryId D e h).castLE hSize

/-- The moment at a supported sparse query key is the encoded sum of the corresponding ternary
character over the samples. -/
theorem sturmSparseMomentWords_key {R : Type*} [CommRing R] {m D t : ℕ}
    (f : R →+* ℝ) (p : Polynomial R) (hp : p.map f ≠ 0) (tests : Fin m → Polynomial R) (q : ℕ)
    (hSize : sparseSturmQueryCount m D ≤ 2 ^ t)
    (e : Fin m → Fin 3) (h : (ternaryQuerySupport e).card ≤ sparseSturmSupport D) :
    sturmSparseMomentWords (D := D) f p tests q t (sturmSparseMomentKey hSize e h) =
      (signMoment (p.map f).roots.toFinset (fun x i => SignType.sign (((tests i).map f).eval
        x)) e : ℤ) := by
  unfold sturmSparseMomentWords sturmSparseMomentKey
  have hLive : ((sparseSturmQueryId D e h).castLE hSize).val < sparseSturmQueryCount m D :=
    (sparseSturmQueryId D e h).isLt
  rw [dite_eq_left hLive]
  exact congrArg (fun z : ℤ => (z : ZMod (2 ^ (2 ^ q))))
    (determinantRealQuery_sparseSturm_id f p hp tests e h)

end RelativizedClasses
