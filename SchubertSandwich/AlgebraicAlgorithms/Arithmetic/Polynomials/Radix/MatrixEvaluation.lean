import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.MatrixWord

/-! # Compatibility of integer and modular radix-grid samples -/

namespace RelativizedClasses

open Matrix PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem eval_radixWordPolynomial {q vars : ℕ} (base : ℕ)
    (p : MvPolynomial (Fin vars) ℤ) (j : ℕ) :
    (radixWordPolynomial (q := q) base p).eval (j : Word q) =
      (MvPolynomial.eval (fun i : Fin vars => (j : ℤ) ^ (base ^ i.val)) p : Word q) := by
  let f := Int.castRingHom (Word q)
  let r := radixPolynomial base p
  let x : ℤ := j
  have h : f (r.eval x) = Polynomial.eval₂ f (f x) r := by
    simpa only [RingHom.comp_id, Polynomial.eval₂_id] using
      (Polynomial.hom_eval₂ r (RingHom.id ℤ) f x)
  change (r.map f).eval (j : Word q) = f (MvPolynomial.eval _ p)
  rw [show (j : Word q) = f x from (map_natCast f j).symm]
  rw [Polynomial.eval_map, ← h, eval_radixPolynomial]

private theorem identityPad_map {R S : Type*} [CommRing R] [CommRing S] {n q : ℕ}
    (h : n ≤ q) (A : Matrix (Fin n) (Fin n) R) (f : R →+* S) :
    (PolynomialSystems.MatrixPadding.identityPad h A).map f
      = PolynomialSystems.MatrixPadding.identityPad h (A.map f) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, PolynomialSystems.MatrixPadding.identityPad]
  split
  · split <;> simp only [map_zero]
  · split
    · rw [map_zero]
    · split <;> simp only [map_one, map_zero]

/-- A modular evaluation of each padded word equals the padded integer sample. -/
theorem radixMatrixWord_eval {q n vars : ℕ} (hn : n ≤ 2 ^ q) (base : ℕ)
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin vars) ℤ)) (j : Fin (2 ^ q)) :
    (radixMatrixWord hn base A).map (fun p => p.eval (j.val : Word q)) =
      integerMatrixWord hn (radixMatrixSample base A (j.val : ℤ)) := by
  let f := MvPolynomial.eval (fun i : Fin vars => (j.val : ℤ) ^ (base ^ i.val))
  let F := Int.castRingHom (Word q)
  change ((PolynomialSystems.MatrixPadding.identityPad hn A).map (radixWordPolynomial base)).map
    (fun p => p.eval (j.val : Word q)) = (PolynomialSystems.MatrixPadding.identityPad hn
      (A.map f)).map F
  rw [← identityPad_map hn A f]
  apply Matrix.ext
  intro i k
  exact eval_radixWordPolynomial base (PolynomialSystems.MatrixPadding.identityPad hn A i k) j.val

end RelativizedClasses
