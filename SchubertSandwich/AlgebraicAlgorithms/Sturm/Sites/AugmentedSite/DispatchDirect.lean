import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchLayout

/-! # Exact direct numerator reads from the prepared Sturm packet -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- A directly projected site copies the entire numerator coefficient prefix. -/
theorem sturmSiteDirectSchedule_prefix {S : LayerSchedule} {q vars base count : ℕ}
    {row : SturmRowPrefixLayout} {p : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (hRead : row.Reads q base count (S.contents input S.depth) p)
    (j : Fin count) (bit : Fin (2 ^ q * 2 ^ q)) :
    let T := sturmSiteDirectSchedule S q j.val row
    T.contents input T.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (p.numerator.coeff j.val)) bit := by
  intro T
  dsimp only [T, sturmSiteDirectSchedule]
  rw [LayerSchedule.routeInto_contents, bitSource_contents, AddressedGate.eval]
  exact hRead.1 j bit

end RelativizedClasses
