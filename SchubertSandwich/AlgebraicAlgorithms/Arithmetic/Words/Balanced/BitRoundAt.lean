import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.WordRounds

/-! # One bounded binary operation at a designated reduction-bank address -/

namespace RelativizedClasses

/-- Only the selected block's two arguments need to satisfy the operation's domain. -/
theorem balancedBitTail_round_at {A : Type*} {bits t r : ℕ} (hr : r < t) (hbits : 0 < bits)
    (s seed : LayerSchedule) (hlit : s.literalCount = 2 * bits) (hresult : s.resultCount = bits)
    (hwidth : seed.width = 2 ^ t * s.width) (input : Fin seed.literalCount → Bool)
    (encode : A → Fin bits → Bool) (operation : A → A → A)
    (values : Fin (2 ^ t) → A)
    (hvalues : ∀ (b : Fin (2 ^ t)) (i : Fin (bits)),
      (balancedBitTail bits t s seed hresult hwidth).contents input
        (seed.depth + r * (s.depth + 1)) (b.val * s.width + i.val) = encode (values b) i)
    (b : Fin (2 ^ t))
    (heval : ∀ i : Fin bits,
      s.circuit.eval (binaryBitInputs hlit (encode (values (productLeftBlock b)))
        (encode (values (productRightBlock b)))) (Fin.cast hresult.symm i) =
        encode (operation (values (productLeftBlock b)) (values (productRightBlock b))) i)
    (i : Fin bits) :
    (balancedBitTail bits t s seed hresult hwidth).contents input
      (seed.depth + (r + 1) * (s.depth + 1)) (b.val * s.width + i.val) =
      encode (operation (values (productLeftBlock b)) (values (productRightBlock b))) i := by
  let execute (x y : Fin bits → Bool) (j : Fin bits) :=
    s.circuit.eval (binaryBitInputs hlit x y) (Fin.cast hresult.symm j)
  exact (balancedBitTail_round hr hbits s seed hlit hresult hwidth input id execute
    (fun _ _ _ => rfl) (fun block => encode (values block)) hvalues b i).trans (heval i)

end RelativizedClasses
