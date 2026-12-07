import SchubertSandwich.CompactIncidence.DiskWord

/-! # Realizing subwords by zero disk parameters

The rotation at zero is the identity. Inserting zero parameters at omitted
word positions therefore preserves the matrix product and disk bounds.
-/

namespace CompactIncidence

/-- Every disk word on a sublist extends to the full word by inserting zero parameters. -/
theorem exists_diskWord_extension {n : ℕ} {L A : List (Fin (n - 1))}
    (h : L.Sublist A) (p : Fin L.length → ℂ) (hp : ∀ i, ‖p i‖ ≤ 1) :
    ∃ q : Fin A.length → ℂ, (∀ i, ‖q i‖ ≤ 1) ∧ diskWord A.get q = diskWord L.get p := by
  induction h with
  | slnil =>
    refine ⟨Fin.elim0, (fun i => Fin.elim0 i), ?_⟩
    rw [diskWord_nil, diskWord_nil]
  | @cons L A a h ih =>
    obtain ⟨q, hq, heq⟩ := ih p hp
    refine ⟨Fin.cons 0 q, ?_, ?_⟩
    · intro i
      exact Fin.cases (by norm_num) hq i
    · rw [diskWord_succ]
      change diskRotation a 0 * diskWord A.get q = diskWord L.get p
      rw [diskRotation_zero, Matrix.one_mul]
      exact heq
  | @cons_cons L A a h ih =>
    obtain ⟨q, hq, heq⟩ := ih (fun i => p i.succ) (fun i => hp i.succ)
    refine ⟨Fin.cons (p 0) q, ?_, ?_⟩
    · intro i
      exact Fin.cases (hp 0) hq i
    · rw [diskWord_succ, diskWord_succ]
      change diskRotation a (p 0) * diskWord A.get q =
        diskRotation a (p 0) * diskWord L.get (fun i => p i.succ)
      rw [heq]

/-- The same extension preserves the invertible disk-word frame. -/
theorem exists_diskWordUnit_extension {n : ℕ} {L A : List (Fin (n - 1))}
    (h : L.Sublist A) (p : Fin L.length → ℂ) (hp : ∀ i, ‖p i‖ ≤ 1) :
    ∃ q : Fin A.length → ℂ, (∀ i, ‖q i‖ ≤ 1) ∧
      diskWordUnit A.get q = diskWordUnit L.get p := by
  obtain ⟨q, hq, heq⟩ := exists_diskWord_extension h p hp
  exact ⟨q, hq, Units.ext heq⟩

end CompactIncidence
