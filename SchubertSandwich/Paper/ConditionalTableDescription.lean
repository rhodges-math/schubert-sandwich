import SchubertSandwich.Paper.TargetPrefix.ChartCode
import SchubertSandwich.Paper.ConditionalTableEntryCode
import SchubertSandwich.Paper.ConditionalTargetShells

/-! # The rank and entries of the table-bit description -/

namespace Sandwich

open Complexity Encodings

local notation "d[" n "]" => (2 * (n * n))

/-- The description contains the record list once, with no per-entry tags. -/
def targetTableDescription {n L : ℕ} (triple : Fin 3 → Equiv.Perm (Fin n)) (chart : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)) (entries : List TargetAdvanceRecord) :
    List Bool :=
  pair L.bits (pair (fixedPermutationBits triple) (pair (tableChartCode chart)
    (pair (targetBinCode m) (entries.flatMap TargetAdvanceRecord.tableCode))))

/-- The fixed fields have polynomial length in the binary table length and rank;
the only remaining cost is the number and bit width of the entries. -/
theorem targetTableDescription_length {n L width : ℕ} (hn : 2 ≤ n)
    (triple : Fin 3 → Equiv.Perm (Fin n)) (chart : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)) (entries : List TargetAdvanceRecord)
    (fits : ∀ entry ∈ entries, entry.Fits width) :
    (targetTableDescription triple chart m entries).length ≤
      2 * (L.size + 3 * n * Nat.clog 2 (n + 1) + n * (n + 1) + d[n].size + 2 +
        d[n] * targetBinWidth d[n] L) + (4 * width + 6) * entries.length + 8 := by
  unfold targetTableDescription
  simp only [pair_length, ← Nat.size_eq_bits_len, length_fixedPermutationBits, targetBinCode_length]
  have chartSize := tableChartCode_length hn chart
  have entrySize := tableEntryList_length fits
  simp only [Nat.size_eq_bits_len] at chartSize ⊢
  omega

end Sandwich
