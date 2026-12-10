module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailHeight
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailProgram

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # A recursive tail level is a single-term suffix

This identity transfers the existing original-input tail height theorem to
every recursive argument, without iterating a coarse multiplication bound.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

def compactTailLevelTable {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) : ℕ → GaussianRationalTable r
  | 0 => compactTailOuterTable v
  | t+1 => compactTailStepTable A (compactTailLevelTable v A t)

theorem compact_tail_level_decode {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (t : ℕ) :
    compactTailDecode (compactTailLevelTable v A t)=
      compactLevelGram (compactTailVector v)
        (fun j : Fin k => compactTailDecode A[j]) t := by
  induction t with
  | zero => exact compact_tail_decode_outer v A
  | succ t ih =>
    change compactTailDecode (compactTailStepTable A (compactTailLevelTable v A t))=_
    rw [compact_tail_decode_step,ih]
    rfl

/-- A level is the single-term suffix at cutoff one larger than its index. -/
theorem compact_tail_level_eq_single_suffix {k r : ℕ}
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (t : ℕ) :
    compactTailLevelTable v A t=(compactTailTables v A (t+1))[(⟨t, by omega⟩ : Fin ((t+1)+1))] := by
  have h : compactTailDecode (compactTailLevelTable v A t)=
      compactTailDecode ((compactTailTables v A (t+1))[(⟨t, by omega⟩ : Fin ((t+1)+1))]) := by
    rw [compact_tail_level_decode,compact_tail_tables_decode]
    simp [compactTailGram]
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro l hl
  apply gaussianRationalEmbed_injective
  change compactTailDecode (compactTailLevelTable v A t) ⟨i,hi⟩ ⟨l,hl⟩=
    compactTailDecode ((compactTailTables v A (t+1))[(⟨t, by omega⟩ : Fin ((t+1)+1))]) ⟨i,hi⟩ ⟨l,hl⟩
  exact congrFun (congrFun h ⟨i,hi⟩) ⟨l,hl⟩

/-- The height and bit width of every level follow from original v/A fields. -/
theorem compact_tail_level_height
    (k r t : ℕ) (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k)
    (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B)
    (i l : Fin r) :
    compactGaussianHeight (compactTailLevelTable v A t)[i][l] ≤
      compactTailHeightCap k r (t+1) B ∧
    (compactGaussianHeight (compactTailLevelTable v A t)[i][l]).size ≤
      compactTailBitCap k r (t+1) B := by
  have h := compact_tail_height k r (t+1) v A B hB hv hA
    (⟨t, by omega⟩ : Fin ((t+1)+1)) i l
  rw [← compact_tail_level_eq_single_suffix v A t] at h
  exact h

end QuantumAlgorithmResearch.MultivarNorm
