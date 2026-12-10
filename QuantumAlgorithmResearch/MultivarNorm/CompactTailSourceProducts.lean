module

public import QuantumAlgorithmResearch.MultivarNorm.GaussianSourceFold
public import QuantumAlgorithmResearch.MultivarNorm.GaussianSourceSum
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailRunTrace
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Actual charged dot products at the tail program's two multiplication stages

These entry producers instantiate arithmetic kernels with existing table values.
The tariffs cover scalar arithmetic and traversal, but not producing or sharing
operand tables, function/array lookup, index-list construction or the driver.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

def compactTailLeftSource {k r : ℕ} (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) (j : Fin k) (i l : Fin r) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational :=
  GaussianStructural.dot (fun h => A[j][i][h]) (fun h => Y[h][l])
    (List.finRange r)

def compactTailTermSource {k r : ℕ} (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) (j : Fin k) (i l : Fin r) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational :=
  GaussianStructural.dot (fun h => (compactTailStepLeftTables A Y)[j][i][h])
    (fun h => (compactTailStepAdjTables A)[j][h][l])
    (List.finRange r)

/-- One original-input budget for the two actual matrix-product entry producers,
and for conjugation of the shared adjoint entries. No intermediate-width premise
or nondegeneracy condition is supplied by the caller. -/
theorem compact_tail_source_products :
    ∀ (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ),
    2 ≤ B →
    (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
    (∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) →
    ∀ t : ℕ, t < D →
    let Y := compactTailLevelTable v A t
    let w := compactTailRunTraceExponent k r D*B.size+1
    (∀ j : Fin k, ∀ i l : Fin r,
      (GaussianStructural.conj A[j][l][i]).value=(compactTailStepAdjTables A)[j][i][l] ∧
      GaussianStructural.SourceBound (GaussianStructural.conj A[j][l][i]) w) ∧
    (∀ j : Fin k, ∀ i l : Fin r,
      (compactTailLeftSource A Y j i l).value=(compactTailStepLeftTables A Y)[j][i][l] ∧
      (compactTailLeftSource A Y j i l).cells ≤ (compactTailLeftSource A Y j i l).work ∧
      (compactTailLeftSource A Y j i l).work ≤ GaussianStructural.dotWorkCap r w) ∧
    (∀ j : Fin k, ∀ i l : Fin r,
      (compactTailTermSource A Y j i l).value=(compactTailStepTermTables A Y)[j][i][l] ∧
      (compactTailTermSource A Y j i l).cells ≤ (compactTailTermSource A Y j i l).work ∧
      (compactTailTermSource A Y j i l).work ≤ GaussianStructural.dotWorkCap r w) := by
  intro k r D v A B hB hv hA t ht
  let Y := compactTailLevelTable v A t
  let w := compactTailRunTraceExponent k r D*B.size+1
  have hw : 1 ≤ w := by dsimp [w]; omega
  have he : 1 ≤ compactTailRunTraceExponent k r D := by
    have hp : 0 < compactTailRunTraceExponent k r D := by
      unfold compactTailRunTraceExponent compactTailStepTraceExponent
      positivity
    omega
  have hbw : B.size ≤ w := by
    dsimp [w]
    nlinarith
  have aw (j : Fin k) (i l : Fin r) :
      (compactGaussianHeight A[j][i][l]).size ≤ w :=
    (Nat.size_le_size (hA j i l)).trans hbw
  have run := compact_tail_run_scalar_height k r D v A B hB hv hA
  have yw (i l : Fin r) : (compactGaussianHeight Y[i][l]).size ≤ w :=
    (run.1 t (by omega) i l).2
  rcases run.2.1 t ht with ⟨adj,_,sum1,_,sum2,_,_⟩
  have lw (j : Fin k) (i l : Fin r) :
      (compactGaussianHeight (compactTailStepLeftTables A Y)[j][i][l]).size ≤ w := by
    rw [compact_tail_step_left_entry]
    simpa using (sum1 j i l Finset.univ).2
  refine ⟨?_,?_,?_⟩
  · intro j i l
    exact ⟨by rw [GaussianStructural.conj_value,compact_tail_step_adj_entry],
      GaussianStructural.conj_bound _ w hw (aw j l i)⟩
  · intro j i l
    have h := GaussianStructural.dot_spec (fun h => A[j][i][h]) (fun h => Y[h][l]) w
      (aw j i) (fun h => yw h l) (fun S => (sum1 j i l S).2)
      (List.finRange r) (List.nodup_finRange _)
    refine ⟨?_,h.2.1,?_⟩
    · change (GaussianStructural.dot _ _ _).value=_
      rw [h.1,compact_tail_step_left_entry]
      simp [Y]
    · simpa [GaussianStructural.dotWorkCap,compactTailLeftSource] using h.2.2
  · intro j i l
    have h := GaussianStructural.dot_spec
      (fun h => (compactTailStepLeftTables A Y)[j][i][h])
      (fun h => (compactTailStepAdjTables A)[j][h][l]) w
      (lw j i) (fun h => (adj j h l).2) (fun S => (sum2 j i l S).2)
      (List.finRange r) (List.nodup_finRange _)
    refine ⟨?_,h.2.1,?_⟩
    · change (GaussianStructural.dot _ _ _).value=_
      rw [h.1,compact_tail_step_term_entry]
      simp [Y]
    · simpa [GaussianStructural.dotWorkCap,compactTailTermSource] using h.2.2


/-- Addition-only kernel on the already supplied second-product entries. -/
def compactTailLetterSource {k r : ℕ} (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) (i l : Fin r) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run GaussianRational :=
  GaussianStructural.sum (fun j => (compactTailStepTermTables A Y)[j][i][l])
    (List.finRange k)

/-- The letter kernel returns the exact existing step entry and includes each
of its k additions; production of the term tables is a separate schedule cost. -/
theorem compact_tail_source_letter :
    ∀ (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ),
    2 ≤ B →
    (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
    (∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) →
    ∀ t : ℕ, t < D → ∀ i l : Fin r,
    let Y := compactTailLevelTable v A t
    let w := compactTailRunTraceExponent k r D*B.size+1
    (compactTailLetterSource A Y i l).value=(compactTailStepTable A Y)[i][l] ∧
    (compactTailLetterSource A Y i l).cells ≤ (compactTailLetterSource A Y i l).work ∧
    (compactTailLetterSource A Y i l).work ≤ GaussianStructural.sumWorkCap k w := by
  intro k r D v A B hB hv hA t ht i l
  let Y := compactTailLevelTable v A t
  let w := compactTailRunTraceExponent k r D*B.size+1
  have run := compact_tail_run_scalar_height k r D v A B hB hv hA
  rcases run.2.1 t ht with ⟨_,_,_,_,_,sums,_⟩
  have h := GaussianStructural.sum_spec
    (fun j => (compactTailStepTermTables A Y)[j][i][l]) w
    (fun S => (sums i l S).2) (List.finRange k) (List.nodup_finRange _)
  refine ⟨?_,h.2.1,?_⟩
  · change (GaussianStructural.sum _ _).value=_
    rw [h.1,compact_tail_step_trace_output]
    simp [Y]
  · simpa [GaussianStructural.sumWorkCap,compactTailLetterSource] using h.2.2

end QuantumAlgorithmResearch.MultivarNorm
