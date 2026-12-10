module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailTraceData
public import QuantumAlgorithmResearch.MultivarNorm.CompactCoordinateHeight

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Polynomial scalar bounds for the actual tail-step temporaries

The two products are kept in their executed order. Partial sums range over all
finite subsets, so the bound does not assume a particular summation order.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

theorem compact_tail_step_adj_entry {k r : ℕ}
    (A : Vector (GaussianRationalTable r) k) (j : Fin k) (i l : Fin r) :
    (compactTailStepAdjTables A)[j][i][l]=star A[j][l][i] := by
  simp [compactTailStepAdjTables,gaussianRationalTable,gaussianRationalTableMatrix]

theorem compact_tail_step_left_entry {k r : ℕ}
    (A : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (j : Fin k) (i l : Fin r) :
    (compactTailStepLeftTables A Y)[j][i][l]=∑ h : Fin r, A[j][i][h]*Y[h][l] := by
  simp [compactTailStepLeftTables,gaussianRationalTable,gaussianRationalTableMatrix,
    Matrix.mul_apply]

theorem compact_tail_step_term_entry {k r : ℕ}
    (A : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (j : Fin k) (i l : Fin r) :
    (compactTailStepTermTables A Y)[j][i][l]=∑ h : Fin r,
      (compactTailStepLeftTables A Y)[j][i][h]*(compactTailStepAdjTables A)[j][h][l] := by
  simp [compactTailStepTermTables,gaussianRationalTable,gaussianRationalTableMatrix,
    Matrix.mul_apply]

/-- The exposed tables are the actual lets of the existing program. -/
theorem compact_tail_step_trace_output {k r : ℕ}
    (A : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (i l : Fin r) :
    (compactTailStepTable A Y)[i][l]=
      ∑ j : Fin k, (compactTailStepTermTables A Y)[j][i][l] := by
  simp [compactTailStepTable,compactTailStepTermTables,compactTailStepLeftTables,
    compactTailStepAdjTables,gaussianRationalTable,gaussianRationalTableMatrix,
    Matrix.sum_apply]

/-- Uniform canonical-field bounds for every scalar stage of one actual step.
The only numeric budget assumptions concern its input tables. -/
theorem compact_tail_step_scalar_height :
    ∀ (k r : ℕ) (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) (B : ℕ),
    2 ≤ B →
    (∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) →
    (∀ i l : Fin r, compactGaussianHeight Y[i][l] ≤ B) →
    CompactTailStepScalarProperty A Y (CompactTailStepScalarBound k r B) := by
  intro k r A Y B hB hA hY
  let E := compactTailStepTraceExponent k r
  have h20L : 20 ≤ 120*(r+1) := by omega
  have hLT : 120*(r+1) ≤ 14400*(r+1)^2 := by nlinarith
  have hMT : 2400*(r+1) ≤ 14400*(r+1)^2 := by nlinarith
  have hTE : 14400*(r+1)^2 ≤ E := by
    dsimp [E,compactTailStepTraceExponent]
    nlinarith [Nat.zero_le (k*(r+1)^2)]
  have h1E : 1 ≤ E := by omega
  have hB20 : 2 ≤ B^20 :=
    hB.trans (compact_gaussian_base_le_pow B 20 hB (by omega))
  have hBL : B ≤ B^(120*(r+1)) :=
    compact_gaussian_base_le_pow B _ hB (by omega)
  have hBT : B ≤ B^(14400*(r+1)^2) :=
    compact_gaussian_base_le_pow B _ hB (by omega)
  have hadj (j : Fin k) (i l : Fin r) :
      compactGaussianHeight (compactTailStepAdjTables A)[j][i][l] ≤ B := by
    rw [compact_tail_step_adj_entry,compact_gaussian_star_height]
    exact hA j l i
  have hp1 (j : Fin k) (i l h : Fin r) :
      compactGaussianHeight (A[j][i][h]*Y[h][l]) ≤ B^20 :=
    compact_gaussian_mul_height _ _ B hB (hA j i h) (hY h l)
  have hs1 (j : Fin k) (i l : Fin r) (S : Finset (Fin r)) :
      compactGaussianHeight (∑ h ∈ S, A[j][i][h]*Y[h][l]) ≤ B^(120*(r+1)) := by
    have hh := compact_gaussian_finset_sum_height _ S (B^20) hB20 (hp1 j i l)
    simpa only [Fintype.card_fin,← pow_mul,
      show 20*(6*(r+1))=120*(r+1) by ring] using hh
  have hleft (j : Fin k) (i l : Fin r) :
      compactGaussianHeight (compactTailStepLeftTables A Y)[j][i][l] ≤
        B^(120*(r+1)) := by
    rw [compact_tail_step_left_entry]
    simpa using hs1 j i l Finset.univ
  have hp2 (j : Fin k) (i l h : Fin r) :
      compactGaussianHeight ((compactTailStepLeftTables A Y)[j][i][h]*
        (compactTailStepAdjTables A)[j][h][l]) ≤ B^(2400*(r+1)) := by
    have hh := compact_gaussian_mul_height _ _ (B^(120*(r+1))) (hB.trans hBL)
      (hleft j i h) ((hadj j h l).trans hBL)
    simpa only [← pow_mul,show 120*(r+1)*20=2400*(r+1) by ring] using hh
  have hs2 (j : Fin k) (i l : Fin r) (S : Finset (Fin r)) :
      compactGaussianHeight (∑ h ∈ S, (compactTailStepLeftTables A Y)[j][i][h]*
        (compactTailStepAdjTables A)[j][h][l]) ≤ B^(14400*(r+1)^2) := by
    have hh := compact_gaussian_finset_sum_height _ S (B^(2400*(r+1)))
      (hB.trans (compact_gaussian_base_le_pow B _ hB (by omega))) (hp2 j i l)
    simpa only [Fintype.card_fin,← pow_mul,
      show 2400*(r+1)*(6*(r+1))=14400*(r+1)^2 by ring] using hh
  have hterms (j : Fin k) (i l : Fin r) :
      compactGaussianHeight (compactTailStepTermTables A Y)[j][i][l] ≤
        B^(14400*(r+1)^2) := by
    rw [compact_tail_step_term_entry]
    simpa using hs2 j i l Finset.univ
  have hs3 (i l : Fin r) (S : Finset (Fin k)) :
      compactGaussianHeight (∑ j ∈ S, (compactTailStepTermTables A Y)[j][i][l]) ≤ B^E := by
    have hh := compact_gaussian_finset_sum_height _ S (B^(14400*(r+1)^2))
      (hB.trans hBT) (fun j => hterms j i l)
    simpa only [Fintype.card_fin,← pow_mul,E,compactTailStepTraceExponent,
      show 14400*(r+1)^2*(6*(k+1))=86400*(k+1)*(r+1)^2 by ring] using hh
  have liftH (z : GaussianRational) (hz : compactGaussianHeight z ≤ B^E) :
      CompactTailStepScalarBound k r B z :=
    ⟨hz,compact_gaussian_height_width _ B E hz⟩
  have liftP (z : GaussianRational) (p : ℕ) (hp : p ≤ E)
      (hz : compactGaussianHeight z ≤ B^p) : CompactTailStepScalarBound k r B z :=
    liftH z (hz.trans (Nat.pow_le_pow_right (by omega) hp))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro j i l
    exact liftH _ ((hadj j i l).trans (compact_gaussian_base_le_pow B E hB h1E))
  · intro j i l h
    exact liftP _ 20 (h20L.trans (hLT.trans hTE)) (hp1 j i l h)
  · intro j i l S
    exact liftP _ _ (hLT.trans hTE) (hs1 j i l S)
  · intro j i l h
    exact liftP _ _ (hMT.trans hTE) (hp2 j i l h)
  · intro j i l S
    exact liftP _ _ hTE (hs2 j i l S)
  · intro i l S
    exact liftH _ (hs3 i l S)
  · intro i l
    apply liftH
    rw [compact_tail_step_trace_output]
    simpa using hs3 i l Finset.univ

/-- Pointwise implication transports the exact same scalar stages. -/
theorem compact_tail_step_scalar_property_mono {k r : ℕ}
    (A : Vector (GaussianRationalTable r) k) (Y : GaussianRationalTable r)
    (P Q : GaussianRational → Prop) (h : ∀ z, P z → Q z)
    (hp : CompactTailStepScalarProperty A Y P) :
    CompactTailStepScalarProperty A Y Q := by
  rcases hp with ⟨ha,hp1,hs1,hp2,hs2,hs3,ho⟩
  exact ⟨fun j i l => h _ (ha j i l),
    fun j i l a => h _ (hp1 j i l a),
    fun j i l S => h _ (hs1 j i l S),
    fun j i l a => h _ (hp2 j i l a),
    fun j i l S => h _ (hs2 j i l S),
    fun i l S => h _ (hs3 i l S),
    fun i l => h _ (ho i l)⟩

end QuantumAlgorithmResearch.MultivarNorm
