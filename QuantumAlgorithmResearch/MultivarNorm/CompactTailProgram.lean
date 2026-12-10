module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailProgramData
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailGram
public import Qatlib.Concepts.SdpDuality.StrongDuality.SdpDuality

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality
open Qatlib.Papers.PolyTransform26.ResidualCert

/-! # The stored tail program produces the actual response subspaces

This file proves exact value and range semantics. Bit-height, primitive-operation
charges, rank/basis production, and peak machine space remain separate claims.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped ComplexOrder

theorem compact_tail_step_matrix {k r : ℕ} (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) :
    gaussianRationalTableMatrix (compactTailStepTable A Y)=∑ j : Fin k,
      gaussianRationalTableMatrix A[j]*gaussianRationalTableMatrix Y*(gaussianRationalTableMatrix A[j])ᴴ := by
  simp [compactTailStepTable,gaussianRationalTableMatrix_table]

theorem compact_tail_decode_add {r : ℕ} (X Y : GaussianRationalTable r) :
    compactTailDecode (compactTailAddTable X Y)=compactTailDecode X+compactTailDecode Y := by
  ext i j
  simp [compactTailDecode,compactTailAddTable,gaussianRationalMatrix]

theorem compact_tail_decode_step {k r : ℕ} (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) :
    compactTailDecode (compactTailStepTable A Y)=∑ j : Fin k, compactTailDecode A[j]*compactTailDecode Y*(compactTailDecode A[j])ᴴ := by
  rw [compactTailDecode,compact_tail_step_matrix]
  ext i j
  simp [gaussianRationalMatrix,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    gaussianRationalEmbed_star,compactTailDecode]

theorem compact_tail_run_decode {k r : ℕ} (A : Vector (GaussianRationalTable r) k)
    (a0 : EuclideanSpace ℂ (Fin r)) (n : ℕ) :
    ∀ (start : ℕ) (Y : GaussianRationalTable r),
    compactTailDecode Y=compactLevelGram a0 (fun j : Fin k => compactTailDecode A[j]) start →
    ∀ i : Fin (n+1), compactTailDecode (compactTailRun A n Y)[i]=
      compactTailGram a0 (fun j : Fin k => compactTailDecode A[j]) (start+n) (start+i) := by
  induction n with
  | zero =>
    intro start Y hY i
    have hi : i=0 := by apply Fin.ext; omega
    subst i
    simp [compactTailRun,compactTailDecode,gaussianRationalMatrix,compactTailGram]
  | succ n ih =>
    intro start Y hY i
    have hnext : compactTailDecode (compactTailStepTable A Y)=compactLevelGram a0 (fun j : Fin k => compactTailDecode A[j]) (start+1) := by
      rw [compact_tail_decode_step,hY]
      rfl
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [compactTailRun,Fin.getElem_fin,Fin.val_zero,Vector.getElem_insertIdx_self,compact_tail_decode_add,Nat.add_zero]
      have hhead := ih (start+1) (compactTailStepTable A Y) hnext 0
      simp only [Fin.getElem_fin,Fin.val_zero,Nat.add_zero] at hhead
      rw [hY,hhead]
      rw [show start+1+n=start+(n+1) by omega]
      exact (Finset.sum_eq_sum_Ico_succ_bot (by omega : start < start+(n+1))
        (compactLevelGram a0 (fun j : Fin k => compactTailDecode A[j]))).symm
    · simp only [compactTailRun,Fin.getElem_fin,Fin.val_succ]
      rw [Vector.getElem_insertIdx_of_gt (by omega : (i : ℕ)+1 ≤ n+1) (by omega : 0 < (i : ℕ)+1)]
      simp only [Nat.add_sub_cancel]
      have hh := ih (start+1) (compactTailStepTable A Y) hnext i
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem compact_tail_decode_outer {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) :
    compactTailDecode (compactTailOuterTable v)=compactLevelGram (compactTailVector v) (fun j : Fin k => compactTailDecode A[j]) 0 := by
  ext i j
  simp [compactTailDecode,compactTailOuterTable,gaussianRationalMatrix,
    gaussianRationalTableMatrix,gaussianRationalTable,compactLevelGram,
    compactTailVector,gaussianRationalEmbed_star]

theorem compact_tail_tables_decode {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) (s : Fin (D+1)) :
    compactTailDecode (compactTailTables v A D)[s]=compactTailGram (compactTailVector v) (fun j : Fin k => compactTailDecode A[j]) D s := by
  have h := compact_tail_run_decode A (compactTailVector v) D 0 (compactTailOuterTable v) (compact_tail_decode_outer v A) s
  simpa only [compactTailTables,Nat.zero_add] using h

theorem compact_tail_tables_response_range {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ)
    (hn : ∀ w : List (Fin k), w.length=D → matrixWord (fun j : Fin k => compactTailDecode A[j]) w=0)
    {X : Type} [Fintype X] [DecidableEq X] (Q : Matrix X (Fin r) ℂ) (s : Fin (D+1)) :
    (compactTailDecode (compactTailTables v A D)[s]).PosSemidef ∧
    (Q*compactTailDecode (compactTailTables v A D)[s]).toEuclideanLin.range=
      responseTail (compactResponse Q (compactTailVector v) (fun j : Fin k => compactTailDecode A[j])) s := by
  rw [compact_tail_tables_decode]
  exact ⟨compact_tail_gram_psd _ _ _ _,compact_response_tail_range Q _ _ _ _
    (residualCoeff_truncate _ _ D hn)⟩

/-- Actual stored rational tail production: unconditional values and full response ranges. -/
theorem compact_tail_tables : ∀ (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k),
  (∀ s : Fin (D+1), compactTailDecode (compactTailTables v A D)[s]=
    compactTailGram (compactTailVector v) (fun j : Fin k => compactTailDecode A[j]) D s) ∧
  ((∀ w : List (Fin k), w.length=D → matrixWord (fun j : Fin k => compactTailDecode A[j]) w=0) →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (Q : Matrix X (Fin r) ℂ) (s : Fin (D+1)),
    (compactTailDecode (compactTailTables v A D)[s]).PosSemidef ∧
    (Q*compactTailDecode (compactTailTables v A D)[s]).toEuclideanLin.range=
      responseTail (compactResponse Q (compactTailVector v) (fun j : Fin k => compactTailDecode A[j])) s) := by
  intro k r D v A
  refine ⟨compact_tail_tables_decode v A D,?_⟩
  intro hn X _ _ Q s
  exact compact_tail_tables_response_range v A D hn Q s
end QuantumAlgorithmResearch.MultivarNorm
