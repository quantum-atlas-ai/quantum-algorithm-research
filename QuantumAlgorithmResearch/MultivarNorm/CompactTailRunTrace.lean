module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailLevelHeight
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailTrace

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Original-input bounds for the stored tail program's scalar stages

The level/single-suffix identity prevents repeated one-step bounds from
exponentiating the recursion depth. This is a canonical-value statement.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

def compactTailRunTraceExponent (k r D : ℕ) : ℕ :=
  (compactTailHeightExponent k r (D+1)+1)*compactTailStepTraceExponent k r

def CompactTailRunScalarBound (k r D B : ℕ) (z : GaussianRational) : Prop :=
  compactGaussianHeight z ≤ B^(compactTailRunTraceExponent k r D) ∧
  (compactGaussianHeight z).size ≤ compactTailRunTraceExponent k r D*B.size+1

/-- These are the successive arguments in the original recursive program. -/
theorem compact_tail_run_level_unfold {k r : ℕ}
    (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k)
    (n t : ℕ) :
    compactTailRun A (n+1) (compactTailLevelTable v A t)=
      let tails := compactTailRun A n (compactTailLevelTable v A (t+1))
      tails.insertIdx 0 (compactTailAddTable (compactTailLevelTable v A t) tails[0]) := by
  rfl

/-- One original-input bound covers every level (including the final argument),
every scalar multiplication/partial sum in the executed step tables, and all
saved tails. No nilpotency, positive definiteness, or spectral gap is assumed. -/
theorem compact_tail_run_scalar_height :
    ∀ (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ),
    2 ≤ B →
    (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
    (∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) →
    (∀ t : ℕ, t ≤ D → ∀ i l : Fin r,
      CompactTailRunScalarBound k r D B (compactTailLevelTable v A t)[i][l]) ∧
    (∀ t : ℕ, t < D →
      CompactTailStepScalarProperty A (compactTailLevelTable v A t)
        (CompactTailRunScalarBound k r D B)) ∧
    (∀ s : Fin (D+1), ∀ i l : Fin r,
      CompactTailRunScalarBound k r D B (compactTailTables v A D)[s][i][l]) := by
  intro k r D v A B hB hv hA
  let P := compactTailHeightExponent k r (D+1)+1
  let S := compactTailStepTraceExponent k r
  let E := P*S
  have hP : 1 ≤ P := by dsimp [P]; omega
  have hS : 1 ≤ S := by
    have : 0 < S := by dsimp [S,compactTailStepTraceExponent]; positivity
    omega
  have hPE : P ≤ E := by
    calc
      P = P*1 := (Nat.mul_one P).symm
      _ ≤ P*S := Nat.mul_le_mul_left P hS
  have hmono (t : ℕ) (ht : t ≤ D+1) :
      compactTailHeightExponent k r t ≤ P := by
    apply Nat.le_trans ?_ (Nat.le_succ (compactTailHeightExponent k r (D+1)))
    unfold compactTailHeightExponent
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 ht)
  have hbase : B ≤ B^P := compact_gaussian_base_le_pow B P hB hP
  have hlevel (t : ℕ) (ht : t ≤ D) (i l : Fin r) :
      compactGaussianHeight (compactTailLevelTable v A t)[i][l] ≤ B^P := by
    have hh := (compact_tail_level_height k r t v A B hB hv hA i l).1
    exact hh.trans (Nat.pow_le_pow_right (by omega) (hmono (t+1) (by omega)))
  have liftH (z : GaussianRational) (hz : compactGaussianHeight z ≤ B^E) :
      CompactTailRunScalarBound k r D B z :=
    ⟨hz,compact_gaussian_height_width _ B E hz⟩
  refine ⟨?_,?_,?_⟩
  · intro t ht i l
    exact liftH _ ((hlevel t ht i l).trans
      (Nat.pow_le_pow_right (by omega) hPE))
  · intro t ht
    have hh := compact_tail_step_scalar_height k r A (compactTailLevelTable v A t)
      (B^P) (hB.trans hbase) (fun j i l => (hA j i l).trans hbase)
      (hlevel t (by omega))
    apply compact_tail_step_scalar_property_mono A (compactTailLevelTable v A t)
      (CompactTailStepScalarBound k r (B^P)) (CompactTailRunScalarBound k r D B)
      (fun z hz => ?_) hh
    apply liftH
    simpa only [← pow_mul,E,S] using hz.1
  · intro s i l
    have hh := (compact_tail_height k r D v A B hB hv hA s i l).1
    exact liftH _ (hh.trans
      (Nat.pow_le_pow_right (by omega) ((hmono D (by omega)).trans hPE)))

end QuantumAlgorithmResearch.MultivarNorm
