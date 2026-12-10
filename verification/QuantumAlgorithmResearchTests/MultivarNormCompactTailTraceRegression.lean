import QuantumAlgorithmResearch.MultivarNorm.CompactTailRunTrace
open Qatlib.Concepts.SdpDuality.StrongDuality

/-! Literal contracts and exact nonreal, singular, empty and cancellation consumers.
These tests concern canonical scalar values, not machine-operation costs.
-/
namespace Tests.MultivarNormCompactTailTrace
open Matrix QuantumAlgorithmResearch.MultivarNorm

/-- The seven fields and numeric exponent are written independently here. -/
example :
    ∀ (k r : ℕ) (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) (B : ℕ),
    2 ≤ B →
    (∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) →
    (∀ i l : Fin r, compactGaussianHeight Y[i][l] ≤ B) →
    let P := fun z : GaussianRational =>
      compactGaussianHeight z ≤ B^(86400*(k+1)*(r+1)^2) ∧
      (compactGaussianHeight z).size ≤ 86400*(k+1)*(r+1)^2*B.size+1
    (∀ j : Fin k, ∀ i l : Fin r, P (compactTailStepAdjTables A)[j][i][l]) ∧
    (∀ j : Fin k, ∀ i l h : Fin r, P (A[j][i][h]*Y[h][l])) ∧
    (∀ j : Fin k, ∀ i l : Fin r, ∀ S : Finset (Fin r),
      P (∑ h ∈ S, A[j][i][h]*Y[h][l])) ∧
    (∀ j : Fin k, ∀ i l h : Fin r,
      P ((compactTailStepLeftTables A Y)[j][i][h]*
        (compactTailStepAdjTables A)[j][h][l])) ∧
    (∀ j : Fin k, ∀ i l : Fin r, ∀ S : Finset (Fin r),
      P (∑ h ∈ S, (compactTailStepLeftTables A Y)[j][i][h]*
        (compactTailStepAdjTables A)[j][h][l])) ∧
    (∀ i l : Fin r, ∀ S : Finset (Fin k),
      P (∑ j ∈ S, (compactTailStepTermTables A Y)[j][i][l])) ∧
    (∀ i l : Fin r, P (compactTailStepTable A Y)[i][l]) := by
  simpa only [CompactTailStepScalarProperty,CompactTailStepScalarBound,
    compactTailStepTraceExponent] using compact_tail_step_scalar_height

/-- Full-depth contract, with the original inputs as the only height premises. -/
example :
    ∀ (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ),
    2 ≤ B →
    (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
    (∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) →
    let E := (3*(D+1)*(4*(r+k*r^2)+k+2*r+6)+1)*(86400*(k+1)*(r+1)^2)
    let P := fun z : GaussianRational =>
      compactGaussianHeight z ≤ B^E ∧ (compactGaussianHeight z).size ≤ E*B.size+1
    (∀ t : ℕ, t ≤ D → ∀ i l : Fin r, P (compactTailLevelTable v A t)[i][l]) ∧
    (∀ t : ℕ, t < D → CompactTailStepScalarProperty A (compactTailLevelTable v A t) P) ∧
    (∀ s : Fin (D+1), ∀ i l : Fin r, P (compactTailTables v A D)[s][i][l]) := by
  simpa only [CompactTailStepScalarProperty,CompactTailRunScalarBound,compactTailRunTraceExponent,
    compactTailHeightExponent,compactTailStepTraceExponent] using compact_tail_run_scalar_height

def halfI : GaussianRational := ⟨0,1/2⟩
def sampleV : Vector GaussianRational 2 := #v[1,⟨0,1⟩]
def sampleY : GaussianRationalTable 2 := compactTailOuterTable sampleV
def sampleA : Vector (GaussianRationalTable 2) 1 :=
  #v[gaussianRationalTable !![halfI,0;0,halfI]]

example : sampleY[0][1]=(⟨0,-1⟩ : GaussianRational) := by decide +kernel
example : sampleY[0][0]=(1 : GaussianRational) := by decide +kernel

/-- A singular Gram with nonreal off-diagonal entries. -/
example : sampleY[0][0]*sampleY[1][1]-sampleY[0][1]*sampleY[1][0]=
    (0 : GaussianRational) := by decide +kernel

example : (compactTailStepAdjTables sampleA)[0][0][0]=
    (⟨0,-1/2⟩ : GaussianRational) := by decide +kernel
example : (compactTailStepLeftTables sampleA sampleY)[0][0][1]=
    (⟨1/2,0⟩ : GaussianRational) := by decide +kernel
example : (compactTailStepTermTables sampleA sampleY)[0][0][1]=
    (⟨0,-1/4⟩ : GaussianRational) := by decide +kernel
example : (compactTailStepTable sampleA sampleY)[0][1]=
    (⟨0,-1/4⟩ : GaussianRational) := by decide +kernel
example : compactGaussianHeight (compactTailStepTable sampleA sampleY)[0][1]=4 := by
  decide +kernel

/-- Apply the theorem without reducing its deliberately large power. -/
example : CompactTailStepScalarBound 1 2 2 (compactTailStepTable sampleA sampleY)[0][1] := by
  have h := compact_tail_step_scalar_height 1 2 sampleA sampleY 2
    (by omega) (by decide +kernel) (by decide +kernel)
  exact h.2.2.2.2.2.2 0 1

def cancellationA : Vector (GaussianRationalTable 2) 1 :=
  #v[gaussianRationalTable !![(⟨0,1⟩ : GaussianRational),⟨0,-1⟩;0,0]]
def cancellationY : GaussianRationalTable 2 := gaussianRationalTable !![1,1;1,1]

/-- Proper partial sums can be nonzero when the saved product vanishes. -/
example : (∑ h ∈ ({0} : Finset (Fin 2)),
    cancellationA[0][0][h]*cancellationY[h][0])=(⟨0,1⟩ : GaussianRational) := by
  decide +kernel
example : (∑ h : Fin 2, cancellationA[0][0][h]*cancellationY[h][0])=
    (0 : GaussianRational) := by decide +kernel
example : (compactTailStepLeftTables cancellationA cancellationY)[0][0][0]=
    (0 : GaussianRational) := by decide +kernel
example : (compactTailStepTable cancellationA cancellationY)[0][0]=
    (0 : GaussianRational) := by decide +kernel

example : CompactTailStepScalarBound 1 2 2
    (∑ h ∈ ({0} : Finset (Fin 2)), cancellationA[0][0][h]*cancellationY[h][0]) := by
  have h := compact_tail_step_scalar_height 1 2 cancellationA cancellationY 2
    (by omega) (by decide +kernel) (by decide +kernel)
  exact h.2.2.1 0 0 0 {0}

example (r : ℕ) (Y : GaussianRationalTable r) (B : ℕ)
    (hB : 2 ≤ B) (hY : ∀ i l : Fin r, compactGaussianHeight Y[i][l] ≤ B) :
    CompactTailStepScalarProperty (#v[] : Vector (GaussianRationalTable r) 0) Y
      (CompactTailStepScalarBound 0 r B) :=
  compact_tail_step_scalar_height 0 r #v[] Y B hB (by intro j; exact Fin.elim0 j) hY

example (r : ℕ) (Y : GaussianRationalTable r) (i l : Fin r) :
    (compactTailStepTable (#v[] : Vector (GaussianRationalTable r) 0) Y)[i][l]=
      (0 : GaussianRational) := by
  rw [compact_tail_step_trace_output]
  simp

example (k : ℕ) (A : Vector (GaussianRationalTable 0) k)
    (Y : GaussianRationalTable 0) (B : ℕ) (hB : 2 ≤ B) :
    CompactTailStepScalarProperty A Y (CompactTailStepScalarBound k 0 B) :=
  compact_tail_step_scalar_height k 0 A Y B hB
    (by intro j i; exact Fin.elim0 i) (by intro i; exact Fin.elim0 i)

def largeA : Vector (GaussianRationalTable 1) 1 :=
  #v[gaussianRationalTable !![(1000 : GaussianRational)]]
def oneV : Vector GaussianRational 1 := #v[1]

/-- The final recursive argument may exceed all returned entries. -/
example : (compactTailLevelTable oneV largeA 1)[0][0]=(1000000 : GaussianRational) := by
  decide +kernel
example : (compactTailTables oneV largeA 1)[0][0][0]=(1 : GaussianRational) := by
  decide +kernel
example : (compactTailTables oneV largeA 1)[1][0][0]=(0 : GaussianRational) := by
  decide +kernel
example : (compactTailTables oneV largeA 0)[0][0][0]=(0 : GaussianRational) := by
  decide +kernel

example : CompactTailRunScalarBound 1 1 1 1000 (compactTailLevelTable oneV largeA 1)[0][0] := by
  have h := compact_tail_run_scalar_height 1 1 1 oneV largeA 1000
    (by omega) (by decide +kernel) (by decide +kernel)
  exact h.1 1 (by omega) 0 0

#print axioms compact_tail_step_scalar_height
#print axioms compact_tail_level_eq_single_suffix
#print axioms compact_tail_level_height
#print axioms compact_tail_run_scalar_height

end Tests.MultivarNormCompactTailTrace
