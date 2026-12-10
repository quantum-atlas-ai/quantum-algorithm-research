module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailSharedStages

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # One original-input arithmetic budget for the complete cached tail driver -/
namespace QuantumAlgorithmResearch.MultivarNorm


/-- The recursive head has the original global cutoff, not the remaining depth. -/
theorem compact_tail_run_level_head {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D n t : ℕ) (h : t+n=D) :
    (compactTailRun A n (compactTailLevelTable v A t))[(0 : Fin (n+1))]=
      (compactTailTables v A D)[(⟨t,by omega⟩ : Fin (D+1))] := by
  have hd : compactTailDecode
      ((compactTailRun A n (compactTailLevelTable v A t))[(0 : Fin (n+1))])=
      compactTailDecode ((compactTailTables v A D)[(⟨t,by omega⟩ : Fin (D+1))]) := by
    rw [compact_tail_tables_decode]
    simpa [h] using compact_tail_run_decode A (compactTailVector v) n t
      (compactTailLevelTable v A t) (compact_tail_level_decode v A t) (0 : Fin (n+1))
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro l hl
  apply gaussianRationalEmbed_injective
  change compactTailDecode
      ((compactTailRun A n (compactTailLevelTable v A t))[(0 : Fin (n+1))])
        ⟨i,hi⟩ ⟨l,hl⟩=
    compactTailDecode ((compactTailTables v A D)[(⟨t,by omega⟩ : Fin (D+1))])
      ⟨i,hi⟩ ⟨l,hl⟩
  exact congrFun (congrFun hd ⟨i,hi⟩) ⟨l,hl⟩

namespace CompactTailShared

theorem run_bound (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B)
    (n t : ℕ) (hd : t+n=D) :
    let q := run A (compactTailStepAdjTables A) n (compactTailLevelTable v A t)
    let w := compactTailRunTraceExponent k r D*B.size+1
    q.cells ≤ q.work ∧
      q.work ≤ n*(stepWorkCap k r w+r^2*GaussianStructural.workCap w) := by
  let w := compactTailRunTraceExponent k r D*B.size+1
  have widths := compact_tail_run_scalar_height k r D v A B hB hv hA
  induction n generalizing t with
  | zero => simp [run]
  | succ n ih =>
    have ht : t < D := by omega
    have hn : (t+1)+n=D := by omega
    have hc := ih (t+1) hn
    have hs := step_bound k r D v A B hB hv hA t ht
    have hnext : (step A (compactTailStepAdjTables A) (compactTailLevelTable v A t)).value=
        compactTailLevelTable v A (t+1) := by
      rw [step_value]
      rfl
    have hhead :
        (run A (compactTailStepAdjTables A) n (compactTailLevelTable v A (t+1))).value[0]=
        (compactTailTables v A D)[(⟨t+1,by omega⟩ : Fin (D+1))] := by
      rw [run_value]
      exact compact_tail_run_level_head v A D n (t+1) hn
    have ha := tailAdd_bound (compactTailLevelTable v A t)
      (run A (compactTailStepAdjTables A) n (compactTailLevelTable v A (t+1))).value[0] w
      (fun i l => (widths.1 t (by omega) i l).2) (fun i l => by
        rw [hhead]
        exact (widths.2.2 (⟨t+1,by omega⟩ : Fin (D+1)) i l).2)
    change (run A (compactTailStepAdjTables A) (n+1) (compactTailLevelTable v A t)).cells ≤
      (run A (compactTailStepAdjTables A) (n+1) (compactTailLevelTable v A t)).work ∧
      (run A (compactTailStepAdjTables A) (n+1) (compactTailLevelTable v A t)).work ≤
        (n+1)*(stepWorkCap k r w+r^2*GaussianStructural.workCap w)
    dsimp only [run]
    rw [hnext]
    constructor
    · omega
    · calc
        _ ≤ stepWorkCap k r w+
            n*(stepWorkCap k r w+r^2*GaussianStructural.workCap w)+
            r^2*GaussianStructural.workCap w := by
          dsimp only [w] at *
          omega
        _ = _ := by ring

/-- The values and charges refer to the same execution. Only original input
heights are supplied. This is an arithmetic ledger, not a machine-time model. -/
theorem driver_bound (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    let w := compactTailRunTraceExponent k r D*B.size+1
    (driver v A D).cells ≤ (driver v A D).work ∧
      (driver v A D).work ≤ workCap k r D w := by
  let w := compactTailRunTraceExponent k r D*B.size+1
  have hw : 1 ≤ w := by dsimp [w]; omega
  have he : 1 ≤ compactTailRunTraceExponent k r D := by
    have hp : 0 < compactTailRunTraceExponent k r D := by
      unfold compactTailRunTraceExponent compactTailStepTraceExponent
      positivity
    omega
  have hbw : B.size ≤ w := by dsimp [w]; nlinarith
  have hi := initial_bound v A w hw
    (fun i => (Nat.size_le_size (hv i)).trans hbw)
    (fun j i l => (Nat.size_le_size (hA j i l)).trans hbw)
  have hr := run_bound k r D v A B hB hv hA D 0 (by omega)
  change (run A (compactTailStepAdjTables A) D (compactTailOuterTable v)).cells ≤
      (run A (compactTailStepAdjTables A) D (compactTailOuterTable v)).work ∧
    (run A (compactTailStepAdjTables A) D (compactTailOuterTable v)).work ≤
      D*(stepWorkCap k r w+r^2*GaussianStructural.workCap w) at hr
  change (driver v A D).cells ≤ (driver v A D).work ∧
    (driver v A D).work ≤ workCap k r D w
  dsimp only [driver]
  simp only [adjoints_value,outer_value]
  dsimp only [workCap]
  constructor <;> omega

theorem driver_spec (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) :
    (driver v A D).value=compactTailTables v A D ∧
    (driver v A D).cells ≤ (driver v A D).work ∧
    (driver v A D).work ≤
      workCap k r D (compactTailRunTraceExponent k r D*B.size+1) :=
  ⟨driver_value v A D,driver_bound k r D v A B hB hv hA⟩

/-- Expanded arithmetic-call count, retaining empty dot/sum tariffs. -/
theorem workCap_expanded (k r D w : ℕ) :
    workCap k r D w=
      (r+(k+1)*r^2+D*r^2*(4*k*r+k+1))*GaussianStructural.workCap w+
        D*r^2*(6*k*r+5*k+1) := by
  unfold workCap stepWorkCap GaussianStructural.dotWorkCap GaussianStructural.sumWorkCap
  ring

/-- No scalar entries exist at dimension zero; structural work is not counted. -/
theorem driver_zero_dimension (k D : ℕ) (v : Vector GaussianRational 0)
    (A : Vector (GaussianRationalTable 0) k) :
    (driver v A D).work=0 ∧ (driver v A D).cells=0 := by
  have h := driver_bound k 0 D v A 2 (by omega)
    (fun i => Fin.elim0 i) (fun _j i => Fin.elim0 i)
  have hw : (driver v A D).work=0 := by
    simpa [workCap,stepWorkCap] using h.2
  exact ⟨hw,by omega⟩

end CompactTailShared
end QuantumAlgorithmResearch.MultivarNorm
