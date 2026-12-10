module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailSharedValue

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Costs of the cached initialization and complete stored step -/
namespace QuantumAlgorithmResearch.MultivarNorm.CompactTailShared
open GaussianStructural

theorem initial_bound {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (w : ℕ) (hw : 1 ≤ w)
    (hv : ∀ i : Fin r, (compactGaussianHeight v[i]).size ≤ w)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, (compactGaussianHeight A[j][i][l]).size ≤ w) :
    let cv := conjugates v
    let adj := adjoints A
    let out := outer v cv.value
    cv.cells+adj.cells+out.cells ≤ cv.work+adj.work+out.work ∧
    cv.work+adj.work+out.work ≤ (r+k*r^2+r^2)*GaussianStructural.workCap w := by
  have cv := tabulate_bound (fun i : Fin r => conj v[i]) (GaussianStructural.workCap w)
    (fun i => conj_bound _ w hw (hv i))
  have adj := tabulate_bound (fun j : Fin k => table (fun i l => conj A[j][l][i]))
    (r^2*GaussianStructural.workCap w)
    (fun j => table_bound _ _ (fun i l => conj_bound _ w hw (hA j l i)))
  have out := table_bound (fun i l : Fin r => mul v[i] (conjugates v).value[l])
    (GaussianStructural.workCap w) (fun i l => mul_bound _ _ w (hv i) (by
      rw [conjugates_value,compact_gaussian_star_height]
      exact hv l))
  change (conjugates v).cells ≤ (conjugates v).work ∧
    (conjugates v).work ≤ r*GaussianStructural.workCap w at cv
  change (adjoints A).cells ≤ (adjoints A).work ∧
    (adjoints A).work ≤ k*(r^2*GaussianStructural.workCap w) at adj
  change (outer v (conjugates v).value).cells ≤ (outer v (conjugates v).value).work ∧
    (outer v (conjugates v).value).work ≤ r^2*GaussianStructural.workCap w at out
  dsimp only
  constructor
  · omega
  · calc
      _ ≤ r*GaussianStructural.workCap w+k*(r^2*GaussianStructural.workCap w)+
          r^2*GaussianStructural.workCap w := by omega
      _ = _ := by ring

/-- Every cached step consumes the two stored products before the letter sum.
All width hypotheses are discharged from the original input. -/
theorem step_bound (k r D : ℕ) (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B)
    (t : ℕ) (ht : t < D) :
    let Y := compactTailLevelTable v A t
    let w := compactTailRunTraceExponent k r D*B.size+1
    (step A (compactTailStepAdjTables A) Y).cells ≤
      (step A (compactTailStepAdjTables A) Y).work ∧
    (step A (compactTailStepAdjTables A) Y).work ≤ stepWorkCap k r w := by
  let Y := compactTailLevelTable v A t
  let w := compactTailRunTraceExponent k r D*B.size+1
  have hp := compact_tail_source_products k r D v A B hB hv hA t ht
  have hl := tabulate_bound
    (fun j : Fin k => table (fun i l => dot
      (fun h => A[j][i][h]) (fun h => Y[h][l]) (List.finRange r)))
    (r^2*dotWorkCap r w) (fun j => table_bound _ _ (fun i l => by
      simpa only [compactTailLeftSource] using (hp.2.1 j i l).2))
  have hm := tabulate_bound
    (fun j : Fin k => table (fun i l => dot
      (fun h => (compactTailStepLeftTables A Y)[j][i][h])
      (fun h => (compactTailStepAdjTables A)[j][h][l]) (List.finRange r)))
    (r^2*dotWorkCap r w) (fun j => table_bound _ _ (fun i l => by
      simpa only [compactTailTermSource] using (hp.2.2 j i l).2))
  have hn := table_bound
    (fun i l : Fin r => GaussianStructural.sum
      (fun j => (compactTailStepTermTables A Y)[j][i][l]) (List.finRange k))
    (sumWorkCap k w) (fun i l => by
      simpa only [compactTailLetterSource] using
        (compact_tail_source_letter k r D v A B hB hv hA t ht i l).2)
  change (lefts A Y).cells ≤ (lefts A Y).work ∧
    (lefts A Y).work ≤ k*(r^2*dotWorkCap r w) at hl
  change (products (compactTailStepLeftTables A Y) (compactTailStepAdjTables A)).cells ≤
    (products (compactTailStepLeftTables A Y) (compactTailStepAdjTables A)).work ∧
    (products (compactTailStepLeftTables A Y) (compactTailStepAdjTables A)).work ≤
      k*(r^2*dotWorkCap r w) at hm
  change (letters (compactTailStepTermTables A Y)).cells ≤
    (letters (compactTailStepTermTables A Y)).work ∧
    (letters (compactTailStepTermTables A Y)).work ≤ r^2*sumWorkCap k w at hn
  change (step A (compactTailStepAdjTables A) Y).cells ≤
    (step A (compactTailStepAdjTables A) Y).work ∧
    (step A (compactTailStepAdjTables A) Y).work ≤ stepWorkCap k r w
  dsimp only [step]
  simp only [lefts_value,products_value]
  constructor
  · omega
  · calc
      _ ≤ k*(r^2*dotWorkCap r w)+k*(r^2*dotWorkCap r w)+r^2*sumWorkCap k w := by omega
      _ = _ := by unfold stepWorkCap; ring

theorem tailAdd_bound {r : ℕ} (X Y : GaussianRationalTable r) (w : ℕ)
    (hx : ∀ i l : Fin r, (compactGaussianHeight X[i][l]).size ≤ w)
    (hy : ∀ i l : Fin r, (compactGaussianHeight Y[i][l]).size ≤ w) :
    (tailAdd X Y).cells ≤ (tailAdd X Y).work ∧
    (tailAdd X Y).work ≤ r^2*GaussianStructural.workCap w :=
  table_bound _ _ (fun i l => add_bound _ _ w (hx i l) (hy i l))

end QuantumAlgorithmResearch.MultivarNorm.CompactTailShared
