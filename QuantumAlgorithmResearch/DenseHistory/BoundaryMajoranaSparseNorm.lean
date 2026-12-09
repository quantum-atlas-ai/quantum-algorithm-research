import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseGenerator
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.HhlAlgorithms.GridExactHHL

/-!
The actual generated column matrix has real L2 operator norm at most the
Python bound B=2*maxAbs(fields)+2*maxAbs(bonds). Actual finite incidence gives
row absolute sums; actual antisymmetry gives columns. A real squared Schur
argument then supplies the complete operator bound, without a dimension
factor, gap, inverse, nonzero-coupling or caller row/column certificate.

Generic finite-sum/Schur helpers have explicit mathematical hypotheses;
the final realMatrix_norm_le_B discharges all of them from the actual input.
No numerical ODE error, precision schedule or CPU theorem is asserted.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseNorm

open Matrix BoundaryMajoranaAlgebra
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem sum_indicator_le {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Prop) [DecidablePred P] (c : ℝ) (hc : 0 ≤ c)
    (hunique : ∀ i j, P i → P j → i=j) :
    (∑ i, if P i then c else 0) ≤ c := by
  by_cases he : ∃ i, P i
  · obtain ⟨a, ha⟩ := he
    have hs : (∑ i, if P i then c else 0) = c := by
      rw [Finset.sum_eq_single a]
      · exact if_pos ha
      · intro i _ hia
        exact if_neg (fun hi => hia (hunique i a hi ha))
      · intro h
        exact (h (Finset.mem_univ a)).elim
    rw [hs]
  · have hs : (∑ i, if P i then c else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (fun hi => he ⟨i,hi⟩)
    rw [hs]
    exact hc

private theorem maxAbs_nonneg_real (v : Array ℚ) :
    0 ≤ (BoundaryMajoranaSparseGenerator.maxAbs v : ℝ) := by
  exact_mod_cast BoundaryMajoranaSparseGenerator.maxAbs_nonneg v

private theorem field_twice_bound (x : BoundaryMajoranaSparseGenerator.Input) (j : ℕ) :
    |((2*BoundaryMajoranaSparseGenerator.field x j : ℚ) : ℝ)| ≤
      2*(BoundaryMajoranaSparseGenerator.maxAbs x.fields : ℝ) := by
  have hf := (Rat.cast_le (K := ℝ)).mpr (BoundaryMajoranaSparseGenerator.field_bound x j)
  push_cast at hf ⊢
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hf (by norm_num)

private theorem bond_twice_bound (x : BoundaryMajoranaSparseGenerator.Input) (j : ℕ) :
    |((2*BoundaryMajoranaSparseGenerator.bond x j : ℚ) : ℝ)| ≤
      2*(BoundaryMajoranaSparseGenerator.maxAbs x.bonds : ℝ) := by
  have hf := (Rat.cast_le (K := ℝ)).mpr (BoundaryMajoranaSparseGenerator.bond_bound x j)
  push_cast at hf ⊢
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hf (by norm_num)

private theorem ab_bound (x : BoundaryMajoranaSparseGenerator.Input)
    (j k : Fin (BoundaryMajoranaSparseGenerator.n x)) :
    |(BoundaryMajoranaSparseGenerator.pairEntry x (j,false) (k,true) : ℝ)| ≤
      (if k=j then 2*(BoundaryMajoranaSparseGenerator.maxAbs x.fields : ℝ) else 0)+
      (if k.val+1=j.val then 2*(BoundaryMajoranaSparseGenerator.maxAbs x.bonds : ℝ) else 0) := by
  by_cases he : k=j
  · subst k
    have hn : j.val+1 ≠ j.val := by omega
    simpa [BoundaryMajoranaSparseGenerator.pairEntry, hn] using field_twice_bound x j.val
  · by_cases hn : k.val+1=j.val
    · simpa [BoundaryMajoranaSparseGenerator.pairEntry, he, hn] using bond_twice_bound x k.val
    · simp [BoundaryMajoranaSparseGenerator.pairEntry, he, hn]

private theorem ba_bound (x : BoundaryMajoranaSparseGenerator.Input)
    (j k : Fin (BoundaryMajoranaSparseGenerator.n x)) :
    |(BoundaryMajoranaSparseGenerator.pairEntry x (j,true) (k,false) : ℝ)| ≤
      (if k=j then 2*(BoundaryMajoranaSparseGenerator.maxAbs x.fields : ℝ) else 0)+
      (if j.val+1=k.val then 2*(BoundaryMajoranaSparseGenerator.maxAbs x.bonds : ℝ) else 0) := by
  by_cases he : k=j
  · subst k
    have hn : j.val+1 ≠ j.val := by omega
    simpa [BoundaryMajoranaSparseGenerator.pairEntry, hn] using field_twice_bound x j.val
  · by_cases hn : j.val+1=k.val
    · simpa [BoundaryMajoranaSparseGenerator.pairEntry, he, hn] using bond_twice_bound x j.val
    · simp [BoundaryMajoranaSparseGenerator.pairEntry, he, hn]

theorem pair_row_abs_sum (x : BoundaryMajoranaSparseGenerator.Input)
    (u : MajoranaIndex (BoundaryMajoranaSparseGenerator.n x)) :
    (∑ v, |(BoundaryMajoranaSparseGenerator.pairEntry x u v : ℝ)|) ≤
      (BoundaryMajoranaSparseGenerator.B x : ℝ) := by
  rcases u with ⟨j,b⟩
  have hf : (∑ k : Fin (BoundaryMajoranaSparseGenerator.n x),
      if k=j then 2*(BoundaryMajoranaSparseGenerator.maxAbs x.fields : ℝ) else 0) ≤
        2*(BoundaryMajoranaSparseGenerator.maxAbs x.fields : ℝ) :=
    sum_indicator_le (fun k => k=j) _
      (mul_nonneg (by norm_num) (maxAbs_nonneg_real x.fields))
      (fun k l hk hl => hk.trans hl.symm)
  cases b
  · have hj : (∑ k : Fin (BoundaryMajoranaSparseGenerator.n x),
        if k.val+1=j.val then 2*(BoundaryMajoranaSparseGenerator.maxAbs x.bonds : ℝ) else 0) ≤
          2*(BoundaryMajoranaSparseGenerator.maxAbs x.bonds : ℝ) :=
      sum_indicator_le (fun k : Fin (BoundaryMajoranaSparseGenerator.n x) => k.val+1=j.val) _
        (mul_nonneg (by norm_num) (maxAbs_nonneg_real x.bonds))
        (fun k l hk hl => Fin.ext (by omega))
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ k : Fin (BoundaryMajoranaSparseGenerator.n x),
          ((if k=j then 2*(BoundaryMajoranaSparseGenerator.maxAbs x.fields : ℝ) else 0)+
           (if k.val+1=j.val then 2*(BoundaryMajoranaSparseGenerator.maxAbs x.bonds : ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro k _
        simpa only [Fintype.sum_bool, BoundaryMajoranaSparseGenerator.pairEntry,
          Rat.cast_zero, abs_zero, zero_add, add_zero] using ab_bound x j k
      _ ≤ 2*(BoundaryMajoranaSparseGenerator.maxAbs x.fields : ℝ)+
          2*(BoundaryMajoranaSparseGenerator.maxAbs x.bonds : ℝ) := by
        rw [Finset.sum_add_distrib]
        exact add_le_add hf hj
      _ = (BoundaryMajoranaSparseGenerator.B x : ℝ) := by
        simp only [BoundaryMajoranaSparseGenerator.B, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  · have hj : (∑ k : Fin (BoundaryMajoranaSparseGenerator.n x),
        if j.val+1=k.val then 2*(BoundaryMajoranaSparseGenerator.maxAbs x.bonds : ℝ) else 0) ≤
          2*(BoundaryMajoranaSparseGenerator.maxAbs x.bonds : ℝ) :=
      sum_indicator_le (fun k : Fin (BoundaryMajoranaSparseGenerator.n x) => j.val+1=k.val) _
        (mul_nonneg (by norm_num) (maxAbs_nonneg_real x.bonds))
        (fun k l hk hl => Fin.ext (by omega))
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ k : Fin (BoundaryMajoranaSparseGenerator.n x),
          ((if k=j then 2*(BoundaryMajoranaSparseGenerator.maxAbs x.fields : ℝ) else 0)+
           (if j.val+1=k.val then 2*(BoundaryMajoranaSparseGenerator.maxAbs x.bonds : ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro k _
        simpa only [Fintype.sum_bool, BoundaryMajoranaSparseGenerator.pairEntry,
          Rat.cast_zero, abs_zero, zero_add, add_zero] using ba_bound x j k
      _ ≤ 2*(BoundaryMajoranaSparseGenerator.maxAbs x.fields : ℝ)+
          2*(BoundaryMajoranaSparseGenerator.maxAbs x.bonds : ℝ) := by
        rw [Finset.sum_add_distrib]
        exact add_le_add hf hj
      _ = (BoundaryMajoranaSparseGenerator.B x : ℝ) := by
        simp only [BoundaryMajoranaSparseGenerator.B, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]

theorem pairEntry_skew (x : BoundaryMajoranaSparseGenerator.Input)
    (u v : MajoranaIndex (BoundaryMajoranaSparseGenerator.n x)) :
    BoundaryMajoranaSparseGenerator.pairEntry x u v = -BoundaryMajoranaSparseGenerator.pairEntry x v u := by
  rcases u with ⟨j,b⟩
  rcases v with ⟨k,c⟩
  cases b <;> cases c
  · simp [BoundaryMajoranaSparseGenerator.pairEntry]
  · by_cases he : j=k
    · subst k; simp [BoundaryMajoranaSparseGenerator.pairEntry]
    · simp [BoundaryMajoranaSparseGenerator.pairEntry, he, Ne.symm he]
  · by_cases he : j=k
    · subst k; simp [BoundaryMajoranaSparseGenerator.pairEntry]
    · simp [BoundaryMajoranaSparseGenerator.pairEntry, he, Ne.symm he]
  · simp [BoundaryMajoranaSparseGenerator.pairEntry]

theorem pair_col_abs_sum (x : BoundaryMajoranaSparseGenerator.Input)
    (v : MajoranaIndex (BoundaryMajoranaSparseGenerator.n x)) :
    (∑ u, |(BoundaryMajoranaSparseGenerator.pairEntry x u v : ℝ)|) ≤
      (BoundaryMajoranaSparseGenerator.B x : ℝ) := by
  have he (u) : |(BoundaryMajoranaSparseGenerator.pairEntry x u v : ℝ)| =
      |(BoundaryMajoranaSparseGenerator.pairEntry x v u : ℝ)| := by
    rw [pairEntry_skew]
    simp only [Rat.cast_neg, abs_neg]
  simpa only [he] using pair_row_abs_sum x v

theorem realMatrix_row_abs_sum (x : BoundaryMajoranaSparseGenerator.Input)
    (i : Fin (2*BoundaryMajoranaSparseGenerator.n x)) :
    (∑ j, |BoundaryMajoranaSparseGenerator.realMatrix x i j|) ≤
      (BoundaryMajoranaSparseGenerator.B x : ℝ) := by
  let e := BoundaryMajoranaArrayNorm.interleavedEquiv (BoundaryMajoranaSparseGenerator.n x)
  have he (v) : BoundaryMajoranaSparseGenerator.realMatrix x i (e v) =
      (BoundaryMajoranaSparseGenerator.pairEntry x (e.symm i) v : ℝ) := by
    have hh := BoundaryMajoranaSparseGenerator.tableEntry_interleaved x (e.symm i) v
    change (BoundaryMajoranaSparseGenerator.tableEntry x i (e v) : ℝ) = _
    simpa only [e, Equiv.apply_symm_apply] using congrArg (fun q : ℚ => (q : ℝ)) hh
  rw [← e.sum_comp (fun j => |BoundaryMajoranaSparseGenerator.realMatrix x i j|)]
  simpa only [he] using pair_row_abs_sum x (e.symm i)

theorem realMatrix_col_abs_sum (x : BoundaryMajoranaSparseGenerator.Input)
    (j : Fin (2*BoundaryMajoranaSparseGenerator.n x)) :
    (∑ i, |BoundaryMajoranaSparseGenerator.realMatrix x i j|) ≤
      (BoundaryMajoranaSparseGenerator.B x : ℝ) := by
  let e := BoundaryMajoranaArrayNorm.interleavedEquiv (BoundaryMajoranaSparseGenerator.n x)
  have he (u) : BoundaryMajoranaSparseGenerator.realMatrix x (e u) j =
      (BoundaryMajoranaSparseGenerator.pairEntry x u (e.symm j) : ℝ) := by
    have hh := BoundaryMajoranaSparseGenerator.tableEntry_interleaved x u (e.symm j)
    change (BoundaryMajoranaSparseGenerator.tableEntry x (e u) j : ℝ) = _
    simpa only [e, Equiv.apply_symm_apply] using congrArg (fun q : ℚ => (q : ℝ)) hh
  rw [← e.sum_comp (fun i => |BoundaryMajoranaSparseGenerator.realMatrix x i j|)]
  simpa only [he] using pair_col_abs_sum x (e.symm j)

/-- Real squared Schur bound. This generic helper is fully instantiated below. -/
theorem real_schur {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hrow : ∀ i, (∑ j, |A i j|) ≤ C) (hcol : ∀ j, (∑ i, |A i j|) ≤ C) : ‖A‖ ≤ C := by
  have hvec (v : I → ℝ) : (∑ i, (A*ᵥv) i^2) ≤ C^2*(∑ i, v i^2) := by
    have hsq (i : I) : (A*ᵥv) i^2 ≤ C*(∑ j, |A i j| *v j^2) := by
      have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset I)
        (r := fun j => A i j*v j) (f := fun j => |A i j|) (g := fun j => |A i j| *v j^2)
        (fun j _ => abs_nonneg _) (fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (fun j _ => by
          have he : (A i j*v j)^2 = |A i j| *(|A i j| *v j^2) := by
            rw [mul_pow, ← sq_abs (A i j)]
            ring
          exact he.le)
      calc
        _ ≤ (∑ j, |A i j|)*(∑ j, |A i j| *v j^2) := by
          simpa only [Matrix.mulVec, dotProduct] using hs
        _ ≤ C*(∑ j, |A i j| *v j^2) := mul_le_mul_of_nonneg_right (hrow i)
          (Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
    calc
      _ ≤ ∑ i, C*(∑ j, |A i j| *v j^2) := Finset.sum_le_sum (fun i _ => hsq i)
      _ = C*(∑ j, (∑ i, |A i j|)*v j^2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ ≤ C*(∑ j, C*v j^2) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _))) hC
      _ = C^2*(∑ j, v j^2) := by rw [← Finset.mul_sum]; ring
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  change ‖(WithLp.toLp 2 (A*ᵥWithLp.ofLp v) : EuclideanSpace ℝ I)‖ ≤ C*‖v‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact hvec (WithLp.ofLp v)

/-- Actual finite input only: both row and column bounds are derived above. -/
theorem realMatrix_norm_le_B (x : BoundaryMajoranaSparseGenerator.Input) :
    ‖BoundaryMajoranaSparseGenerator.realMatrix x‖ ≤ (BoundaryMajoranaSparseGenerator.B x : ℝ) := by
  apply real_schur _ _
  · exact_mod_cast BoundaryMajoranaSparseGenerator.B_nonneg x
  · exact realMatrix_row_abs_sum x
  · exact realMatrix_col_abs_sum x

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseNorm
