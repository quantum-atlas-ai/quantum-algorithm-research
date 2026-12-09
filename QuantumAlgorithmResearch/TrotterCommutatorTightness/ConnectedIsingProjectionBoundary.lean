import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingBondProjection
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Explicit boundary coordinates of the genuine open-chain projection. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem bondProjection_diagonal (n : ℕ) :
    bondProjection n = Matrix.diagonal (fun p : MajoranaIndex n =>
      if p.2 then (if p.1.val+1 < n then 1 else 0) else
        (if 0 < p.1.val then 1 else 0)) := by
  ext ⟨j,b⟩ ⟨k,c⟩
  cases b <;> cases c
  · by_cases h : j=k
    · subst k
      simpa only [bondProjection,Matrix.sum_apply,Matrix.add_apply,Matrix.single,
        Matrix.diagonal,Matrix.of_apply,Prod.fst,Prod.snd,Prod.mk.injEq,Bool.true_eq_false,Bool.false_eq_true,
        and_true,and_false,false_and,true_and,and_self,if_false,if_true,
        zero_add,add_zero,eq_self,eq_comm] using
        edgeRight_hit_sum j 1
    · have hz (e : Fin (n-1)) : ¬(edgeRight e=j ∧ edgeRight e=k) := by
        rintro ⟨hj,hk⟩
        exact h (hj.symm.trans hk)
      simp [bondProjection,Matrix.sum_apply,Matrix.single,Matrix.diagonal,h,hz]
  · simp [bondProjection,Matrix.sum_apply,Matrix.single,Matrix.diagonal]
  · simp [bondProjection,Matrix.sum_apply,Matrix.single,Matrix.diagonal]
  · by_cases h : j=k
    · subst k
      simpa only [bondProjection,Matrix.sum_apply,Matrix.add_apply,Matrix.single,
        Matrix.diagonal,Matrix.of_apply,Prod.fst,Prod.snd,Prod.mk.injEq,Bool.true_eq_false,Bool.false_eq_true,
        and_true,and_false,false_and,true_and,and_self,if_false,if_true,
        zero_add,add_zero,eq_self,eq_comm] using
        edgeLeft_hit_sum j 1
    · have hz (e : Fin (n-1)) : ¬(edgeLeft e=j ∧ edgeLeft e=k) := by
        rintro ⟨hj,hk⟩
        exact h (hj.symm.trans hk)
      simp [bondProjection,Matrix.sum_apply,Matrix.single,Matrix.diagonal,h,hz]

theorem bondProjection_boundary (m : ℕ) :
    bondProjection (m+2) = (1 : SingleParticle (m+2)) -
      Matrix.single (0,false) (0,false) 1 -
      Matrix.single (Fin.last (m+1),true) (Fin.last (m+1),true) 1 := by
  rw [bondProjection_diagonal]
  ext ⟨j,b⟩ ⟨k,c⟩
  cases b <;> cases c <;>
    simp [Matrix.diagonal,Matrix.single,Matrix.one_apply,Fin.ext_iff,Prod.mk.injEq]
  all_goals split_ifs <;> simp_all <;> omega

private theorem trace_two_coordinate_projections {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (p q : I) :
    trace (A*Matrix.single p p 1*A*Matrix.single q q 1) = A q p*A p q := by
  rw [Matrix.trace_mul_single]
  simp [Matrix.mul_apply,Matrix.single,ite_and]

theorem field_projection_trace (m : ℕ) :
    trace (fieldMatrix (m+2)*bondProjection (m+2)*
      fieldMatrix (m+2)*bondProjection (m+2)) = (-8 : ℝ)*m := by
  let A := fieldMatrix (m+2)
  let p : MajoranaIndex (m+2) := (0,false)
  let q : MajoranaIndex (m+2) := (Fin.last (m+1),true)
  have hAA : A^2 = (-4 : ℝ) • (1 : SingleParticle (m+2)) := fieldMatrix_square _
  have hp : A p p=0 := fieldMatrix_ff _ _
  have hq : A q q=0 := fieldMatrix_tt _ _
  have hpq : A p q=0 := by
    dsimp [A,p,q]
    rw [fieldMatrix_ft]
    simp [Fin.ext_iff]
  have hqp : A q p=0 := by
    dsimp [A,p,q]
    rw [fieldMatrix_tf]
    simp [Fin.ext_iff]
  have hs (r : MajoranaIndex (m+2)) : trace (A^2*Matrix.single r r 1) = -4 := by
    rw [hAA]
    simp
  have ht (r : MajoranaIndex (m+2)) : trace (A*Matrix.single r r 1*A) = -4 := by
    rw [trace_mul_cycle,←pow_two]
    exact hs r
  have hdim : trace (A^2) = (-8 : ℝ)*(m+2) := by
    rw [hAA,trace_smul]
    simp [Matrix.trace_one,MajoranaIndex,smul_eq_mul]
    ring
  change trace (A*bondProjection (m+2)*A*bondProjection (m+2)) = _
  rw [bondProjection_boundary]
  change trace (A*(1-Matrix.single p p 1-Matrix.single q q 1)*A*
    (1-Matrix.single p p 1-Matrix.single q q 1)) = _
  simp only [mul_sub,sub_mul,mul_one,trace_sub,
    trace_two_coordinate_projections,hp,hq,hpq,hqp,mul_zero,sub_zero]
  rw [←pow_two,hs,hs,ht,ht,hdim]
  ring

#print axioms bondProjection_diagonal
#print axioms bondProjection_boundary
#print axioms field_projection_trace
end TrotterConnectedIsingResearch
