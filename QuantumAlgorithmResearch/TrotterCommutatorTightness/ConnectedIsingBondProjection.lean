import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingPathGeometry
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! The actual bond square is an interior-coordinate projection. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

def bondProjection (n : ℕ) : SingleParticle n :=
  ∑ e : Fin (n-1),
    (Matrix.single (edgeLeft e,true) (edgeLeft e,true) 1 +
      Matrix.single (edgeRight e,false) (edgeRight e,false) 1)

theorem bondMatrix_square_projection (n : ℕ) :
    (bondMatrix n)^2 = (-4 : ℝ) • bondProjection n := by
  let F (e : Fin (n-1)) := plane (edgeLeft e,true) (edgeRight e,false)
  have hcross (e f : Fin (n-1)) (hef : e ≠ f) : F e*F f=0 := by
    apply plane_mul_zero_of_disjoint
    · intro h
      apply hef
      apply Fin.ext
      exact congrArg (fun p : MajoranaIndex n => p.1.val) h
    · simp
    · simp
    · intro h
      apply hef
      apply Fin.ext
      have hh := congrArg (fun p : MajoranaIndex n => p.1.val) h
      change e.val+1=f.val+1 at hh
      omega
  have hsq : (∑ e, F e)*(∑ e, F e) = ∑ e, F e*F e := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.mul_sum]
    apply Finset.sum_eq_single e
    · intro f _ hfe
      exact hcross e f hfe.symm
    · simp
  change (∑ e, F e)^2 = _
  rw [pow_two,hsq,bondProjection,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact plane_square (edgeLeft e,true) (edgeRight e,false) (by simp)

theorem bondMatrix_square_trace (n : ℕ) :
    trace ((bondMatrix n)^2) = (-8 : ℝ)*(n-1 : ℕ) := by
  rw [bondMatrix_square_projection,trace_smul]
  simp [bondProjection,trace_sum,trace_add,trace_single_eq_same,smul_eq_mul]
  ring

theorem edgeLeft_hit_sum {n : ℕ} (j : Fin n) (c : ℝ) :
    (∑ e : Fin (n-1), if j=edgeLeft e then c else 0) =
      if j.val+1 < n then c else 0 := by
  by_cases h : j.val+1 < n
  · let e0 : Fin (n-1) := ⟨j.val,by omega⟩
    have he (e : Fin (n-1)) : j=edgeLeft e ↔ e=e0 := by
      constructor
      · intro hp
        apply Fin.ext
        exact (congrArg Fin.val hp).symm
      · intro hp
        subst e
        apply Fin.ext
        rfl
    simp only [he,h,if_true]
    simp
  · have he (e : Fin (n-1)) : j ≠ edgeLeft e := by
      intro hp
      have ht := e.isLt
      have hv := congrArg Fin.val hp
      change j.val=e.val at hv
      omega
    simp [he,h]

theorem edgeRight_hit_sum {n : ℕ} (j : Fin n) (c : ℝ) :
    (∑ e : Fin (n-1), if j=edgeRight e then c else 0) =
      if 0 < j.val then c else 0 := by
  by_cases h : 0 < j.val
  · let e0 : Fin (n-1) := ⟨j.val-1,by omega⟩
    have he (e : Fin (n-1)) : j=edgeRight e ↔ e=e0 := by
      constructor
      · intro hp
        apply Fin.ext
        have hv := congrArg Fin.val hp
        change j.val=e.val+1 at hv
        dsimp [e0]
        omega
      · intro hp
        subst e
        apply Fin.ext
        dsimp [edgeRight,e0]
        omega
    simp only [he,h,if_true]
    simp
  · have he (e : Fin (n-1)) : j ≠ edgeRight e := by
      intro hp
      have hv := congrArg Fin.val hp
      change j.val=e.val+1 at hv
      omega
    simp [he,h]

#print axioms bondMatrix_square_projection
#print axioms bondMatrix_square_trace
#print axioms edgeLeft_hit_sum
#print axioms edgeRight_hit_sum
end TrotterConnectedIsingResearch
