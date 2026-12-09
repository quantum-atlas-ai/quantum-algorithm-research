import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingGroupedNorms
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Exact local entries of the open-chain real action. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem fieldMatrix_ff {n : ℕ} (j k : Fin n) :
    fieldMatrix n (j,false) (k,false) = 0 := by
  simp [fieldMatrix, Matrix.sum_apply, plane]

theorem fieldMatrix_tt {n : ℕ} (j k : Fin n) :
    fieldMatrix n (j,true) (k,true) = 0 := by
  simp [fieldMatrix, Matrix.sum_apply, plane]

theorem fieldMatrix_ft {n : ℕ} (j k : Fin n) :
    fieldMatrix n (j,false) (k,true) = if j=k then -2 else 0 := by
  simp [fieldMatrix, Matrix.sum_apply, plane, ite_and, eq_comm]

theorem fieldMatrix_tf {n : ℕ} (j k : Fin n) :
    fieldMatrix n (j,true) (k,false) = if j=k then 2 else 0 := by
  simp [fieldMatrix, Matrix.sum_apply, plane, ite_and, eq_comm]

private theorem bond_hit_sum {n : ℕ} (j k : Fin n) (c : ℝ) :
    (∑ e : Fin (n-1), if j=edgeLeft e ∧ k=edgeRight e then c else 0) =
      if j.val+1=k.val then c else 0 := by
  by_cases h : j.val+1=k.val
  · let e0 : Fin (n-1) := ⟨j.val, by omega⟩
    have he (e : Fin (n-1)) :
        (j=edgeLeft e ∧ k=edgeRight e) ↔ e=e0 := by
      constructor
      · intro hp
        apply Fin.ext
        exact (congrArg Fin.val hp.1).symm
      · intro hp
        subst e
        constructor
        · apply Fin.ext; rfl
        · apply Fin.ext; exact h.symm
    simp only [he, h, if_true]
    simp
  · have he (e : Fin (n-1)) : ¬(j=edgeLeft e ∧ k=edgeRight e) := by
      intro hp
      apply h
      rw [hp.1, hp.2]
      rfl
    simp [he, h]

theorem bondMatrix_ff {n : ℕ} (j k : Fin n) :
    bondMatrix n (j,false) (k,false) = 0 := by
  simp [bondMatrix, Matrix.sum_apply, plane]

theorem bondMatrix_tt {n : ℕ} (j k : Fin n) :
    bondMatrix n (j,true) (k,true) = 0 := by
  simp [bondMatrix, Matrix.sum_apply, plane]

theorem bondMatrix_tf {n : ℕ} (j k : Fin n) :
    bondMatrix n (j,true) (k,false) = if j.val+1=k.val then -2 else 0 := by
  simpa only [bondMatrix, Matrix.sum_apply, plane, Prod.mk.injEq,
    Bool.true_eq_false, Bool.false_eq_true, and_false, and_true, if_false,
    add_zero] using bond_hit_sum j k (-2)

theorem bondMatrix_ft {n : ℕ} (j k : Fin n) :
    bondMatrix n (j,false) (k,true) = if k.val+1=j.val then 2 else 0 := by
  simpa only [bondMatrix, Matrix.sum_apply, plane, Prod.mk.injEq,
    Bool.true_eq_false, Bool.false_eq_true, and_false, and_true, if_false,
    false_and, true_and, zero_add, and_comm] using bond_hit_sum k j 2

theorem fieldMatrix_mul_false {n : ℕ} (M : SingleParticle n)
    (j : Fin n) (q : MajoranaIndex n) :
    (fieldMatrix n*M) (j,false) q = -2*M (j,true) q := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type,
    fieldMatrix_ff, fieldMatrix_ft, ite_mul]

theorem fieldMatrix_mul_true {n : ℕ} (M : SingleParticle n)
    (j : Fin n) (q : MajoranaIndex n) :
    (fieldMatrix n*M) (j,true) q = 2*M (j,false) q := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type,
    fieldMatrix_tt, fieldMatrix_tf, ite_mul]

theorem fieldMatrix_square (n : ℕ) : (fieldMatrix n)^2 = (-4 : ℝ) • (1 : SingleParticle n) := by
  ext ⟨j,b⟩ ⟨k,c⟩
  rw [pow_two]
  cases b <;> cases c <;>
    norm_num [fieldMatrix_mul_false, fieldMatrix_mul_true, fieldMatrix_ff,
      fieldMatrix_ft, fieldMatrix_tf, fieldMatrix_tt, Matrix.one_apply, Prod.mk.injEq]

theorem field_bond_ff {n : ℕ} (j k : Fin n) :
    (fieldMatrix n*bondMatrix n) (j,false) (k,false) =
      if j.val+1=k.val then 4 else 0 := by
  rw [fieldMatrix_mul_false,bondMatrix_tf]
  split_ifs <;> norm_num

theorem field_bond_tt {n : ℕ} (j k : Fin n) :
    (fieldMatrix n*bondMatrix n) (j,true) (k,true) =
      if k.val+1=j.val then 4 else 0 := by
  rw [fieldMatrix_mul_true,bondMatrix_ft]
  split_ifs <;> norm_num

theorem field_bond_ft {n : ℕ} (j k : Fin n) :
    (fieldMatrix n*bondMatrix n) (j,false) (k,true) = 0 := by
  rw [fieldMatrix_mul_false,bondMatrix_tt]
  norm_num

theorem field_bond_tf {n : ℕ} (j k : Fin n) :
    (fieldMatrix n*bondMatrix n) (j,true) (k,false) = 0 := by
  rw [fieldMatrix_mul_true,bondMatrix_ff]
  norm_num

def DirectedMajoranaPath {n : ℕ} (m : ℕ) (p q : MajoranaIndex n) : Prop :=
  p.2=q.2 ∧ if p.2 then q.1.val+m=p.1.val else p.1.val+m=q.1.val

theorem field_bond_path {n : ℕ} (p q : MajoranaIndex n)
    (h : (fieldMatrix n*bondMatrix n) p q ≠ 0) : DirectedMajoranaPath 1 p q := by
  rcases p with ⟨j,b⟩
  rcases q with ⟨k,c⟩
  cases b <;> cases c <;>
    simp_all [field_bond_ff,field_bond_ft,field_bond_tf,field_bond_tt,DirectedMajoranaPath]

theorem field_bond_power_path (n m : ℕ) (p q : MajoranaIndex n)
    (h : ((fieldMatrix n*bondMatrix n)^m) p q ≠ 0) : DirectedMajoranaPath m p q := by
  induction m generalizing p q with
  | zero =>
    have hp : p=q := by simpa [Matrix.one_apply] using h
    subst q
    rcases p with ⟨j,b⟩
    cases b <;> simp [DirectedMajoranaPath]
  | succ m ih =>
    rw [pow_succ,Matrix.mul_apply] at h
    obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hp := ih p r (mul_ne_zero_iff.mp hr).1
    have hq := field_bond_path r q (mul_ne_zero_iff.mp hr).2
    rcases p with ⟨j,b⟩
    rcases r with ⟨k,c⟩
    rcases q with ⟨l,d⟩
    cases b <;> cases c <;> cases d <;>
      simp_all [DirectedMajoranaPath] <;> omega

theorem field_bond_power_trace (n m : ℕ) (hm : 0 < m) :
    Matrix.trace ((fieldMatrix n*bondMatrix n)^m) = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  by_contra hn
  have h := field_bond_power_path n m p p hn
  rcases p with ⟨j,b⟩
  cases b <;> simp [DirectedMajoranaPath] at h <;> omega

#print axioms fieldMatrix_ff
#print axioms fieldMatrix_tt
#print axioms fieldMatrix_ft
#print axioms fieldMatrix_tf
#print axioms fieldMatrix_mul_false
#print axioms fieldMatrix_mul_true
#print axioms fieldMatrix_square
#print axioms bondMatrix_ff
#print axioms bondMatrix_tt
#print axioms bondMatrix_ft
#print axioms bondMatrix_tf
#print axioms field_bond_ff
#print axioms field_bond_tt
#print axioms field_bond_ft
#print axioms field_bond_tf
#print axioms field_bond_path
#print axioms field_bond_power_path
#print axioms field_bond_power_trace
end TrotterConnectedIsingResearch
