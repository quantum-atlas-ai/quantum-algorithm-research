import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.RealMatrixCoordinates
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingOrthogonal
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Exact regrouping of the original real Suzuki product. These are product
identities; the original uncompressed list and its visits remain the program. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator


theorem realExpProduct_append {n : ℕ} (xs ys : List (SingleParticle n)) (h : ℝ) :
    realExpProduct (xs++ys) h = realExpProduct xs h * realExpProduct ys h := by
  simp only [realExpProduct, List.map_append, List.prod_append]

theorem realExpProduct_map_smul {n : ℕ} (xs : List (SingleParticle n)) (h c : ℝ) :
    realExpProduct (xs.map (fun K => c • K)) h = realExpProduct xs (h*c) := by
  simp only [realExpProduct, List.map_map, Function.comp_def, smul_smul]

theorem realExpProduct_commuting {n : ℕ} (xs : List (SingleParticle n)) (h : ℝ)
    (hc : ∀ A ∈ xs, ∀ B ∈ xs, Commute A B) :
    realExpProduct xs h = NormedSpace.exp (h • xs.sum) := by
  induction xs with
  | nil => simp [realExpProduct]
  | cons A xs ih =>
    have ht : ∀ B ∈ xs, ∀ C ∈ xs, Commute B C := by
      intro B hb C hd
      exact hc B (List.mem_cons_of_mem _ hb) C (List.mem_cons_of_mem _ hd)
    have hA : Commute A xs.sum := Commute.list_sum_right A xs (fun B hb =>
      hc A List.mem_cons_self B (List.mem_cons_of_mem _ hb))
    have hscaled : Commute (h • A) (h • xs.sum) := (hA.smul_left h).smul_right h
    change NormedSpace.exp (h • A) * realExpProduct xs h = _
    rw [ih ht, List.sum_cons, smul_add]
    exact (NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hscaled
      (by simp [NormedSpace.expSeries_radius_eq_top])
      (by simp [NormedSpace.expSeries_radius_eq_top])).symm

theorem plane_eq_singles {n : ℕ} (p q : MajoranaIndex n) :
    plane p q = (-2 : ℝ) • Matrix.single p q 1 + (2 : ℝ) • Matrix.single q p 1 := by
  ext a b
  change (if a=p ∧ b=q then (-2 : ℝ) else 0) + (if a=q ∧ b=p then 2 else 0) =
    -2*(if p=a ∧ q=b then 1 else 0) + 2*(if q=a ∧ p=b then 1 else 0)
  by_cases h1 : a=p <;> by_cases h2 : b=q <;> by_cases h3 : a=q <;> by_cases h4 : b=p <;>
    simp_all [eq_comm]

theorem plane_mul_zero_of_disjoint {n : ℕ} (p q r s : MajoranaIndex n)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    plane p q * plane r s = 0 := by
  rw [plane_eq_singles, plane_eq_singles]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.single_mul_single_of_ne (1 : ℝ) p q r hqr 1,
    Matrix.single_mul_single_of_ne (1 : ℝ) p q s hqs 1,
    Matrix.single_mul_single_of_ne (1 : ℝ) q p r hpr 1,
    Matrix.single_mul_single_of_ne (1 : ℝ) q p s hps 1, smul_zero, add_zero]

theorem plane_commute_of_disjoint {n : ℕ} (p q r s : MajoranaIndex n)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) :
    Commute (plane p q) (plane r s) := by
  change plane p q * plane r s = plane r s * plane p q
  rw [plane_mul_zero_of_disjoint p q r s hpr hps hqr hqs,
    plane_mul_zero_of_disjoint r s p q hpr.symm hqr.symm hps.symm hqs.symm]

theorem field_planes_commute {n : ℕ} (j k : Fin n) :
    Commute (plane (j,false) (j,true)) (plane (k,false) (k,true)) := by
  by_cases hjk : j=k
  · subst k; exact Commute.refl _
  apply plane_commute_of_disjoint <;> intro h <;> exact hjk (congrArg Prod.fst h)

theorem bond_planes_commute {n : ℕ} (e f : Fin (n-1)) :
    Commute (plane (edgeLeft e,true) (edgeRight e,false))
      (plane (edgeLeft f,true) (edgeRight f,false)) := by
  by_cases hef : e=f
  · subst f; exact Commute.refl _
  apply plane_commute_of_disjoint
  · intro h
    apply hef
    apply Fin.ext
    have hh := congrArg (fun p : MajoranaIndex n => p.1.val) h
    exact hh
  · simp
  · simp
  · intro h
    apply hef
    apply Fin.ext
    have hh := congrArg (fun p : MajoranaIndex n => p.1.val) h
    change e.val+1=f.val+1 at hh
    omega

def fieldPlanes (n : ℕ) : List (SingleParticle n) :=
  List.ofFn (fun j : Fin n => plane (j,false) (j,true))

def bondPlanes (n : ℕ) : List (SingleParticle n) :=
  List.ofFn (fun e : Fin (n-1) => plane (edgeLeft e,true) (edgeRight e,false))

theorem fieldPlanes_sum (n : ℕ) : (fieldPlanes n).sum = fieldMatrix n := by
  simp [fieldPlanes, fieldMatrix, List.sum_ofFn]

theorem bondPlanes_sum (n : ℕ) : (bondPlanes n).sum = bondMatrix n := by
  simp [bondPlanes, bondMatrix, List.sum_ofFn]

theorem fieldPlanes_pairwise (n : ℕ) :
    ∀ A ∈ fieldPlanes n, ∀ B ∈ fieldPlanes n, Commute A B := by
  intro A hA B hB
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hA
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hB
  exact field_planes_commute j k

theorem bondPlanes_pairwise (n : ℕ) :
    ∀ A ∈ bondPlanes n, ∀ B ∈ bondPlanes n, Commute A B := by
  intro A hA B hB
  obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hA
  obtain ⟨f,rfl⟩ := List.mem_ofFn.mp hB
  exact bond_planes_commute e f

#print axioms realExpProduct_append
#print axioms realExpProduct_map_smul
#print axioms realExpProduct_commuting
#print axioms plane_eq_singles
#print axioms plane_mul_zero_of_disjoint
#print axioms plane_commute_of_disjoint
#print axioms field_planes_commute
#print axioms bond_planes_commute
#print axioms fieldPlanes_sum
#print axioms bondPlanes_sum
#print axioms fieldPlanes_pairwise
#print axioms bondPlanes_pairwise
end TrotterConnectedIsingResearch
