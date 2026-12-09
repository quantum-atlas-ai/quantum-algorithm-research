import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingRegrouping
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! The grouped two-generator expression equals the original real execution
at every recursive Suzuki level, without replacing its actual list or fees. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem realSuzuki_product_regroup {n : ℕ} (xs ys : List (SingleParticle n))
    (hxs : ∀ A ∈ xs, ∀ B ∈ xs, Commute A B)
    (hys : ∀ A ∈ ys, ∀ B ∈ ys, Commute A B) (k : ℕ) (h : ℝ) :
    realExpProduct (realSuzukiGenerators (xs++ys) k) h =
      realExpProduct (realSuzukiGenerators [xs.sum,ys.sum] k) h := by
  induction k generalizing h with
  | zero =>
    have hxr : ∀ A ∈ xs.reverse, ∀ B ∈ xs.reverse, Commute A B := by
      intro A ha B hb
      exact hxs A (List.mem_reverse.mp ha) B (List.mem_reverse.mp hb)
    have hyr : ∀ A ∈ ys.reverse, ∀ B ∈ ys.reverse, Commute A B := by
      intro A ha B hb
      exact hys A (List.mem_reverse.mp ha) B (List.mem_reverse.mp hb)
    simp only [realSuzukiGenerators, List.reverse_append, List.map_append,
      realExpProduct_append, realExpProduct_map_smul]
    rw [realExpProduct_commuting xs _ hxs, realExpProduct_commuting ys _ hys,
      realExpProduct_commuting ys.reverse _ hyr, realExpProduct_commuting xs.reverse _ hxr]
    simp [realExpProduct, mul_assoc]
  | succ k ih =>
    simp only [realSuzukiGenerators, realExpProduct_append, realExpProduct_map_smul, ih]

theorem ising_singleParticle_grouped_product (n k : ℕ) (h : ℝ) :
    realExpProduct (realSuzukiGenerators (singleParticleGenerators n) k) h =
      realExpProduct (realSuzukiGenerators [fieldMatrix n,bondMatrix n] k) h := by
  have h := realSuzuki_product_regroup (fieldPlanes n) (bondPlanes n)
    (fieldPlanes_pairwise n) (bondPlanes_pairwise n) k h
  rw [show singleParticleGenerators n = fieldPlanes n ++ bondPlanes n by rfl]
  simpa only [fieldPlanes_sum, bondPlanes_sum] using h

theorem singleParticleSuzukiWord_grouped (n k : ℕ) (t : ℝ) (r : ℕ) :
    (singleParticleSuzukiWord n k t r).prod =
      realExpProduct (realSuzukiGenerators [fieldMatrix n,bondMatrix n] k) (t/r) ^ r := by
  simp only [singleParticleSuzukiWord, List.prod_flatten, List.map_replicate,
    List.prod_replicate]
  exact congrArg (fun K : SingleParticle n => K^r)
    (ising_singleParticle_grouped_product n k (t/r))

/-- A mathematical expression for estimates; the original execution list is unchanged. -/
def groupedRelativeRealProduct (n k : ℕ) (t : ℝ) (r : ℕ) : SingleParticle n :=
  NormedSpace.exp ((-t) • (fieldMatrix n + bondMatrix n)) *
    realExpProduct (realSuzukiGenerators [fieldMatrix n,bondMatrix n] k) (t/r) ^ r

theorem relativeRealWord_eq_grouped (n k : ℕ) (t : ℝ) (r : ℕ) :
    relativeRealWord n k t r = groupedRelativeRealProduct n k t r := by
  rw [relativeRealWord, singleParticleSuzukiWord_grouped]
  rfl

#print axioms realSuzuki_product_regroup
#print axioms ising_singleParticle_grouped_product
#print axioms singleParticleSuzukiWord_grouped
#print axioms relativeRealWord_eq_grouped
end TrotterConnectedIsingResearch
