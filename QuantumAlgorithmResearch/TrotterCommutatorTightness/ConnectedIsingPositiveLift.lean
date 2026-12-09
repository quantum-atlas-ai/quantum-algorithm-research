import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingSpinKernel
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingEvolutionContinuity
import Mathlib.Topology.Connected.TotallyDisconnected
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Foundations.OperatorErrors.OperatorError
/-! The actual continuous relative word chooses the positive canonical lift. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Set
open scoped BigOperators Matrix.Norms.L2Operator

theorem continuous_unitary_sign_lifts_equal {n : ℕ} {X : Type} [TopologicalSpace X]
    (s : Set X) (hs : IsPreconnected s) (R S : X → Register n)
    (hR : ContinuousOn R s) (hS : ContinuousOn S s)
    (hSU : ∀ x ∈ s, S x ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ)
    (hsign : ∀ x ∈ s, R x=S x ∨ R x= -S x)
    (x0 : X) (hx0 : x0 ∈ s) (h0 : R x0=S x0) : ∀ x ∈ s, R x=S x := by
  let q := fun x => (S x)ᴴ*R x
  have hq : ContinuousOn q s := hS.star.mul hR
  have hdiscrete : IsDiscrete ({(1 : Register n),-1} : Set (Register n)) :=
    ((Set.finite_singleton (-1 : Register n)).insert 1).isDiscrete
  have hmap : MapsTo q s ({(1 : Register n),-1} : Set (Register n)) := by
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rcases hsign x hx with hp | hm
    · left
      change (S x)ᴴ*R x=1
      rw [hp]
      exact Unitary.star_mul_self_of_mem (hSU x hx)
    · right
      change (S x)ᴴ*R x= -1
      have hss : (S x)ᴴ*S x=1 := Unitary.star_mul_self_of_mem (hSU x hx)
      rw [hm,Matrix.mul_neg,hss]
  have hq0 : q x0=1 := by
    change (S x0)ᴴ*R x0=1
    rw [h0]
    exact Unitary.star_mul_self_of_mem (hSU x0 hx0)
  intro x hx
  have hqx : q x=1 := (hs.constant_of_mapsTo hdiscrete hq hmap hx hx0).trans hq0
  have he := congrArg (fun M : Register n => S x*M) hqx
  change S x*((S x)ᴴ*R x)=S x*1 at he
  have hss : S x*(S x)ᴴ=1 := Unitary.mul_star_self_of_mem (hSU x hx)
  rw [←mul_assoc,hss,one_mul,mul_one] at he
  exact he

def isingLiftInterval : Set ℝ := Set.Icc (-(1/60000 : ℝ)) (1/60000)

theorem mem_isingLiftInterval_iff (t : ℝ) : t ∈ isingLiftInterval ↔ |t| ≤ 1/60000 := by
  rw [abs_le]
  rfl

theorem ising_relative_positive_canonical_lift (n : ℕ) (t : ℝ) (ht : |t| ≤ 1/60000) :
    relativeSpinWord n 1 t 1 =
      NormedSpace.exp (rho (canonicalRealLog (relativeRealWord n 1 t 1))) := by
  let R := fun u : ℝ => relativeSpinWord n 1 u 1
  let E := fun u : ℝ => relativeRealWord n 1 u 1
  let K := fun u : ℝ => canonicalRealLog (E u)
  let S := fun u : ℝ => NormedSpace.exp (rho (K u))
  have hE (u : ℝ) (_ : u ∈ isingLiftInterval) : (E u)ᵀ*E u=1 :=
    (ising_relative_specialOrthogonal n 1 u 1).1
  have hsmall (u : ℝ) (hu : u ∈ isingLiftInterval) : ‖E u-1‖ ≤ 1/2 :=
    original_relative_real_small n u ((mem_isingLiftInterval_iff u).mp hu)
  have hKC : ContinuousOn K isingLiftInterval :=
    continuousOn_canonicalRealLog E (continuous_original_relative_real n).continuousOn hE hsmall
  have hSC : ContinuousOn S isingLiftInterval :=
    (continuous_spin_matrix_exp n).comp_continuousOn
      ((continuous_rho n).comp_continuousOn hKC)
  have hKS (u : ℝ) (hu : u ∈ isingLiftInterval) : IsSkew (K u) :=
    canonicalRealLog_skew _ (hE u hu) (hsmall u hu)
  have hSU (u : ℝ) (hu : u ∈ isingLiftInterval) :
      S u ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
    simpa only [one_smul] using! exp_rho_unitary (K u) (hKS u hu) 1
  have hsign (u : ℝ) (hu : u ∈ isingLiftInterval) : R u=S u ∨ R u= -S u :=
    ising_relative_vs_quadratic_lift n 1 u 1 (K u) (hKS u hu)
      (exp_canonicalRealLog (E u) (hE u hu) (hsmall u hu)).symm
  have hzero : R 0=S 0 := by
    dsimp [R,S,K,E]
    rw [original_relative_real_zero,canonicalRealLog_one,original_relative_spin_zero]
    simp [rho]
  exact continuous_unitary_sign_lifts_equal isingLiftInterval isPreconnected_Icc R S
    (continuous_original_relative_spin n).continuousOn hSC hSU hsign 0
    (by norm_num [isingLiftInterval]) hzero t ((mem_isingLiftInterval_iff t).mpr ht)

#print axioms continuous_unitary_sign_lifts_equal
#print axioms mem_isingLiftInterval_iff
#print axioms ising_relative_positive_canonical_lift
end TrotterConnectedIsingResearch
