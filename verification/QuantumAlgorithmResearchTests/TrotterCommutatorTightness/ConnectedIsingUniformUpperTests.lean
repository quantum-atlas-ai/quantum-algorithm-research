import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingUniformUpper
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch Qatlib.Foundations.OperatorErrors.OperatorError
/-! Strict original C2 consumers, canonical path and boundary checks. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
namespace UniformUpperTests
open Matrix Qatlib Qatlib.Concepts.TensorRegisters.RegisterModel
open scoped BigOperators Matrix.Norms.L2Operator

theorem full_original_two_sided (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    let hs : List (Register n) :=
      List.ofFn (fun j : Fin n => slot j (Complex.I • X)) ++
      List.ofFn (fun e : Fin (n-1) => Complex.I • (slot (edgeLeft e) Z*slot (edgeRight e) Z))
    min ((n : ℝ)*|t|^5/(40*Real.pi*(r : ℝ)^4)) 1 ≤
      ‖(recursiveSuzukiWord hs 1 t r).prod-NormedSpace.exp (t • hs.sum)‖ ∧
    ‖(recursiveSuzukiWord hs 1 t r).prod-NormedSpace.exp (t • hs.sum)‖ ≤
      min (6*(n : ℝ)*|t|^5/(r : ℝ)^4) 2 :=
  original_ising_uniform_two_sided n hn t r hr ht

theorem original_positive_lift (n : ℕ) (t : ℝ) (ht : |t| ≤ 1/60000) :
    NormedSpace.exp ((-t) • (isingGenerators n).sum)*
      (recursiveSuzukiWord (isingGenerators n) 1 t 1).prod =
        NormedSpace.exp (rho (canonicalRealLog (relativeRealWord n 1 t 1))) := by
  simpa only [relativeSpinWord,ising_ideal_adjoint] using! ising_relative_positive_canonical_lift n t ht

theorem actual_log_path_continuity (n : ℕ) :
    ContinuousOn (fun t : ℝ => canonicalRealLog (relativeRealWord n 1 t 1))
      (Set.Icc (-(1/60000 : ℝ)) (1/60000)) := by
  apply continuousOn_canonicalRealLog _ (continuous_original_relative_real n).continuousOn
  · intro t _
    exact (ising_relative_specialOrthogonal n 1 t 1).1
  · intro t ht
    apply original_relative_real_small
    exact abs_le.mpr ht

theorem negative_time_two_sided (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    min ((n : ℝ)*|t|^5/(40*Real.pi*(r : ℝ)^4)) 1 ≤
      ‖(recursiveSuzukiWord (isingGenerators n) 1 (-t) r).prod -
        NormedSpace.exp ((-t) • (isingGenerators n).sum)‖ ∧
    ‖(recursiveSuzukiWord (isingGenerators n) 1 (-t) r).prod -
      NormedSpace.exp ((-t) • (isingGenerators n).sum)‖ ≤
      min (6*(n : ℝ)*|t|^5/(r : ℝ)^4) 2 := by
  simpa only [abs_neg] using! original_ising_uniform_two_sided n hn (-t) r hr (by simpa using! ht)

theorem upper_and_raw_visits (n : ℕ) (t : ℝ) (r : ℕ) (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤
      min (6*(n : ℝ)*|t|^5/(r : ℝ)^4) 2 ∧
    (recursiveSuzukiWord (isingGenerators n) 1 t r).length=10*(2*n-1)*r :=
  ⟨original_ising_uniform_upper n t r hr ht,ising_fourth_order_visits n t r⟩

theorem empty_chain_error (t : ℝ) (r : ℕ) :
    ‖(recursiveSuzukiWord (isingGenerators 0) 1 t r).prod -
      NormedSpace.exp (t • (isingGenerators 0).sum)‖=0 := by
  simp [isingGenerators,recursiveSuzukiWord,recursiveSuzukiGenerators]

theorem single_site_upper (t : ℝ) (r : ℕ) (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    ‖(recursiveSuzukiWord (isingGenerators 1) 1 t r).prod -
      NormedSpace.exp (t • (isingGenerators 1).sum)‖ ≤
      min (6*|t|^5/(r : ℝ)^4) 2 := by
  simpa using! original_ising_uniform_upper 1 t r hr ht

theorem zero_repetitions_cap (n k : ℕ) (t : ℝ) :
    ‖(recursiveSuzukiWord (isingGenerators n) k t 0).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ 2 :=
  original_ising_error_le_two n k t 0

theorem canonical_identity (n : ℕ) :
    canonicalRealLog (1 : SingleParticle n)=0 ∧
      NormedSpace.exp (canonicalRealLog (1 : SingleParticle n))=1 := by
  rw [canonicalRealLog_one]
  simp

theorem spin_signs_distinct_at_empty : (1 : Register 0) ≠ -1 := by
  intro h
  have he := congrArg (fun M : Register 0 => M (fun _ => 0) (fun _ => 0)) h
  norm_num at he

#print axioms full_original_two_sided
#print axioms original_positive_lift
#print axioms actual_log_path_continuity
#print axioms negative_time_two_sided
#print axioms upper_and_raw_visits
#print axioms empty_chain_error
#print axioms single_site_upper
#print axioms zero_repetitions_cap
#print axioms canonical_identity
#print axioms spin_signs_distinct_at_empty
end UniformUpperTests
end TrotterConnectedIsingResearch
