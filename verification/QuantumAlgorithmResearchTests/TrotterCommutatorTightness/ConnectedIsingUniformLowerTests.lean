import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingUniformLower
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch Qatlib.Foundations.OperatorErrors.OperatorError
/-! Strict consumers of the original full-register lower bound and transport. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
namespace UniformLowerTests
open Matrix Qatlib Qatlib.Concepts.TensorRegisters.RegisterModel
open scoped BigOperators Matrix.Norms.L2Operator

theorem full_original_input_lower (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    let hs : List (Register n) :=
      List.ofFn (fun j : Fin n => slot j (Complex.I • X)) ++
      List.ofFn (fun e : Fin (n-1) => Complex.I • (slot (edgeLeft e) Z*slot (edgeRight e) Z))
    min ((n : ℝ)*|t|^5/(40*Real.pi*(r : ℝ)^4)) 1 ≤
      ‖(recursiveSuzukiWord hs 1 t r).prod-NormedSpace.exp (t • hs.sum)‖ :=
  original_ising_uniform_lower n hn t r hr ht

theorem raw_single_step_remainder (n : ℕ) (t : ℝ) (ht : |t| ≤ 1/60000) :
    ‖((realSuzukiGenerators (singleParticleGenerators n) 1).map
        (fun K => NormedSpace.exp (t • K))).prod -
      NormedSpace.exp (t • (fieldMatrix n+bondMatrix n)) -
      t^5 • isingFifthCoefficient n‖ ≤ 1400*|t|^6 :=
  original_ising_single_step_sixth_remainder n t ht

theorem raw_relative_transport (n : ℕ) (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    ‖NormedSpace.exp ((-t) • (fieldMatrix n+bondMatrix n)) *
        (singleParticleSuzukiWord n 1 t r).prod-1-
      (t^5/(r : ℝ)^4) • isingFifthCoefficient n‖ ≤ 1420*|t|^6/(r : ℝ)^4 :=
  actual_ising_all_r_transport n t r hr ht

theorem negative_total_time_lower (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    min ((n : ℝ)*|t|^5/(40*Real.pi*(r : ℝ)^4)) 1 ≤
      ‖(recursiveSuzukiWord (isingGenerators n) 1 (-t) r).prod -
        NormedSpace.exp ((-t) • (isingGenerators n).sum)‖ := by
  simpa only [abs_neg] using! original_ising_uniform_lower n hn (-t) r hr (by simpa using! ht)

theorem zero_time_error (n r : ℕ) :
    ‖(recursiveSuzukiWord (isingGenerators n) 1 0 r).prod -
      NormedSpace.exp ((0 : ℝ) • (isingGenerators n).sum)‖ = 0 := by
  simp [recursiveSuzukiWord]

theorem one_segment_transport (n : ℕ) (t : ℝ) (ht : |t| ≤ 1/60000) :
    ‖relativeRealWord n 1 t 1-1-t^5 • isingFifthCoefficient n‖ ≤ 1420*|t|^6 := by
  simpa using! actual_ising_all_r_transport n t 1 (by norm_num) ht

theorem empty_real_remainder (t : ℝ) :
    ‖realExpProduct (realSuzukiGenerators [fieldMatrix 0,bondMatrix 0] 1) t -
      NormedSpace.exp (t • (fieldMatrix 0+bondMatrix 0))-t^5 • isingFifthCoefficient 0‖ = 0 := by
  have h : realExpProduct (realSuzukiGenerators [fieldMatrix 0,bondMatrix 0] 1) t -
      NormedSpace.exp (t • (fieldMatrix 0+bondMatrix 0))-t^5 • isingFifthCoefficient 0 = 0 := by
    ext p
    exact Fin.elim0 p.1
  rw [h,norm_zero]

theorem zero_repetitions_boundary (n : ℕ) (t : ℝ) :
    relativeRealWord n 1 t 0=NormedSpace.exp ((-t) • (fieldMatrix n+bondMatrix n)) := by
  simp [relativeRealWord,singleParticleSuzukiWord]

theorem lower_and_original_visits (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    min ((n : ℝ)*|t|^5/(40*Real.pi*(r : ℝ)^4)) 1 ≤
      ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ ∧
      (recursiveSuzukiWord (isingGenerators n) 1 t r).length=10*(2*n-1)*r :=
  ⟨original_ising_uniform_lower n hn t r hr ht,ising_fourth_order_visits n t r⟩

theorem singleton_tail_all_real {n : ℕ} (K : SingleParticle n) (t : ℝ) :
    ‖NormedSpace.exp (t • K)-∑ j ∈ Finset.range 6,
        t^j • (((j.factorial : ℝ)⁻¹) • K^j)‖ ≤
      Real.exp (|t| * ‖K‖)*(|t| * ‖K‖)^6/720 := by
  simpa [realExpProduct,coefficientWord_singleton,Nat.factorial] using! real_word_taylor_tail [K] t 6

#print axioms full_original_input_lower
#print axioms raw_single_step_remainder
#print axioms raw_relative_transport
#print axioms negative_total_time_lower
#print axioms zero_time_error
#print axioms one_segment_transport
#print axioms empty_real_remainder
#print axioms zero_repetitions_boundary
#print axioms lower_and_original_visits
#print axioms singleton_tail_all_real
end UniformLowerTests
end TrotterConnectedIsingResearch
