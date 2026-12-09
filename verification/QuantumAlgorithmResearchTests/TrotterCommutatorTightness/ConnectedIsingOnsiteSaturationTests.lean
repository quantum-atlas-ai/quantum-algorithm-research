import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingOnsiteSaturation
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
/-! Strict consumers check the constructed normalized witness and physical signs. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch.OnsiteSaturationTests
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem original_word_needs_only_controlled_log (n k : ℕ) (t : ℝ) (r : ℕ)
    (K : SingleParticle n) (hK : IsSkew K)
    (hE : relativeRealWord n k t r = NormedSpace.exp K)
    (hsmall : ‖K‖ ≤ Real.pi/6) :
    min ((∑ j, |K (j,false) (j,true)|)/Real.pi) 1 ≤
      ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ :=
  actual_ising_onsite_absolute_lower n k t r K hK hE hsmall

theorem onsite_state_is_trace_one (n : ℕ) (e : Fin n → Bool) :
    Matrix.trace (jointSignProjector (1 : SingleParticle n) e) = 1 :=
  jointSignProjector_trace _ (by simp) e

theorem one_site_field_sign (e : Fin 1 → Bool) :
    Matrix.trace (jointSignProjector (1 : SingleParticle 1) e *
      spinHamiltonian (plane ((0 : Fin 1),false) ((0 : Fin 1),true))) =
      -(signValue (e 0) : ℂ) := by
  rw [onsite_projector_expectation _ (plane_skew _ _) e]
  simp [plane]
  ring

theorem plus_state_has_negative_field_expectation :
    Matrix.trace (jointSignProjector (1 : SingleParticle 1) (fun _ => false) *
      spinHamiltonian (plane ((0 : Fin 1),false) ((0 : Fin 1),true))) = -1 := by
  rw [one_site_field_sign]
  simp [signValue]

theorem minus_state_has_positive_field_expectation :
    Matrix.trace (jointSignProjector (1 : SingleParticle 1) (fun _ => true) *
      spinHamiltonian (plane ((0 : Fin 1),false) ((0 : Fin 1),true))) = 1 := by
  rw [one_site_field_sign]
  simp [signValue]

theorem empty_absolute_witness (K : SingleParticle 0) :
    min ((∑ j, |K (j,false) (j,true)|)/Real.pi) 1 = 0 := by simp

#print axioms original_word_needs_only_controlled_log
#print axioms onsite_state_is_trace_one
#print axioms one_site_field_sign
#print axioms plus_state_has_negative_field_expectation
#print axioms minus_state_has_positive_field_expectation
#print axioms empty_absolute_witness
end TrotterConnectedIsingResearch.OnsiteSaturationTests
