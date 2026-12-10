import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingPhaseSaturation
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch.Tests
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Full heterogeneous type, with the literal original exponential coefficient. -/
theorem heterogeneous_both_lifts (n : ℕ) (angles : Fin n → ℝ)
    (h0 : ∀ j, 0 ≤ angles j) (hsmall : ∀ j, angles j ≤ Real.pi/6) (sigma : Bool) :
    ∃ e : Fin n → Bool,
      min ((∑ j, angles j)/Real.pi) 1 ≤
        ‖(signValue sigma : ℂ) *
          Complex.exp ((-Complex.I / 2 : ℂ) * (∑ j, signValue (e j)*angles j : ℝ)) - 1‖ := by
  obtain ⟨e,he⟩ := signed_phase_saturation angles h0 hsmall sigma
  refine ⟨e,?_⟩
  have hid : (-Complex.I / 2 : ℂ) * (signedAngle angles e : ℂ) =
      -Complex.I * ((signedAngle angles e / 2 : ℝ) : ℂ) := by push_cast; ring
  dsimp only [liftPhaseDistance] at he
  rw [← hid] at he
  simpa only [signedAngle] using! he

theorem original_word_angle_lower (n k : ℕ) (t : ℝ) (r : ℕ) (Q : SingleParticle n)
    (hQ : Qᵀ * Q = 1) (angles : Fin n → ℝ)
    (hE : relativeRealWord n k t r = NormedSpace.exp (frameNormal Q angles))
    (h0 : ∀ j, 0 ≤ angles j) (hsmall : ∀ j, angles j ≤ Real.pi/6) :
    min ((∑ j, angles j)/Real.pi) 1 ≤
      ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ :=
  actual_ising_angle_sum_lower n k t r Q hQ angles hE h0 hsmall

/-- The total angle sum is 13pi/6; there is no many-body no-wrap premise. -/
theorem wrapped_total_angle (sigma : Bool) :
    ∃ e : Fin 13 → Bool,
      1 ≤ liftPhaseDistance sigma (signedAngle (fun _ : Fin 13 => Real.pi/6) e / 2) := by
  have hs := signed_phase_saturation (fun _ : Fin 13 => Real.pi/6)
    (fun _ => by positivity) (fun _ => le_rfl) sigma
  have he : ((∑ _j : Fin 13, Real.pi/6)/Real.pi) = 13/6 := by
    simp
    field_simp
  rw [he] at hs
  norm_num at hs
  exact hs

def heterogeneousAngles : Fin 3 → ℝ := ![Real.pi/6,0,Real.pi/12]

theorem heterogeneous_fixture (sigma : Bool) :
    ∃ e : Fin 3 → Bool,
      (1/4 : ℝ) ≤ liftPhaseDistance sigma (signedAngle heterogeneousAngles e / 2) := by
  have hs := signed_phase_saturation heterogeneousAngles (by
    intro j; fin_cases j <;> simp [heterogeneousAngles] <;> positivity) (by
    intro j; fin_cases j <;> simp [heterogeneousAngles] <;> linarith [Real.pi_pos]) sigma
  have he : ((∑ j, heterogeneousAngles j)/Real.pi) = 1/4 := by
    simp [heterogeneousAngles, Fin.sum_univ_three]
    field_simp
    ring
  rw [he] at hs
  norm_num at hs
  exact hs

/-- A single uncontrolled 4pi angle wraps every positive-lift phase to identity. -/
theorem uncontrolled_angle_wraps (e : Fin 1 → Bool) :
    liftPhaseDistance false (signedAngle (fun _ : Fin 1 => 4*Real.pi) e / 2) = 0 := by
  rw [positive_lift_distance_sine]
  simp only [signedAngle, Fin.sum_univ_one]
  cases e 0 <;> simp [signValue] <;> ring_nf <;> simp

#print axioms heterogeneous_both_lifts
#print axioms original_word_angle_lower
#print axioms wrapped_total_angle
#print axioms heterogeneous_fixture
#print axioms uncontrolled_angle_wraps
end TrotterConnectedIsingResearch.Tests
