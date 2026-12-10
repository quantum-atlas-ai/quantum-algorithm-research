import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingOnsiteWitness
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
/-! A constructed trace-one onsite state removes the external Rayleigh witness.
Only the controlled real skew logarithm remains in the original-word consumer. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

theorem onsite_state_spin_eigenvalue {n : ℕ} (K : SingleParticle n)
    (V : Register n) (hVV : V * Vᴴ = 1)
    (lam : (Fin n → Fin 2) → ℝ)
    (hd : Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ)))
    (e : Fin n → Bool) :
    ∃ j, (Matrix.trace (jointSignProjector (1 : SingleParticle n) e *
      spinHamiltonian K)).re ≤ lam j := by
  obtain ⟨top, hp⟩ := spin_diagonal_upper_psd K V hVV lam hd
  let P := jointSignProjector (1 : SingleParticle n) e
  have hpH : Pᴴ = P := (signProduct_projection (1 : SingleParticle n) (by simp) e _).1
  have hpP : P*P = P := (signProduct_projection (1 : SingleParticle n) (by simp) e _).2
  have hpt : Matrix.trace P = 1 := jointSignProjector_trace _ (by simp) e
  have ht := (hp.conjTranspose_mul_mul_same P).trace_nonneg
  have he : Matrix.trace (Pᴴ * ((lam top : ℂ) • 1 - spinHamiltonian K) * P) =
      (lam top : ℂ) - Matrix.trace (P * spinHamiltonian K) := by
    rw [hpH, Matrix.trace_mul_comm, ← mul_assoc, hpP, mul_sub,
      Matrix.mul_smul, mul_one, Matrix.trace_sub, Matrix.trace_smul, hpt]
    simp
  rw [he] at ht
  have hr := ht.1
  change 0 ≤ ((lam top : ℂ) - Matrix.trace (P * spinHamiltonian K)).re at hr
  rw [Complex.sub_re, Complex.ofReal_re] at hr
  exact ⟨top, by linarith⟩

/-- Independent onsite signs realize half the absolute onsite-entry sum. -/
theorem onsite_absolute_spin_eigenvalue {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) (V : Register n) (hVV : V * Vᴴ = 1)
    (lam : (Fin n → Fin 2) → ℝ)
    (hd : Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ))) :
    ∃ j, (1/2 : ℝ) * (∑ k, |K (k,false) (k,true)|) ≤ lam j := by
  classical
  let e : Fin n → Bool := fun j => decide (K (j,false) (j,true) < 0)
  have he (j : Fin n) : signValue (e j) * K (j,false) (j,true) =
      |K (j,false) (j,true)| := by
    by_cases hj : K (j,false) (j,true) < 0
    · simp [e, signValue, hj, abs_of_neg hj]
    · simp [e, signValue, hj, abs_of_nonneg (le_of_not_gt hj)]
  obtain ⟨top,ht⟩ := onsite_state_spin_eigenvalue K V hVV lam hd e
  rw [onsite_projector_expectation K hK e, Complex.ofReal_re] at ht
  simp_rw [he] at ht
  exact ⟨top,ht⟩

theorem spin_onsite_absolute_saturation {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) (hsmall : ‖K‖ ≤ Real.pi/6) (sigma : Bool) :
    min ((∑ j, |K (j,false) (j,true)|)/Real.pi) 1 ≤
      ‖signValue sigma • NormedSpace.exp (rho K) - (1 : Register n)‖ := by
  obtain ⟨V,lam,hVV,hV,hd,ht⟩ := exists_spin_diagonalization K hK
  obtain ⟨j,hj⟩ := onsite_absolute_spin_eigenvalue K hK V hVV lam hd
  obtain ⟨w,hw⟩ := spin_spectral_phase_saturation K hK V hVV hV lam hd ht hsmall
    ((1/2 : ℝ) * ∑ j, |K (j,false) (j,true)|) (by positivity) ⟨j,hj⟩ sigma
  have h := hw.trans (spin_lift_phase_error_le K V hVV hV lam hd sigma w)
  have he : 2*((1/2 : ℝ) * ∑ j, |K (j,false) (j,true)|) =
      ∑ j, |K (j,false) (j,true)| := by ring
  rw [he] at h
  exact h

/-- Literal original-word bound with a constructed normalized onsite witness.
No unit vector, frame, eigenbasis, or sign certificate is supplied. -/
theorem actual_ising_onsite_absolute_lower (n k : ℕ) (t : ℝ) (r : ℕ)
    (K : SingleParticle n) (hK : IsSkew K)
    (hE : relativeRealWord n k t r = NormedSpace.exp K)
    (hsmall : ‖K‖ ≤ Real.pi/6) :
    min ((∑ j, |K (j,false) (j,true)|)/Real.pi) 1 ≤
      ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ := by
  have hl := ising_relative_vs_quadratic_lift n k t r K hK hE
  have hs : ∃ sigma : Bool, relativeSpinWord n k t r =
      signValue sigma • NormedSpace.exp (rho K) := by
    rcases hl with hp | hm
    · exact ⟨false, by simpa [signValue] using! hp⟩
    · exact ⟨true, by simpa [signValue] using! hm⟩
  obtain ⟨sigma,hs⟩ := hs
  have h := spin_onsite_absolute_saturation K hK hsmall sigma
  rw [← hs, ising_relative_error_norm] at h
  exact h

#print axioms onsite_state_spin_eigenvalue
#print axioms onsite_absolute_spin_eigenvalue
#print axioms spin_onsite_absolute_saturation
#print axioms actual_ising_onsite_absolute_lower
end TrotterConnectedIsingResearch
