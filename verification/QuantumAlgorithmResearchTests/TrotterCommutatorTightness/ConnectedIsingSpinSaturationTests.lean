import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingSpinSaturation
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
/-! Strict consumers retain the actual register, original word, complex vectors,
and unit-state premise. No supplied normal frame or sign choice is added. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch.SpinSaturationTests
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem complex_vectors_use_real_matrix_norm {n : ℕ} (K : SingleParticle n)
    (z : MajoranaIndex n → ℂ) :
    ‖(EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm ((K.map Complex.ofReal).mulVec z)‖ ≤
      ‖K‖ * ‖(EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm z‖ :=
  complexified_mulVec_norm_le K z

theorem imaginary_coefficients_are_covered {n : ℕ} (K : SingleParticle n)
    (v : MajoranaIndex n → ℝ) :
    ‖(EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm
      ((K.map Complex.ofReal).mulVec (fun p => Complex.I * (v p : ℂ)))‖ ≤
      ‖K‖ * ‖(EuclideanSpace.equiv (MajoranaIndex n) ℂ).symm
        (fun p => Complex.I * (v p : ℂ))‖ :=
  complexified_mulVec_norm_le K _

theorem diagonalization_has_no_normal_frame {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) :
    ∃ (V : Register n) (lam : (Fin n → Fin 2) → ℝ),
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧
      Vᴴ * rho K * V = diagonal (fun a => -Complex.I * (lam a : ℂ)) ∧
      ∑ a, lam a = 0 := exists_spin_diagonalization K hK

theorem original_word_from_unit_witness (n k : ℕ) (t : ℝ) (r : ℕ)
    (K : SingleParticle n) (hK : IsSkew K)
    (hE : relativeRealWord n k t r = NormedSpace.exp K)
    (hsmall : ‖K‖ ≤ Real.pi/6)
    (psi : EuclideanSpace ℂ (Fin n → Fin 2)) (hpsi : ‖psi‖ = 1)
    (a : ℝ) (ha : 0 ≤ a)
    (hw : a ≤ (star (fun j => psi j) ⬝ᵥ
      (spinHamiltonian K).mulVec (fun j => psi j)).re) :
    min (2*a/Real.pi) 1 ≤
      ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ :=
  actual_ising_unit_rayleigh_lower n k t r K hK hE hsmall psi hpsi a ha hw

theorem normalization_rejects_zero (n : ℕ) :
    ¬ ‖(0 : EuclideanSpace ℂ (Fin n → Fin 2))‖ = 1 := by simp

theorem empty_rho_zero (K : SingleParticle 0) : rho K = 0 := by
  have hk : K = 0 := by ext p q; exact Fin.elim0 p.1
  simp [hk, rho]

theorem empty_positive_lift (K : SingleParticle 0) :
    ‖signValue false • NormedSpace.exp (rho K) - (1 : Register 0)‖ = 0 := by
  rw [empty_rho_zero K, NormedSpace.exp_zero]
  simp [signValue]

theorem empty_negative_lift (K : SingleParticle 0) :
    ‖signValue true • NormedSpace.exp (rho K) - (1 : Register 0)‖ = 2 := by
  rw [empty_rho_zero K, NormedSpace.exp_zero]
  have he : signValue true • (1 : Register 0) - 1 = (-2 : ℝ) • (1 : Register 0) := by
    simp only [signValue, ↓reduceIte, neg_smul, one_smul]
    module
  rw [he, norm_smul, norm_one]
  norm_num

#print axioms complex_vectors_use_real_matrix_norm
#print axioms imaginary_coefficients_are_covered
#print axioms diagonalization_has_no_normal_frame
#print axioms original_word_from_unit_witness
#print axioms normalization_rejects_zero
#print axioms empty_rho_zero
#print axioms empty_positive_lift
#print axioms empty_negative_lift
end TrotterConnectedIsingResearch.SpinSaturationTests
