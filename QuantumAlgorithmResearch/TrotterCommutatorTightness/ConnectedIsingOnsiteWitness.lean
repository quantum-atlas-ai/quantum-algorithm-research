import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingSpinSaturation
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
/-! Actual onsite sign projections and the quadratic expectation pairing. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder

theorem frameMajorana_one {n : ℕ} (p : MajoranaIndex n) :
    frameMajorana (1 : SingleParticle n) p = majorana p := by
  simp [frameMajorana, majoranaCombination, Matrix.one_apply]

theorem onsite_sign_flip {n : ℕ} (j : Fin n) (b : Bool) :
    majorana (j,b) * frameSign (1 : SingleParticle n) j =
      -(frameSign (1 : SingleParticle n) j * majorana (j,b)) := by
  cases b with
  | false =>
    simpa only [frameMajorana_one] using! frameSign_flip (1 : SingleParticle n)
      (by simp) j
  | true =>
    have hc := majorana_anticommute (j,true) (j,false) (by simp)
    have he : majorana (j,true) * (majorana (j,false) * majorana (j,true)) =
        -((majorana (j,false) * majorana (j,true)) * majorana (j,true)) := by
      rw [← mul_assoc, hc]
      noncomm_ring
    simp only [frameSign, frameMajorana_one, Matrix.mul_smul, Matrix.smul_mul]
    rw [he, smul_neg]

theorem onsite_projector_commute {n : ℕ} (e : Fin n → Bool) (j : Fin n) :
    Commute (jointSignProjector (1 : SingleParticle n) e)
      (frameSign (1 : SingleParticle n) j) := by
  exact (commute_signProduct (1 : SingleParticle n) e _ _ (fun k _ =>
    frameSign_commute _ (by simp) j k)).symm

theorem trace_projected_anticommuting_zero {n : ℕ} (P S A : Register n)
    (hS : S*S = 1) (hPS : P*S = S*P) (hA : S*A = -(A*S)) :
    Matrix.trace (P*A) = 0 := by
  have ht : Matrix.trace ((S*(P*A))*S) = Matrix.trace (P*A) := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hS, one_mul]
  have he : (S*(P*A))*S = -(P*A) := by
    calc
      _ = P*((S*A)*S) := by rw [← mul_assoc S P A, ← hPS]; noncomm_ring
      _ = _ := by rw [hA]; simp [mul_assoc, hS]
  rw [he, Matrix.trace_neg] at ht
  have hz : (2 : ℂ) * Matrix.trace (P*A) = 0 := by linear_combination -ht
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- Offsite quadratic terms have zero expectation in every actual onsite sign state. -/
theorem onsite_projector_offsite_trace {n : ℕ} (e : Fin n → Bool)
    (p q : MajoranaIndex n) (hpq : p.1 ≠ q.1) :
    Matrix.trace (jointSignProjector (1 : SingleParticle n) e *
      (majorana p * majorana q)) = 0 := by
  let S := frameSign (1 : SingleParticle n) p.1
  have hp : S * majorana p = -(majorana p * S) := by
    have h := congrArg Neg.neg (onsite_sign_flip p.1 p.2)
    simpa only [neg_neg] using! h.symm
  have hq : Commute (majorana q) S := by
    simpa only [frameMajorana_one] using! frameMajorana_commute_sign
      (1 : SingleParticle n) (by simp) q.1 p.1 q.2 hpq.symm
  apply trace_projected_anticommuting_zero _ S _
    (frameSign_square _ (by simp) p.1) (onsite_projector_commute e p.1).eq
  calc
    _ = (S * majorana p) * majorana q := (mul_assoc _ _ _).symm
    _ = -(majorana p * (S * majorana q)) := by rw [hp]; noncomm_ring
    _ = _ := by rw [← hq.eq]; noncomm_ring

theorem onsite_projector_pair_trace {n : ℕ} (e : Fin n → Bool) (j : Fin n) :
    Matrix.trace (jointSignProjector (1 : SingleParticle n) e *
      (majorana (j,false) * majorana (j,true))) =
      -Complex.I * (signValue (e j) : ℂ) := by
  have h := congrArg Matrix.trace
    (jointSignProjector_eigen (1 : SingleParticle n) (by simp) e j)
  simp only [frameSign, frameMajorana_one, Matrix.smul_mul, Matrix.trace_smul,
    jointSignProjector_trace (1 : SingleParticle n) (by simp),
    Complex.real_smul, smul_eq_mul, mul_one] at h
  rw [Matrix.trace_mul_comm] at h
  have hh := congrArg (fun z : ℂ => -Complex.I * z) h
  simpa only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] using! hh

theorem onsite_projector_reverse_pair_trace {n : ℕ} (e : Fin n → Bool) (j : Fin n) :
    Matrix.trace (jointSignProjector (1 : SingleParticle n) e *
      (majorana (j,true) * majorana (j,false))) =
      Complex.I * (signValue (e j) : ℂ) := by
  rw [majorana_anticommute (j,true) (j,false) (by simp), mul_neg,
    Matrix.trace_neg, onsite_projector_pair_trace]
  ring

theorem onsite_projector_row_sum {n : ℕ} (K : SingleParticle n) (hK : IsSkew K)
    (e : Fin n → Bool) (p : MajoranaIndex n) :
    (∑ q, (K p q : ℂ) * Matrix.trace (jointSignProjector (1 : SingleParticle n) e *
      (majorana p * majorana q))) =
      -Complex.I * (signValue (e p.1) : ℂ) * (K (p.1,false) (p.1,true) : ℂ) := by
  classical
  rw [Fintype.sum_prod_type]
  have he : (∑ j, ∑ b, (K p (j,b) : ℂ) *
      Matrix.trace (jointSignProjector (1 : SingleParticle n) e *
        (majorana p * majorana (j,b)))) =
      ∑ b, (K p (p.1,b) : ℂ) * Matrix.trace (jointSignProjector (1 : SingleParticle n) e *
        (majorana p * majorana (p.1,b))) := by
    apply Finset.sum_eq_single p.1
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro b _
      rw [onsite_projector_offsite_trace e p (j,b) hj.symm, mul_zero]
    · simp
  rw [he]
  have hdiag (q : MajoranaIndex n) : K q q = 0 := by
    have hh := hK q q
    linarith
  rcases p with ⟨j,b⟩
  cases b <;> simp only [Fintype.sum_bool, hdiag, Complex.ofReal_zero, zero_mul,
    zero_add, add_zero, onsite_projector_pair_trace, onsite_projector_reverse_pair_trace]
  · ring
  · rw [hK (j,true) (j,false), Complex.ofReal_neg]
    ring

/-- Exact trace-one onsite-state pairing, including arbitrary offsite entries of K. -/
theorem onsite_projector_expectation {n : ℕ} (K : SingleParticle n) (hK : IsSkew K)
    (e : Fin n → Bool) :
    Matrix.trace (jointSignProjector (1 : SingleParticle n) e * spinHamiltonian K) =
      (((1/2 : ℝ) * ∑ j, signValue (e j) * K (j,false) (j,true) : ℝ) : ℂ) := by
  simp only [spinHamiltonian, rho, Matrix.mul_smul, Finset.mul_sum,
    Matrix.trace_smul, Matrix.trace_sum, Complex.real_smul, smul_eq_mul]
  simp only [← Finset.mul_sum]
  simp_rw [onsite_projector_row_sum K hK e]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring_nf
  simp only [Complex.I_sq]
  ring

#print axioms frameMajorana_one
#print axioms onsite_sign_flip
#print axioms onsite_projector_commute
#print axioms trace_projected_anticommuting_zero
#print axioms onsite_projector_offsite_trace
#print axioms onsite_projector_pair_trace
#print axioms onsite_projector_reverse_pair_trace
#print axioms onsite_projector_row_sum
#print axioms onsite_projector_expectation
end TrotterConnectedIsingResearch
