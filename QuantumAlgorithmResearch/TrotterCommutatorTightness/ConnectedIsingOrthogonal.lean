import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingEvolution
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Orthogonal, faithful column action and the original relative-error word.
Special orthogonality is proved from the actual exponential factors; no Spin
kernel, spectral lift or trace-norm identity is assumed. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- The explicit matrix equations used later, including determinant +1. -/
def IsSpecialOrthogonal {n : ℕ} (O : SingleParticle n) : Prop :=
  Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ O.det = 1

theorem specialOrthogonal_one (n : ℕ) :
    IsSpecialOrthogonal (1 : SingleParticle n) := by simp [IsSpecialOrthogonal]

theorem specialOrthogonal_mul {n : ℕ} {O P : SingleParticle n}
    (hO : IsSpecialOrthogonal O) (hP : IsSpecialOrthogonal P) :
    IsSpecialOrthogonal (O * P) := by
  rcases hO with ⟨hOl, hOr, hOd⟩
  rcases hP with ⟨hPl, hPr, hPd⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul]
    calc
      _ = Pᵀ * (Oᵀ * O) * P := by noncomm_ring
      _ = 1 := by rw [hOl, mul_one, hPl]
  · rw [Matrix.transpose_mul]
    calc
      _ = O * (P * Pᵀ) * Oᵀ := by noncomm_ring
      _ = 1 := by rw [hPr, mul_one, hOr]
  · rw [Matrix.det_mul, hOd, hPd, one_mul]

theorem specialOrthogonal_pow {n : ℕ} {O : SingleParticle n}
    (hO : IsSpecialOrthogonal O) (r : ℕ) : IsSpecialOrthogonal (O^r) := by
  induction r with
  | zero => simpa using specialOrthogonal_one n
  | succ r ih => simpa only [pow_succ] using specialOrthogonal_mul ih hO

/-- No det(exp)=exp(trace) axiom is needed. The exponential is the square of
its half-time value, so its determinant is nonnegative; orthogonality forces +1. -/
theorem exp_skew_specialOrthogonal {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) (t : ℝ) : IsSpecialOrthogonal (NormedSpace.exp (t • K)) := by
  have ht : (t • K)ᵀ = -(t • K) := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul, hK q p, mul_neg]
  have he : (NormedSpace.exp (t • K))ᵀ = NormedSpace.exp (-(t • K)) := by
    rw [← Matrix.exp_transpose, ht]
  have hl : (NormedSpace.exp (t • K))ᵀ * NormedSpace.exp (t • K) = 1 := by
    rw [he, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • K)).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  have hr : NormedSpace.exp (t • K) * (NormedSpace.exp (t • K))ᵀ = 1 := by
    rw [he, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • K)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hhalf : NormedSpace.exp (t • K) =
      NormedSpace.exp ((t/2) • K) * NormedSpace.exp ((t/2) • K) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl ((t/2) • K)), ← add_smul]
    congr 2
    ring
  have hnonneg : 0 ≤ (NormedSpace.exp (t • K)).det := by
    rw [hhalf, Matrix.det_mul]
    exact mul_self_nonneg _
  have hdet := congrArg Matrix.det hl
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  exact ⟨hl, hr, by nlinarith⟩

theorem real_word_specialOrthogonal {n : ℕ} (ks : List (SingleParticle n))
    (hks : ∀ K ∈ ks, IsSkew K) (t : ℝ) :
    IsSpecialOrthogonal (ks.map (fun K => NormedSpace.exp (t • K))).prod := by
  induction ks with
  | nil => simpa using specialOrthogonal_one n
  | cons K ks ih =>
    simp only [List.map_cons, List.prod_cons]
    exact specialOrthogonal_mul (exp_skew_specialOrthogonal K (hks K (by simp)) t)
      (ih (fun L hL => hks L (by simp [hL])))

theorem ising_suzuki_specialOrthogonal (n k : ℕ) (t : ℝ) (r : ℕ) :
    IsSpecialOrthogonal (singleParticleSuzukiWord n k t r).prod := by
  simp only [singleParticleSuzukiWord, List.prod_flatten, List.map_replicate,
    List.prod_replicate]
  exact specialOrthogonal_pow (real_word_specialOrthogonal _
    (realSuzukiGenerators_skew _ (singleParticle_generators_skew n) k) (t/r)) r

theorem ising_ideal_specialOrthogonal (n : ℕ) (t : ℝ) :
    IsSpecialOrthogonal (NormedSpace.exp (t • (fieldMatrix n + bondMatrix n))) :=
  exp_skew_specialOrthogonal _ (isSkew_add (fieldMatrix_skew n) (bondMatrix_skew n)) t

/-- Real-vector coefficients can be recovered by an anticommutator. -/
theorem majorana_combination_car {n : ℕ} (v : MajoranaIndex n → ℝ)
    (r : MajoranaIndex n) :
    majoranaCombination v * majorana r + majorana r * majoranaCombination v =
      (2 * v r) • (1 : Register n) := by
  calc
    _ = ∑ p, v p • (majorana p * majorana r + majorana r * majorana p) := by
      simp only [majoranaCombination, Finset.sum_mul, Finset.mul_sum,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, Finset.sum_add_distrib]
    _ = _ := by simp [majorana_car, smul_ite, smul_smul, mul_comm]

/-- The real Majorana generating subspace is faithful, including the n=0 boundary. -/
theorem majorana_combination_injective (n : ℕ) :
    Function.Injective (majoranaCombination (n := n)) := by
  intro v w h
  funext r
  have hc := congrArg (fun M : Register n => M * majorana r + majorana r * M) h
  rw [majorana_combination_car, majorana_combination_car] at hc
  have he := congrArg (fun M : Register n => (M (fun _ => 0) (fun _ => 0)).re) hc
  have hreal : 2 * v r = 2 * w r := by simpa using he
  linarith

/-- A spin operator has at most one real matrix action in the fixed convention. -/
theorem majorana_action_unique {n : ℕ} {U : Register n} {O P : SingleParticle n}
    (hO : MajoranaAction U O) (hP : MajoranaAction U P) : O = P := by
  apply Matrix.ext_of_mulVec_single
  intro r
  apply majorana_combination_injective n
  exact (hO (Pi.single r 1)).symm.trans (hP (Pi.single r 1))

/-- Negative physical time is the adjoint of the same ideal evolution. -/
theorem ising_ideal_adjoint (n : ℕ) (t : ℝ) :
    (NormedSpace.exp (t • (isingGenerators n).sum))ᴴ =
      NormedSpace.exp ((-t) • (isingGenerators n).sum) := by
  rw [← rho_ising_hamiltonian]
  rw [← Matrix.exp_conjTranspose]
  simp only [Matrix.conjTranspose_smul, star_trivial,
    rho_antiHermitian _ (isSkew_add (fieldMatrix_skew n) (bondMatrix_skew n)),
    smul_neg, neg_smul]

/-- The relative error operator uses the original ideal and actual spin word. -/
def relativeSpinWord (n k : ℕ) (t : ℝ) (r : ℕ) : Register n :=
  (NormedSpace.exp (t • (isingGenerators n).sum))ᴴ *
    (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod

def relativeRealWord (n k : ℕ) (t : ℝ) (r : ℕ) : SingleParticle n :=
  NormedSpace.exp ((-t) • (fieldMatrix n + bondMatrix n)) *
    (singleParticleSuzukiWord n k t r).prod

theorem ising_relative_action (n k : ℕ) (t : ℝ) (r : ℕ) :
    MajoranaAction (relativeSpinWord n k t r) (relativeRealWord n k t r) := by
  rw [relativeSpinWord, relativeRealWord, ising_ideal_adjoint]
  exact majorana_action_mul (ising_ideal_action n (-t)) (ising_suzuki_action n k t r)

theorem ising_relative_specialOrthogonal (n k : ℕ) (t : ℝ) (r : ℕ) :
    IsSpecialOrthogonal (relativeRealWord n k t r) :=
  specialOrthogonal_mul (ising_ideal_specialOrthogonal n (-t))
    (ising_suzuki_specialOrthogonal n k t r)

/-- The source word remains a legal unitary at zero repetitions as well. -/
theorem ising_suzuki_unitary (n k : ℕ) (t : ℝ) (r : ℕ) :
    (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod ∈
      Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  by_cases hr : r = 0
  · subst r
    simp [Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord]
  · exact (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursive_suzuki_actual_simulation_and_cost _
      (isingGenerators n) k r t (ising_generators_antiHermitian n)
        (Nat.pos_of_ne_zero hr)).1

theorem ising_ideal_unitary (n : ℕ) (t : ℝ) :
    NormedSpace.exp (t • (isingGenerators n).sum) ∈
      Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [← rho_ising_hamiltonian]
  exact exp_rho_unitary _ (isSkew_add (fieldMatrix_skew n) (bondMatrix_skew n)) t

theorem ising_relative_unitary (n k : ℕ) (t : ℝ) (r : ℕ) :
    relativeSpinWord n k t r ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [relativeSpinWord, ising_ideal_adjoint]
  exact (Matrix.unitaryGroup (Fin n → Fin 2) ℂ).mul_mem
    (ising_ideal_unitary n (-t)) (ising_suzuki_unitary n k t r)

/-- The real ledger has exactly as many visits as the original frozen spin word. -/
theorem ising_suzuki_matching_lengths (n k : ℕ) (t : ℝ) (r : ℕ) :
    (singleParticleSuzukiWord n k t r).length =
      (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).length := by
  rw [Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord, ising_generators_rho,
    ← rho_realSuzukiGenerators]
  simp only [singleParticleSuzukiWord, List.length_flatten, List.map_replicate,
    List.sum_replicate, List.length_map]

theorem real_fourth_order_visits (n : ℕ) (t : ℝ) (r : ℕ) :
    (singleParticleSuzukiWord n 1 t r).length = 10 * (2*n-1) * r := by
  rw [ising_suzuki_matching_lengths]
  exact ising_fourth_order_visits n t r

/-- The relative operator preserves exactly the original full-spin operator error. -/
theorem ising_relative_error_norm (n k : ℕ) (t : ℝ) (r : ℕ) :
    ‖relativeSpinWord n k t r - 1‖ =
      ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ := by
  have hc : NormedSpace.exp ((-t) • (isingGenerators n).sum) *
      NormedSpace.exp (t • (isingGenerators n).sum) = 1 := by
    rw [neg_smul, ← Matrix.exp_add_of_commute _ _
      (Commute.refl (t • (isingGenerators n).sum)).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  have he : relativeSpinWord n k t r - 1 =
      NormedSpace.exp ((-t) • (isingGenerators n).sum) *
        ((Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
          NormedSpace.exp (t • (isingGenerators n).sum)) := by
    rw [relativeSpinWord, ising_ideal_adjoint, mul_sub, hc]
  rw [he]
  exact CStarRing.norm_mem_unitary_mul _ (ising_ideal_unitary n (-t))

/-- This action deliberately cannot select between the two spin signs. -/
theorem majorana_action_neg_iff {n : ℕ} (U : Register n) (O : SingleParticle n) :
    MajoranaAction (-U) O ↔ MajoranaAction U O := by
  simp only [MajoranaAction, Matrix.conjTranspose_neg, neg_mul, mul_neg, neg_neg]

#print axioms ising_relative_error_norm
#print axioms majorana_action_neg_iff

#print axioms ising_suzuki_unitary
#print axioms ising_ideal_unitary
#print axioms ising_relative_unitary
#print axioms ising_suzuki_matching_lengths
#print axioms real_fourth_order_visits

#print axioms specialOrthogonal_one
#print axioms specialOrthogonal_mul
#print axioms specialOrthogonal_pow
#print axioms exp_skew_specialOrthogonal
#print axioms real_word_specialOrthogonal
#print axioms ising_suzuki_specialOrthogonal
#print axioms ising_ideal_specialOrthogonal
#print axioms majorana_combination_car
#print axioms majorana_combination_injective
#print axioms majorana_action_unique
#print axioms ising_ideal_adjoint
#print axioms ising_relative_action
#print axioms ising_relative_specialOrthogonal

end TrotterConnectedIsingResearch
