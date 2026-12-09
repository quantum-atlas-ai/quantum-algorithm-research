import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingSpinKernel
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Author-written literal consumers. These are not an independent-author
review and do not assert the still-missing full spin spectral theorem. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch.SpinKernelTests
open Matrix Qatlib.Concepts.TensorRegisters.RegisterModel
open scoped BigOperators Matrix.Norms.L2Operator

theorem full_register_center (n : ℕ) (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (hZ : ∀ j, U * jwZ j = jwZ j * U) (hY : ∀ j, U * jwY j = jwY j * U) :
    ∃ c : ℂ, U = c • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
  apply majorana_commutant_scalar
  rintro ⟨j, b⟩
  cases b with
  | false => simpa [majorana, Commute, SemiconjBy] using! hZ j
  | true => simpa [majorana, Commute, SemiconjBy] using! hY j

theorem literal_charge_two_sites (x y : Fin 2 → Fin 2) :
    chargeMatrix 2 x y = Z (x 0) (y 0) * Y (x 1) (y 1) := by
  norm_num [chargeMatrix, productMatrix, Fin.prod_univ_two, chargeLocal]

theorem literal_relative_kernel (n k : ℕ) (t : ℝ) (r : ℕ)
    (h : relativeRealWord n k t r = 1) :
    (NormedSpace.exp (t • (isingGenerators n).sum))ᴴ *
        (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod = 1 ∨
      (NormedSpace.exp (t • (isingGenerators n).sum))ᴴ *
        (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod = -1 :=
  ising_relative_kernel_sign n k t r h

theorem literal_log_lift (n k : ℕ) (t : ℝ) (r : ℕ) (L : SingleParticle n)
    (hL : ∀ p q, L p q = -L q p)
    (hE : relativeRealWord n k t r = NormedSpace.exp L) :
    relativeSpinWord n k t r =
        NormedSpace.exp ((1/4 : ℝ) • ∑ p, ∑ q, L p q • (majorana p * majorana q)) ∨
      relativeSpinWord n k t r =
        -NormedSpace.exp ((1/4 : ℝ) • ∑ p, ∑ q, L p q • (majorana p * majorana q)) :=
  ising_relative_vs_quadratic_lift n k t r L hL hE

/-- The identity SO action alone admits iI, even with det(U)=1 in two sites. -/
theorem complex_phase_counterexample :
    (Complex.I • (1 : Register 2)) ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ ∧
      MajoranaAction (Complex.I • (1 : Register 2)) 1 ∧
      (Complex.I • (1 : Register 2)).det = 1 ∧
      Complex.I • (1 : Register 2) ≠ 1 ∧ Complex.I • (1 : Register 2) ≠ -1 := by
  have hnot (a : ℂ) (ha : a.im = 0) : Complex.I • (1 : Register 2) ≠ a • (1 : Register 2) := by
    intro h
    have hd := congrArg (fun M : Register 2 => (M (fun _ => 0) (fun _ => 0)).im) h
    norm_num [ha] at hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp [smul_smul]
  · intro v
    simp [Matrix.conjTranspose_smul, smul_smul]
  · norm_num [Matrix.det_smul, Fintype.card_fun, pow_succ]
  · simpa using! hnot 1 (by simp)
  · simpa using! hnot (-1) (by simp)

theorem complex_phase_rejected (n : ℕ) :
    chargeHom n (Complex.I • (1 : Register n)) ≠ Complex.I • (1 : Register n) := by
  rw [chargeHom_scalar]
  intro h
  have hd := congrArg (fun M : Register n => (M (fun _ => 0) (fun _ => 0)).im) h
  norm_num at hd

theorem both_scalar_signs (n : ℕ) :
    MajoranaAction (1 : Register n) 1 ∧ MajoranaAction (-(1 : Register n)) 1 ∧
      chargeHom n 1 = 1 ∧ chargeHom n (-1) = -1 := by
  exact ⟨majorana_action_one n,
    (majorana_action_neg_iff 1 1).mpr (majorana_action_one n), map_one _, by simp⟩

theorem empty_chain_original (k r : ℕ) (t : ℝ) :
    relativeSpinWord 0 k t r = 1 := by
  have hn : Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiGenerators ([] : List (Register 0)) k = [] := by
    induction k with
    | zero => simp [Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiGenerators]
    | succ k ih => simp only [Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiGenerators, ih,
        List.map_nil, List.nil_append]
  simp [relativeSpinWord, isingGenerators, Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord, hn]

theorem trace_consumer (n k : ℕ) (t : ℝ) (r : ℕ) :
    (Matrix.trace ((NormedSpace.exp (t • (isingGenerators n).sum))ᴴ *
      (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod)).im = 0 :=
  ising_relative_trace_real n k t r

#print axioms full_register_center
#print axioms literal_charge_two_sites
#print axioms literal_relative_kernel
#print axioms literal_log_lift
#print axioms complex_phase_counterexample
#print axioms complex_phase_rejected
#print axioms both_scalar_signs
#print axioms empty_chain_original
#print axioms trace_consumer
end TrotterConnectedIsingResearch.SpinKernelTests
