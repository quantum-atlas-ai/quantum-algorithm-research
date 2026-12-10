import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticInput
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.GeneralOrder.ConjugationWordRemainders Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! The first unmatched normalized coefficient of the actual word is the
normalized sum of its actual prefix-conjugation coefficients. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator ContDiff Topology

def leadingCoefficient {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (H : Matrix I I ℂ) (p : ℕ) : Matrix I I ℂ :=
  suzukiSeries xs (p+1) - (((p+1).factorial : ℝ)⁻¹) • H^(p+1)

def prefixCoefficient {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (p : ℕ) : Matrix I I ℂ :=
  ∑ j : Fin xs.length, pfConjCoeff (xs.take j.val) (xs.getD j.val 0) p

def originalLeading (N k : ℕ) (ε g : ℝ) : RegisterMatrix N :=
  leadingCoefficient (recursiveSuzukiGenerators (input N ε g) k)
    (hamiltonian N ε g) (2*(k+1))

/-- The finite word coefficients are its factorial-normalized actual jets. -/
theorem word_normalized_jet {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (n : ℕ) :
    iteratedDeriv n (suzukiExponentialWord xs) 0 =
      (n.factorial : ℝ) • suzukiSeries xs n := by
  induction xs generalizing n with
  | nil =>
    change iteratedDeriv n (fun _ : ℝ => (1 : Matrix I I ℂ)) 0 = _
    cases n <;> simp [suzukiSeries, iteratedDeriv_const]
  | cons X xs ih =>
    change iteratedDeriv n
      (fun t : ℝ => NormedSpace.exp (t • X) * suzukiExponentialWord xs t) 0 = _
    rw [iteratedDeriv_fun_mul
      ((trotter_exp_contDiff X).contDiffAt.of_le (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤)))
      ((general_trotter_word_contDiff xs).contDiffAt.of_le
        (by exact_mod_cast (le_top : (n:ℕ∞)≤⊤)))]
    simp_rw [trotter_exp_jets, ih]
    rw [suzukiSeries, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
    have hf : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n-j).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    rw [mul_smul_comm, smul_mul_assoc, smul_smul,
      ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, smul_mul_assoc, smul_smul]
    congr 1
    field_simp
    nlinarith [hf]

/-- The actual prefix generator has precisely the summed conjugation jets. -/
theorem prefix_normalized_jet {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (p : ℕ) :
    iteratedDeriv p (pfLeftGenerator xs) 0 =
      (p.factorial : ℝ) • prefixCoefficient xs p := by
  have he : pfLeftGenerator xs = fun t =>
      ∑ j : Fin xs.length,
        pfConjWord (xs.take j.val) (xs.getD j.val 0) t := by
    funext t
    exact pfLeftGenerator_prefix_sum xs t
  rw [he, iteratedDeriv_fun_sum (fun j _ =>
    (pfConjWord_contDiff (xs.take j.val) (xs.getD j.val 0)).contDiffAt.of_le
      (by exact_mod_cast (le_top : (p:ℕ∞)≤⊤)))]
  simp_rw [pfConjWord_jet]
  exact Finset.smul_sum.symm

/-- Matching through p cancels every lower jet of the actual defect. The
remaining normalized coefficient is the prefix coefficient divided by p+1. -/
theorem leadingCoefficient_eq_prefix {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (H : Matrix I I ℂ) (p : ℕ) (hp : 0 < p)
    (hc : ∀ n ≤ p, suzukiSeries xs n = ((n.factorial : ℝ)⁻¹) • H^n) :
    leadingCoefficient xs H p =
      (((p+1 : ℕ) : ℝ)⁻¹) • prefixCoefficient xs p := by
  let W := suzukiExponentialWord xs
  let R := fun t : ℝ => pfLeftGenerator xs t - H
  have hW : ContDiff ℝ ∞ W := general_trotter_word_contDiff xs
  have hR : ContDiff ℝ ∞ R := (pfLeftGenerator_contDiff xs).sub contDiff_const
  have hlow : ∀ j < p, iteratedDeriv j R 0 = 0 :=
    pfLeftGenerator_defect_jets xs H p hc
  have hprod : iteratedDeriv p (fun t : ℝ => R t * W t) 0 =
      iteratedDeriv p R 0 := by
    rw [iteratedDeriv_fun_mul
      (hR.contDiffAt.of_le (by exact_mod_cast (le_top : (p:ℕ∞)≤⊤)))
      (hW.contDiffAt.of_le (by exact_mod_cast (le_top : (p:ℕ∞)≤⊤)))]
    rw [Finset.sum_eq_single p]
    · simp [W, suzukiExponentialWord]
    · intro j hj hjp
      have hjlt : j < p := by have := Finset.mem_range.mp hj; omega
      rw [hlow j hjlt]
      simp
    · simp
  have hd : (fun t : ℝ => deriv W t - H * W t) =
      (fun t : ℝ => R t * W t) := by
    funext t
    try dsimp only [W]
    rw [(pf_word_hasDerivAt_left_generator xs t).deriv]
    try dsimp only [R]
    noncomm_ring
  have hjets := congrArg (fun f : ℝ → Matrix I I ℂ => iteratedDeriv p f 0) hd
  change iteratedDeriv p (fun t : ℝ => deriv W t - H * W t) 0 =
    iteratedDeriv p (fun t : ℝ => R t * W t) 0 at hjets
  rw [iteratedDeriv_fun_sub
      (((contDiff_infty_iff_deriv.mp hW).2).contDiffAt.of_le
        (by exact_mod_cast (le_top : (p:ℕ∞)≤⊤)))
      ((contDiff_const.mul hW).contDiffAt.of_le
        (by exact_mod_cast (le_top : (p:ℕ∞)≤⊤))),
    ← iteratedDeriv_succ', iteratedDeriv_const_mul H
      (hW.contDiffAt.of_le (by exact_mod_cast (le_top : (p:ℕ∞)≤⊤))), hprod] at hjets
  have hrjet : iteratedDeriv p R 0 =
      (p.factorial : ℝ) • prefixCoefficient xs p := by
    change iteratedDeriv p (fun t : ℝ => pfLeftGenerator xs t - H) 0 = _
    rw [iteratedDeriv_fun_sub
      ((pfLeftGenerator_contDiff xs).contDiffAt.of_le
        (by exact_mod_cast (le_top : (p:ℕ∞)≤⊤)))
      ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => H)).contDiffAt.of_le
        (by exact_mod_cast (le_top : (p:ℕ∞)≤⊤))),
      iteratedDeriv_const, if_neg (Nat.ne_of_gt hp), sub_zero, prefix_normalized_jet]
  change iteratedDeriv (p+1) (suzukiExponentialWord xs) 0 -
      H * iteratedDeriv p (suzukiExponentialWord xs) 0 = _ at hjets
  rw [word_normalized_jet, word_normalized_jet, hc p le_rfl,
    smul_smul, mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero p),
    one_smul, ← pow_succ', hrjet] at hjets
  have hfac : (((p+1).factorial : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (p+1)
  have hratio : (((p+1).factorial : ℝ)⁻¹) * (p.factorial : ℝ) =
      (((p+1 : ℕ) : ℝ)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  have he := congrArg (fun v : Matrix I I ℂ => (((p+1).factorial : ℝ)⁻¹) • v) hjets
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hfac, one_smul,
    smul_smul, hratio] at he
  exact he

/-- The physical original input supplies matching automatically at every
Suzuki level, with its Hamiltonian and all original stage positions. -/
theorem originalLeading_eq_prefix (N k : ℕ) (ε g : ℝ) :
    originalLeading N k ε g =
      (((2*(k+1)+1 : ℕ) : ℝ)⁻¹) •
        prefixCoefficient (recursiveSuzukiGenerators (input N ε g) k) (2*(k+1)) := by
  apply leadingCoefficient_eq_prefix _ _ _ (by omega)
  intro n hn
  simpa only [input_sum] using
    recursive_suzuki_all_even_order_coefficients (Fin N → Fin 2) (input N ε g) k n hn

#print axioms leadingCoefficient
#print axioms prefixCoefficient
#print axioms originalLeading
#print axioms word_normalized_jet
#print axioms prefix_normalized_jet
#print axioms leadingCoefficient_eq_prefix
#print axioms originalLeading_eq_prefix
end TrotterNonquadraticResearch
