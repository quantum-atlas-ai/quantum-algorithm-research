import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLeadingMass
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticUncoupledLeadingLower
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! The actual coupled-chain leading coefficient has a dimension-linear
coupling perturbation bound and a nonzero, k-only coupling window. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterNearOppositeResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem originalLeading_upper (N k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    ‖originalLeading N k ε g‖ ≤
      (N : ℝ)*|ε| *nonquadraticBudgetConstant k/(2*k+3 : ℝ) := by
  rw [originalLeading_eq_core]
  have h := (jointEval_epsilon_bound _ ε g hε hg
    (epsilonShift_constant (originalLeadingCore N k) g)).trans
      (mul_le_mul_of_nonneg_left (jointMass_epsilonShift_le _) (abs_nonneg ε))
  exact h.trans ((mul_le_mul_of_nonneg_left (originalLeadingCore_mass N k)
    (abs_nonneg ε)).trans_eq (by ring))

/-- The difference is extracted in the formal coupling variable; numerical
parameter division or an assumed leading defect identity is not used. -/
theorem originalLeading_coupling_bound (N k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    ‖originalLeading N k ε g-originalLeading N k ε 0‖ ≤
      (N : ℝ)*|ε*g| *nonquadraticBudgetConstant k/(2*k+3 : ℝ) := by
  let Q := originalLeadingCore N k
  let r := jointAtCoupling g Q-jointAtCoupling 0 Q
  have he : originalLeading N k ε g-originalLeading N k ε 0 =
      ε • polynomialEval ε r := by
    rw [originalLeading_eq_epsilonCore, originalLeading_eq_epsilonCore]
    simp only [r, Q, jointEval_apply, map_sub, smul_sub]
  have hb : ‖polynomialEval ε r‖ ≤ polynomialMass r := by
    have h := polynomialEval_order_bound r 0 ε hε (by intro n hn; omega)
    simpa only [pow_zero, one_mul] using h
  have hc : polynomialMass r ≤ |g| *jointMass Q :=
    jointAtCoupling_difference_mass_le Q g hg
  rw [he, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |ε| *(|g| *jointMass Q) :=
      mul_le_mul_of_nonneg_left (hb.trans hc) (abs_nonneg ε)
    _ ≤ |ε| *(|g| *((N : ℝ)*nonquadraticBudgetConstant k/(2*k+3 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (originalLeadingCore_mass N k) (abs_nonneg g))
        (abs_nonneg ε)
    _ = _ := by rw [abs_mul]; ring

def couplingLeadingWindow (k : ℕ) : ℝ :=
  min 1 (leadingConstant k*(2*k+3)/(4*(nonquadraticBudgetConstant k+1)))

theorem couplingLeadingWindow_pos (k : ℕ) : 0 < couplingLeadingWindow k := by
  unfold couplingLeadingWindow
  exact lt_min (by norm_num) (div_pos
    (mul_pos (leadingConstant_pos k) (by positivity))
    (mul_pos (by norm_num) (by linarith [nonquadraticBudgetConstant_nonneg k])))

theorem couplingLeadingWindow_le_one (k : ℕ) : couplingLeadingWindow k ≤ 1 :=
  min_le_left _ _

private theorem coupling_window_loss (k : ℕ) (g : ℝ)
    (hg : |g| ≤ couplingLeadingWindow k) :
    |g| *nonquadraticBudgetConstant k/(2*k+3 : ℝ) ≤ leadingConstant k/4 := by
  have hd : (0 : ℝ) < 2*k+3 := by positivity
  have hden : (0 : ℝ) < 4*(nonquadraticBudgetConstant k+1) := by
    linarith [nonquadraticBudgetConstant_nonneg k]
  have hq : |g| ≤ leadingConstant k*(2*k+3)/(4*(nonquadraticBudgetConstant k+1)) :=
    hg.trans (min_le_right _ _)
  have hm := (le_div_iff₀ hden).mp hq
  apply (div_le_iff₀ hd).mpr
  nlinarith [abs_nonneg g]

/-- Both windows are k-only. The nonzero coupling is not scaled down with N
or with the future repetition count. This is a coefficient lower bound. -/
theorem coupled_leading_lower (N k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ perturbationWindow k) (hg : |g| ≤ couplingLeadingWindow k) :
    (N : ℝ)*|ε| *leadingConstant k/4 ≤ ‖originalLeading N k ε g‖ := by
  have heunit := hε.trans (perturbationWindow_le_one k)
  have hgunit := hg.trans (couplingLeadingWindow_le_one k)
  have hl := originalLeading_zero_coupling_lower N k ε hε
  have hc := originalLeading_coupling_bound N k ε g heunit hgunit
  have hm : (N : ℝ)*|ε*g| *nonquadraticBudgetConstant k/(2*k+3 : ℝ) ≤
      (N : ℝ)*|ε| *leadingConstant k/4 := by
    calc
      _ = ((N : ℝ)*|ε|) *
          (|g| *nonquadraticBudgetConstant k/(2*k+3 : ℝ)) := by rw [abs_mul]; ring
      _ ≤ ((N : ℝ)*|ε|) *(leadingConstant k/4) :=
        mul_le_mul_of_nonneg_left (coupling_window_loss k g hg)
          (mul_nonneg (Nat.cast_nonneg N) (abs_nonneg ε))
      _ = _ := by ring
  have ht : ‖originalLeading N k ε 0‖ ≤ ‖originalLeading N k ε g‖+
      ‖originalLeading N k ε g-originalLeading N k ε 0‖ := by
    have h := norm_sub_le (originalLeading N k ε g)
      (originalLeading N k ε g-originalLeading N k ε 0)
    have he : originalLeading N k ε g-
        (originalLeading N k ε g-originalLeading N k ε 0) =
        originalLeading N k ε 0 := by abel
    simpa only [he] using h
  linarith [hc.trans hm]

theorem coupled_leading_two_sided (N k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ perturbationWindow k) (hg : |g| ≤ couplingLeadingWindow k) :
    (N : ℝ)*|ε| *leadingConstant k/4 ≤ ‖originalLeading N k ε g‖ ∧
      ‖originalLeading N k ε g‖ ≤
        (N : ℝ)*|ε| *nonquadraticBudgetConstant k/(2*k+3 : ℝ) :=
  ⟨coupled_leading_lower N k ε g hε hg,
    originalLeading_upper N k ε g (hε.trans (perturbationWindow_le_one k))
      (hg.trans (couplingLeadingWindow_le_one k))⟩

theorem coupled_leading_ne_zero (N k : ℕ) (ε g : ℝ) (hN : 0 < N) (he : ε ≠ 0)
    (hε : |ε| ≤ perturbationWindow k) (hg : |g| ≤ couplingLeadingWindow k) :
    originalLeading N k ε g ≠ 0 := by
  apply norm_pos_iff.mp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ)*|ε| *leadingConstant k/4 :=
    div_pos (mul_pos (mul_pos hNr (abs_pos.mpr he)) (leadingConstant_pos k)) (by norm_num)
  exact lt_of_lt_of_le hpos
    (coupled_leading_lower N k ε g hε hg)

/-- An explicit positive coupling and perturbation for each order, valid at
all positive register sizes, rather than a coupling tending to zero with N. -/
theorem fixed_coupled_leading_family (k : ℕ) :
    let ε := perturbationWindow k/2
    let g := couplingLeadingWindow k/2
    0 < ε ∧ 0 < g ∧ ∀ N : ℕ, 0 < N → originalLeading N k ε g ≠ 0 := by
  dsimp only
  have he := perturbationWindow_pos k
  have hg := couplingLeadingWindow_pos k
  refine ⟨by linarith, by linarith, ?_⟩
  intro N hN
  apply coupled_leading_ne_zero N k _ _ hN (by linarith)
  · rw [abs_of_pos (by linarith : (0 : ℝ) < perturbationWindow k/2)]
    linarith
  · rw [abs_of_pos (by linarith : (0 : ℝ) < couplingLeadingWindow k/2)]
    linarith

/-- The same fixed half-window family satisfies the original unit-letter
norm condition, uniformly over register size. -/
theorem fixed_coupled_input_norms (N k : ℕ) :
    let ε := perturbationWindow k/2
    let g := couplingLeadingWindow k/2
    ∀ X ∈ input N ε g, ‖X‖ ≤ 1 := by
  dsimp only
  apply input_norm_le_one
  · rw [abs_of_pos (by linarith [perturbationWindow_pos k] :
      (0 : ℝ) < perturbationWindow k/2)]
    linarith [perturbationWindow_le_one k]
  · rw [abs_of_pos (by linarith [couplingLeadingWindow_pos k] :
      (0 : ℝ) < couplingLeadingWindow k/2)]
    linarith [couplingLeadingWindow_le_one k]

#print axioms originalLeading_upper
#print axioms originalLeading_coupling_bound
#print axioms couplingLeadingWindow_pos
#print axioms couplingLeadingWindow_le_one
#print axioms coupled_leading_lower
#print axioms coupled_leading_two_sided
#print axioms coupled_leading_ne_zero
#print axioms fixed_coupled_leading_family
#print axioms fixed_coupled_input_norms
end TrotterNonquadraticResearch
