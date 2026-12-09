import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeUniformRemainder
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeConsumer
import Qatlib.Concepts.TrotterFormula.GeneralOrder.CommutatorTaylorTools
import Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! All-positive-step centered transport for the original near-opposite word.
The perturbation factor is retained before any norm lower bound is taken. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
open Qatlib.Foundations.OperatorErrors.OperatorError
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator ContDiff

/-- The original analytic constants T and V, not fitted numerical constants. -/
def transportMassBound (k : ℕ) : ℝ :=
  remainderMassBound k + (coefficientMassBound k+1)*coefficientEnvelope k (2*k+3)/2

def simulationMassBound (k : ℕ) : ℝ :=
  coefficientEnvelope k (2*k+3)+transportMassBound k

def totalTimeWindow (k : ℕ) : ℝ :=
  min (min 1 (1/coefficientMassBound k))
    (min (leadingConstant k/(4*transportMassBound k)) (1/(8*simulationMassBound k)))

def stepScale (k : ℕ) (t : ℝ) (r : ℕ) : ℝ :=
  |t|^(2*k+3)/(r : ℝ)^(2*k+2)

theorem transportMassBound_pos (k : ℕ) : 0 < transportMassBound k := by
  have hM := coefficientMassBound_ge_two k
  have hL := coefficientEnvelope_pos k (2*k+3)
  have hR := remainderMassBound_pos k
  unfold transportMassBound
  positivity

theorem simulationMassBound_pos (k : ℕ) : 0 < simulationMassBound k :=
  add_pos (coefficientEnvelope_pos k _) (transportMassBound_pos k)

theorem totalTimeWindow_pos (k : ℕ) : 0 < totalTimeWindow k := by
  have hM := coefficientMassBound_ge_two k
  have hT := transportMassBound_pos k
  have hV := simulationMassBound_pos k
  have hc := leadingConstant_pos k
  unfold totalTimeWindow
  positivity

/-- Every skew-Hermitian exponential has a linear increment bound in the same
operator norm, without an exponential dimension-dependent multiplier. -/
theorem skew_exp_increment {I : Type} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (hH : Hᴴ = -H) (t : ℝ) :
    ‖NormedSpace.exp (t • H)-1‖ ≤ |t| *‖H‖ := by
  have hd (u : ℝ) : iteratedDeriv 1 (fun s : ℝ => NormedSpace.exp (s • H)) u =
      H*NormedSpace.exp (u • H) := by
    rw [iteratedDeriv_one]
    exact (hasDerivAt_exp_smul_const' H u).deriv
  have hb (u : ℝ) (_ : u ∈ Set.uIcc (0 : ℝ) t) :
      ‖iteratedDeriv 1 (fun s : ℝ => NormedSpace.exp (s • H)) u‖ ≤ ‖H‖ := by
    rw [hd]
    have hu := l2_norm_unitary_le_one (general_trotter_exp_unitary H u hH)
    exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg H])
  have h := pf_taylor_before_norm_bound (fun s : ℝ => NormedSpace.exp (s • H))
    (trotter_exp_contDiff H) 1 t ‖H‖ (norm_nonneg _) hb
  simpa [pfTaylorBefore,mul_comm] using h

theorem skew_word_increment {I : Type} [Fintype I] [DecidableEq I]
    (xs : List (Matrix I I ℂ)) (hxs : ∀ X ∈ xs,Xᴴ = -X) (t : ℝ) :
    ‖suzukiExponentialWord xs t-1‖ ≤ |t| *suzukiMass xs := by
  induction xs with
  | nil => simp [suzukiExponentialWord,suzukiMass]
  | cons X xs ih =>
    have hX := hxs X (List.mem_cons_self ..)
    have htail : ∀ Y ∈ xs,Yᴴ = -Y := fun Y hY => hxs Y (List.mem_cons_of_mem X hY)
    have hn := l2_norm_unitary_le_one (pf_word_unitary xs t htail)
    have he : suzukiExponentialWord (X::xs) t-1 =
        (NormedSpace.exp (t • X)-1)*suzukiExponentialWord xs t +
          (suzukiExponentialWord xs t-1) := by
      simp only [suzukiExponentialWord,List.map_cons,List.prod_cons]
      noncomm_ring
    rw [he]
    calc
      _ ≤ ‖(NormedSpace.exp (t • X)-1)*suzukiExponentialWord xs t‖+
          ‖suzukiExponentialWord xs t-1‖ := norm_add_le _ _
      _ ≤ ‖NormedSpace.exp (t • X)-1‖+‖suzukiExponentialWord xs t-1‖ := by
        gcongr
        exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (NormedSpace.exp (t • X)-1)])
      _ ≤ |t| *‖X‖+|t| *suzukiMass xs := add_le_add (skew_exp_increment X hX t) (ih htail)
      _ = _ := by simp only [suzukiMass,List.map_cons,List.sum_cons]; ring

theorem near_actual_mass (k : ℕ) (ε : ℝ) (hε : |ε| ≤ 1) :
    suzukiMass (recursiveSuzukiGenerators [nearA ε,nearB ε] k) ≤ coefficientMassBound k := by
  have hl (xs : List (Polynomial LocalMatrix)) :
      suzukiMass (xs.map (polynomialEval ε)) ≤ polynomialListMass xs := by
    induction xs with
    | nil => simp [suzukiMass,polynomialListMass]
    | cons p xs ih =>
      have hp : ‖polynomialEval ε p‖ ≤ polynomialMass p := by
        simpa using polynomialEval_order_bound p 0 ε hε (by intro n hn; omega)
      exact add_le_add hp ih
  have he := polynomialSuzuki_eval [polynomialA,polynomialB] k ε
  simp only [List.map_cons,List.map_nil,polynomialA_eval,polynomialB_eval] at he
  rw [← he]
  exact (hl _).trans (polynomial_source_mass k)

/-- The all-order analogue of the old fifth-degree transport lemma. -/
theorem contraction_power_centered_majorant {I : Type} [Fintype I] [DecidableEq I]
    (W U D : Matrix I I ℂ) (d r : ℕ) (h E R L M : ℝ)
    (hr : 0 < r) (hW : ‖W‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    (hE : 0 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hD : ‖D‖ ≤ E*L) (hrem : ‖W-U-h^d • D‖ ≤ E*R*|h|^(d+1))
    (hinc : ‖W-1‖+‖U-1‖ ≤ M*|h|) :
    ‖W^r-U^r-((r : ℝ)*h^d) • D‖ ≤
      E*(R+M*L/2)*(r : ℝ)^2*|h|^(d+1) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hcoef : 0 ≤ (r : ℝ)*((r : ℝ)-1)/2 := by positivity
  have hn : ‖h^d • D‖ = |h|^d*‖D‖ := by rw [norm_smul,Real.norm_eq_abs,abs_pow]
  have he := TrotterPauliResearch.contraction_power_centered W U (h^d • D) hW hU r
  rw [smul_smul,hn] at he
  have hb : (r : ℝ)*R+(r : ℝ)*((r : ℝ)-1)/2*L*M ≤
      (R+M*L/2)*(r : ℝ)^2 := by
    nlinarith [mul_nonneg hR (show 0 ≤ (r : ℝ)^2-r by nlinarith),
      mul_nonneg (mul_nonneg hL hM) (show 0 ≤ (r : ℝ) by positivity)]
  calc
    _ ≤ _ := he
    _ ≤ (r : ℝ)*(E*R*|h|^(d+1)) +
        ((r : ℝ)*((r : ℝ)-1)/2)*(|h|^d*(E*L))*(M*|h|) := by gcongr
    _ = E*((r : ℝ)*R+(r : ℝ)*((r : ℝ)-1)/2*L*M)*|h|^(d+1) := by simp only [pow_succ]; ring
    _ ≤ E*((R+M*L/2)*(r : ℝ)^2)*|h|^(d+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hE) (by positivity)
    _ = _ := by ring

/-- The same uncompressed local word, before taking a lower norm. -/
theorem near_centered_power (k r : ℕ) (ε h : ℝ) (hr : 0 < r) (hε : |ε| ≤ 1)
    (hh : |h| ≤ 1/coefficientMassBound k) :
    ‖suzukiExponentialWord (recursiveSuzukiGenerators [nearA ε,nearB ε] k) h ^ r -
        (NormedSpace.exp (h • (ε • axisY)))^r -
          ((r : ℝ)*h^(2*k+3)) • normalizedDefect k ε‖ ≤
      |ε| *transportMassBound k*(r : ℝ)^2*|h|^(2*k+4) := by
  have hinput : ∀ X ∈ [nearA ε,nearB ε],Xᴴ = -X := by
    intro X hX
    simp at hX
    rcases hX with rfl | rfl
    · exact (near_antiHermitian ε).1
    · exact (near_antiHermitian ε).2
  have hxs := recursiveSuzukiGenerators_antiHermitian [nearA ε,nearB ε] k hinput
  have hH : (ε • axisY)ᴴ = -(ε • axisY) := by
    rw [← near_sum]
    rw [Matrix.conjTranspose_add,(near_antiHermitian ε).1,(near_antiHermitian ε).2]
    abel
  have hU := l2_norm_unitary_le_one (general_trotter_exp_unitary (ε • axisY) h hH)
  have hW := l2_norm_unitary_le_one (pf_word_unitary _ h hxs)
  have hnorm : ‖ε • axisY‖=|ε| := by
    rw [norm_smul,Real.norm_eq_abs]
    change |ε| *‖TrotterPauliResearch.iX‖=|ε|
    rw [TrotterPauliResearch.pauli_generator_norms.1,mul_one]
  have hinc : ‖suzukiExponentialWord (recursiveSuzukiGenerators [nearA ε,nearB ε] k) h-1‖+
      ‖NormedSpace.exp (h • (ε • axisY))-1‖ ≤ (coefficientMassBound k+1)*|h| := by
    have hi := add_le_add (skew_word_increment _ hxs h) (skew_exp_increment _ hH h)
    rw [hnorm] at hi
    calc
      _ ≤ _ := hi
      _ ≤ |h| *coefficientMassBound k+|h| *1 :=
        add_le_add (mul_le_mul_of_nonneg_left (near_actual_mass k ε hε) (abs_nonneg h))
          (mul_le_mul_of_nonneg_left hε (abs_nonneg h))
      _ = _ := by ring
  have hM := coefficientMassBound_ge_two k
  simpa only [transportMassBound,show 2*k+3+1=2*k+4 by omega] using
    contraction_power_centered_majorant _ _ (normalizedDefect k ε) (2*k+3) r h |ε|
      (remainderMassBound k) (coefficientEnvelope k (2*k+3)) (coefficientMassBound k+1)
      hr hW hU (abs_nonneg _) (remainderMassBound_pos k).le
      (coefficientEnvelope_pos k _).le (by positivity)
      (normalizedDefect_upper k ε hε) (near_uniform_remainder k ε h hε hh) hinc

#print axioms totalTimeWindow_pos
#print axioms skew_exp_increment
#print axioms skew_word_increment
#print axioms near_actual_mass
#print axioms contraction_power_centered_majorant
#print axioms near_centered_power
end TrotterNearOppositeResearch
