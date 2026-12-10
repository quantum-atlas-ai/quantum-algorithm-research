import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingIntegerSegments
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingLabelLedger
open Qatlib.Concepts.FinitePrecision.ComputableInput.IntegerFourthRootSelector Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch Qatlib.Foundations.OperatorErrors.OperatorError
/-! Integer accuracy and physical-label tariffs for the very same execution.
The synthesis interface remains conditional on actual unitary factors and
their per-position approximation errors; no gate compiler is assumed. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 500000
noncomputable section
namespace TrotterConnectedIsingResearch.SelectedTariff
open Matrix Qatlib TrotterIntegralResearch
open IntegerSegments LabelLedger
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Accuracy, exact list identity and label tariffs share one selected run. -/
theorem selected_accuracy_and_tariff (n u v e f : ℕ) (t : ℝ)
    (cost : IsingLabel n → ℕ) (hv : 0 < v) (he : 0 < e) (hf : 0 < f)
    (henv : |t| ≤ (u : ℝ)/v) :
    let out := rationalPlan n u v e f
    let tags := taggedExecution (physicalLabels n) 1 t out.segments
    let w := recursiveSuzukiWord (isingGenerators n) 1 t out.segments
    0 < out.segments ∧
      tags.map (fun z => NormedSpace.exp (evaluateTag physicalGenerator z)) = w ∧
      w.prod ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
      ‖w.prod - NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ (e : ℝ)/f ∧
      w.length = 10*(2*n-1)*out.segments ∧
      labelCharge cost tags = 10*out.segments*
        ((∑ j : Fin n, cost (.inl j)) + ∑ b : Fin (n-1), cost (.inr b)) ∧
      out.comparisons ≤ (numerator n u f).size := by
  obtain ⟨hr, hu, herr, hl, hc⟩ := actual_rational_selected n u v e f t hv he hf henv
  exact ⟨hr, ising_execution_exponentials n 1 t _, hu, herr, hl,
    ising_fourth_label_charge n t _ cost, hc⟩

theorem selected_angle_fee_bound (n u v e f : ℕ) (t : ℝ)
    (fee : Tag (IsingLabel n) → ℕ) (cost : IsingLabel n → ℕ)
    (hfee : ∀ z ∈ taggedExecution (physicalLabels n) 1 t
        (rationalPlan n u v e f).segments, fee z ≤ cost z.2) :
    ((taggedExecution (physicalLabels n) 1 t (rationalPlan n u v e f).segments).map fee).sum ≤
      10*(rationalPlan n u v e f).segments*
        ((∑ j : Fin n, cost (.inl j)) + ∑ b : Fin (n-1), cost (.inr b)) := by
  exact (tag_fee_le_charge _ fee cost hfee).trans_eq (ising_fourth_label_charge n t _ cost)

/-- Necessary r for any successful actual run; no error monotonicity premise. -/
theorem successful_segment_power_lower (n : ℕ) (hn : 2 ≤ n) (t ε : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) (hε : 0 < ε) (hε1 : ε < 1)
    (herr : ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ ε) :
    (n : ℝ)*|t|^5/(40*Real.pi*ε) ≤ (r : ℝ)^4 := by
  have hlo := (original_ising_uniform_lower n hn t r hr ht).trans herr
  have hmain : (n : ℝ)*|t|^5/(40*Real.pi*(r : ℝ)^4) ≤ ε := by
    rcases min_le_iff.mp hlo with h | h
    · exact h
    · exact False.elim ((not_le_of_gt hε1) h)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hm := (div_le_iff₀ (by positivity : 0 < 40*Real.pi*(r : ℝ)^4)).mp hmain
  apply (div_le_iff₀ (by positivity : 0 < 40*Real.pi*ε)).mpr
  nlinarith only [hm]

theorem ising_word_unitary_entries (n k : ℕ) (t : ℝ) (r : ℕ) :
    ∀ U ∈ recursiveSuzukiWord (isingGenerators n) k t r,
      U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  intro U hU
  obtain ⟨xs, hxs, hU⟩ := List.mem_flatten.mp hU
  have he := List.eq_of_mem_replicate hxs
  subst xs
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hU
  exact general_trotter_exp_unitary A (t/r)
    (recursiveSuzukiGenerators_antiHermitian (isingGenerators n) k
      (ising_generators_antiHermitian n) A hA)

/-- Plan to epsilon/2 using integers, then allocate epsilon/(2 max(1,L))
to the actual full list. Unitarity, length and noise premises are explicit. -/
theorem integer_selected_noisy (n u v e f : ℕ) (t : ℝ) (V : List (Register n))
    (hv : 0 < v) (he : 0 < e) (hf : 0 < f) (henv : |t| ≤ (u : ℝ)/v) :
    let out := rationalPlan n u v e (2*f)
    let w := recursiveSuzukiWord (isingGenerators n) 1 t out.segments
    V.length = w.length →
    (∀ U ∈ V, U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) →
    (∀ j : ℕ, j < V.length → ‖V.getD j 0-w.getD j 0‖ ≤
      ((e : ℝ)/f)/(2*((max 1 V.length : ℕ) : ℝ))) →
    V.prod ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
      V.length = 10*(2*n-1)*out.segments ∧
      ‖V.prod - NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ (e : ℝ)/f := by
  try dsimp only
  intro hlen hV hn
  have hε : (0 : ℝ) < (e : ℝ)/f := by positivity
  obtain ⟨_, _, herr, hl, _⟩ := actual_rational_selected n u v e (2*f) t hv he
    (by positivity) henv
  have herr' : ‖(recursiveSuzukiWord (isingGenerators n) 1 t
      (rationalPlan n u v e (2*f)).segments).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ ((e : ℝ)/f)/2 := by
    convert herr using 1
    push_cast
    ring
  have hnoise := recursiveSuzuki_unitary_word_noise V
    (recursiveSuzukiWord (isingGenerators n) 1 t (rationalPlan n u v e (2*f)).segments)
    (((e : ℝ)/f)/(2*((max 1 V.length : ℕ) : ℝ))) (by positivity) hlen hV
    (ising_word_unitary_entries n 1 t _) hn
  refine ⟨(Matrix.unitaryGroup (Fin n → Fin 2) ℂ).list_prod_mem hV, hlen.trans hl, ?_⟩
  calc
    _ ≤ ‖V.prod-(recursiveSuzukiWord (isingGenerators n) 1 t
          (rationalPlan n u v e (2*f)).segments).prod‖ +
        ‖(recursiveSuzukiWord (isingGenerators n) 1 t
          (rationalPlan n u v e (2*f)).segments).prod -
            NormedSpace.exp (t • (isingGenerators n).sum)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((e : ℝ)/f)/2 + ((e : ℝ)/f)/2 := add_le_add
      (hnoise.trans (ordered_factor_error_budget V.length ((e : ℝ)/f) hε.le)) herr'
    _ = _ := by ring

#print axioms selected_accuracy_and_tariff
#print axioms selected_angle_fee_bound
#print axioms successful_segment_power_lower
#print axioms ising_word_unitary_entries
#print axioms integer_selected_noisy
end TrotterConnectedIsingResearch.SelectedTariff
