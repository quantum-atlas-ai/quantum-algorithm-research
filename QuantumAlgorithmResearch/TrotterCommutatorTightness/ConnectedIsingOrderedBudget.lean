import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingBudgetGeometry
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingPrefixMass
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingUniformUpper
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch Qatlib.Foundations.OperatorErrors.OperatorError
/-! The actual connected family, measured by its unchanged raw ordered budget.
The coarse linear constant is separate from the unformalized exact profiles. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 150000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Qatlib TrotterIntegralResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

def isingOrderedBudget (n : ℕ) : ℝ :=
  orderedPrefixBudget (recursiveSuzukiGenerators (isingGenerators n) 1) 4

theorem isingOrderedBudget_nonneg (n : ℕ) : 0 ≤ isingOrderedBudget n :=
  orderedPrefixBudget_nonneg _ _

/-- Uniform in every chain size, including n=0 and n=1. -/
theorem isingOrderedBudget_linear_le (n : ℕ) :
    isingOrderedBudget n ≤ 600000*(n : ℝ) := by
  unfold isingOrderedBudget
  rw [ising_generators_rho, ← rho_realSuzukiGenerators]
  have hb := orderedPrefixBudget_rho_entryMass
    (realSuzukiGenerators (singleParticleGenerators n) 1)
    (realSuzukiGenerators_skew _ (singleParticle_generators_skew n) 1)
    4 (28/3) (by norm_num) (fourth_raw_column_mass_le n) (fourth_raw_row_mass_le n)
  calc
    _ ≤ (2*(28/3 : ℝ))^4 *
        ((realSuzukiGenerators (singleParticleGenerators n) 1).map entryMass).sum/4 := hb
    _ ≤ (2*(28/3 : ℝ))^4 * ((56/3 : ℝ)*(n : ℝ))/4 := by
      gcongr
      exact fourth_raw_total_entryMass_le n
    _ ≤ _ := by nlinarith only [Nat.cast_nonneg (α := ℝ) n]

/-- The source upper bound uses exactly this original budget, for all real t. -/
theorem original_ising_ordered_upper (n : ℕ) (t : ℝ) (r : ℕ) (hr : 0 < r) :
    ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤
      min (isingOrderedBudget n * |t|^5/(5*(r : ℝ)^4)) 2 := by
  refine le_min ?_ (original_ising_error_le_two n 1 t r)
  -- The inherited theorem fixes Classical.propDecidable internally. Transport
  -- its entire proposition, avoiding reduction through concrete spin matrices.
  let P (d : DecidableEq (Fin n → Fin 2)) : Prop :=
    letI : DecidableEq (Fin n → Fin 2) := d
    ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤
      orderedPrefixBudget (recursiveSuzukiGenerators (isingGenerators n) 1) 4 *
        |t|^5/(5*(r : ℝ)^4)
  have hp : P (fun a b => Classical.propDecidable (a=b)) := by
    have h := (recursive_suzuki_ordered_simulation_and_cost
      (isingGenerators n) 1 r t (ising_generators_antiHermitian n) hr).2.2
    simpa only [P, show 2*(1+1)=4 by decide, show 4+1=5 by decide] using! h
  have he : (fun a b : Fin n → Fin 2 => Classical.propDecidable (a=b)) =
      (inferInstance : DecidableEq (Fin n → Fin 2)) := Subsingleton.elim _ _
  have hpa : P (inferInstance : DecidableEq (Fin n → Fin 2)) := Eq.mp (congrArg P he) hp
  change P (inferInstance : DecidableEq (Fin n → Fin 2))
  exact hpa

/-- Parameter matching is to the same budget, raw execution and time window.
The coarse constant loses no power of n, t, r or the budget. -/
theorem original_ising_ordered_two_sided (n : ℕ) (hn : 2 ≤ n)
    (t : ℝ) (r : ℕ) (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    let Z := isingOrderedBudget n * |t|^5/(5*(r : ℝ)^4)
    min (Z/(4800000*Real.pi)) 1 ≤
      ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ ∧
    ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ min Z 2 := by
  try dsimp only
  refine ⟨?_, original_ising_ordered_upper n t r hr⟩
  apply le_trans (min_le_min_right 1 ?_) (original_ising_uniform_lower n hn t r hr ht)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hB := isingOrderedBudget_linear_le n
  have hscale : isingOrderedBudget n * |t|^5 ≤ 600000*(n : ℝ)*|t|^5 :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  calc
    _ ≤ (600000*(n : ℝ)*|t|^5/(5*(r : ℝ)^4))/(4800000*Real.pi) :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hscale (by positivity)) (by positivity)
    _ = _ := by
      field_simp [hrR.ne', Real.pi_ne_zero]
      ring

/-- Exact-real segment selection and literal visits, for the same budget.
This is an ideal exponential model; no finite gate/bit synthesis is claimed. -/
theorem original_ising_ordered_selected (n : ℕ) (t ε : ℝ) (hε : 0 < ε) :
    let r := orderedSegmentCount (isingOrderedBudget n) t ε 4
    let w := recursiveSuzukiWord (isingGenerators n) 1 t r
    0 < r ∧ w.prod ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
      w.length = 10*(2*n-1)*r ∧
      ‖w.prod - NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ ε := by
  have hs := ordered_selected_scalar_budget (isingOrderedBudget n) t ε 4
    (isingOrderedBudget_nonneg n) hε (by decide)
  refine ⟨hs.1, ising_suzuki_unitary n 1 t _, ising_fourth_order_visits n t _, ?_⟩
  exact ((original_ising_ordered_upper n t _ hs.1).trans (min_le_left _ _)).trans hs.2

#print axioms isingOrderedBudget_nonneg
#print axioms isingOrderedBudget_linear_le
#print axioms original_ising_ordered_upper
#print axioms original_ising_ordered_two_sided
#print axioms original_ising_ordered_selected
end TrotterConnectedIsingResearch
