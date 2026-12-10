import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.IntegerFourthRootSelector
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingOrderedBudget
open Qatlib.Concepts.FinitePrecision.ComputableInput.IntegerFourthRootSelector Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch Qatlib.Foundations.OperatorErrors.OperatorError
/-! A computable integer selector for the same original connected execution.
The certified envelope follows from the unchanged ordered budget. Its factor
two comparison concerns sufficient arithmetic certificates, not actual error. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 500000
namespace TrotterConnectedIsingResearch.IntegerSegments
open Matrix Qatlib.Concepts.FinitePrecision.ComputableInput.IntegerFourthRootSelector
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Clear denominators in 120000 n (u/v)^5 / (e/f). -/
def numerator (n u f : ℕ) : ℕ := 120000*n*u^5*f

def denominator (v e : ℕ) : ℕ := v^5*e

def rationalPlan (n u v e f : ℕ) : Selection :=
  fastSelect (numerator n u f) (denominator v e)

@[simp] theorem rationalPlan_eq_select (n u v e f : ℕ) :
    rationalPlan n u v e f = select (numerator n u f) (denominator v e) :=
  fastSelect_eq_select _ _

theorem denominator_pos (v e : ℕ) (hv : 0 < v) (he : 0 < e) :
    0 < denominator v e := by unfold denominator; positivity

theorem rationalPlan_certificate (n u v e f : ℕ) (hv : 0 < v) (he : 0 < e) :
    numerator n u f ≤ denominator v e * (rationalPlan n u v e f).segments^4 := by
  simpa only [rationalPlan_eq_select] using!
    select_success (numerator n u f) (denominator v e) (denominator_pos v e hv he)

theorem integer_certificate_scalar (n u v e f r : ℕ)
    (hv : 0 < v) (he : 0 < e) (hf : 0 < f) (hr : 0 < r)
    (hcert : numerator n u f ≤ denominator v e*r^4) :
    (120000 : ℝ)*n*((u : ℝ)/v)^5/(r : ℝ)^4 ≤ (e : ℝ)/f := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hdR : (0 : ℝ) < denominator v e := by
    exact_mod_cast denominator_pos v e hv he
  have hc : (numerator n u f : ℝ) ≤ (denominator v e : ℝ)*(r : ℝ)^4 := by
    exact_mod_cast hcert
  have ratio : (numerator n u f : ℝ)/(denominator v e : ℝ) =
      ((120000 : ℝ)*n*((u : ℝ)/v)^5)/((e : ℝ)/f) := by
    simp only [numerator, denominator, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    field_simp [hvR.ne', heR.ne', hfR.ne']
  have hc' : (numerator n u f : ℝ)/(denominator v e : ℝ) ≤ (r : ℝ)^4 :=
    (div_le_iff₀ hdR).mpr (by simpa [mul_comm] using! hc)
  rw [ratio] at hc'
  have hm := (div_le_iff₀ (div_pos heR hfR)).mp hc'
  exact (div_le_iff₀ (pow_pos hrR 4)).mpr (by simpa [mul_comm] using! hm)

/-- The all-time ordered upper bound retains every original generator visit. -/
theorem actual_enclosed_upper (n u v r : ℕ) (t : ℝ)
    (hr : 0 < r) (henv : |t| ≤ (u : ℝ)/v) :
    ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤
      (120000 : ℝ)*n*((u : ℝ)/v)^5/(r : ℝ)^4 := by
  calc
    _ ≤ isingOrderedBudget n*|t|^5/(5*(r : ℝ)^4) :=
      (original_ising_ordered_upper n t r hr).trans (min_le_left _ _)
    _ ≤ (600000*(n : ℝ))*|t|^5/(5*(r : ℝ)^4) := by
      gcongr
      exact isingOrderedBudget_linear_le n
    _ = (120000 : ℝ)*n*|t|^5/(r : ℝ)^4 := by ring
    _ ≤ _ := by gcongr

/-- One actual run: positive selected r, accuracy, unitarity, original visits
and the comparison count of the very same returned Selection. -/
theorem actual_rational_selected (n u v e f : ℕ) (t : ℝ)
    (hv : 0 < v) (he : 0 < e) (hf : 0 < f)
    (henv : |t| ≤ (u : ℝ)/v) :
    let out := rationalPlan n u v e f
    0 < out.segments ∧
      (recursiveSuzukiWord (isingGenerators n) 1 t out.segments).prod ∈
        Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
      ‖(recursiveSuzukiWord (isingGenerators n) 1 t out.segments).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ (e : ℝ)/f ∧
      (recursiveSuzukiWord (isingGenerators n) 1 t out.segments).length =
        10*(2*n-1)*out.segments ∧ out.comparisons ≤ (numerator n u f).size := by
  try dsimp only
  have hr : 0 < (rationalPlan n u v e f).segments := by
    simpa only [rationalPlan_eq_select] using! select_pos (numerator n u f) (denominator v e)
  refine ⟨hr, ising_suzuki_unitary n 1 t _, ?_, ising_fourth_order_visits n t _, ?_⟩
  · exact (actual_enclosed_upper n u v _ t hr henv).trans
      (integer_certificate_scalar n u v e f _ hv he hf hr
        (rationalPlan_certificate n u v e f hv he))
  · simpa only [rationalPlan_eq_select] using!
      select_comparisons (numerator n u f) (denominator v e)

theorem rationalPlan_lt_twice (n u v e f s : ℕ) (hs : 0 < s)
    (hcert : numerator n u f ≤ denominator v e*s^4) :
    (rationalPlan n u v e f).segments < 2*s := by
  simpa only [rationalPlan_eq_select] using!
    select_lt_twice (numerator n u f) (denominator v e) s hs hcert

theorem rationalPlan_zero_signal (n u v e f : ℕ) (hz : n = 0 ∨ u = 0) :
    rationalPlan n u v e f = ⟨1, 0⟩ := by
  rcases hz with h | h <;>
    simp [rationalPlan, numerator, h, fastSelect_eq_select, select_zero]

theorem numerator_size (n u f : ℕ) :
    (numerator n u f).size ≤ 17+n.size+5*u.size+f.size := by
  have h1 := size_mul_le 120000 n
  have h2 := size_mul_le (120000*n) (u^5)
  have h3 := size_mul_le (120000*n*u^5) f
  have hp := size_fifth_le u
  have hconst : Nat.size 120000 = 17 := by decide
  simp only [hconst] at h1
  unfold numerator
  omega

theorem denominator_size (v e : ℕ) :
    (denominator v e).size ≤ 5*v.size+e.size :=
  (size_mul_le _ _).trans (Nat.add_le_add_right (size_fifth_le v) _)

/-- Bit lengths and comparison count, not an unproved machine-time claim. -/
theorem rationalPlan_bit_resources (n u v e f : ℕ) :
    (rationalPlan n u v e f).comparisons ≤ 17+n.size+5*u.size+f.size ∧
      (rationalPlan n u v e f).segments.size ≤ 18+n.size+5*u.size+f.size ∧
      ∀ r ≤ 2^(numerator n u f).size,
        (denominator v e*r^4).size ≤
          68+4*n.size+20*u.size+5*v.size+e.size+4*f.size := by
  simp only [rationalPlan_eq_select]
  have hn := numerator_size n u f
  have hd := denominator_size v e
  have hc := select_comparisons (numerator n u f) (denominator v e)
  have ho := select_output_size (numerator n u f) (denominator v e)
  refine ⟨hc.trans hn, ?_, ?_⟩
  · change (select (numerator n u f) (denominator v e)).segments.size ≤ _
    omega
  · intro r hr
    have hm := comparison_operand_size (denominator v e) (numerator n u f).size r hr
    omega

#print axioms denominator_pos
#print axioms rationalPlan_eq_select
#print axioms rationalPlan_certificate
#print axioms integer_certificate_scalar
#print axioms actual_enclosed_upper
#print axioms actual_rational_selected
#print axioms rationalPlan_lt_twice
#print axioms rationalPlan_zero_signal
#print axioms numerator_size
#print axioms denominator_size
#print axioms rationalPlan_bit_resources
end TrotterConnectedIsingResearch.IntegerSegments
