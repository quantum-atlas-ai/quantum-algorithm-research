import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositePolynomialWindow
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
/-! The actual convergent error series and epsilon-uniform full-time tails. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem timeErrorCoefficient_hasSum (k : ℕ) (ε h : ℝ) :
    HasSum (fun n : ℕ => h^n • timeErrorCoefficient k n ε)
      (suzukiExponentialWord (recursiveSuzukiGenerators [nearA ε,nearB ε] k) h -
        NormedSpace.exp (h • (ε • axisY))) := by
  have hw := suzukiSeries_hasSum (recursiveSuzukiGenerators [nearA ε,nearB ε] k) h
  have hi : HasSum (fun n : ℕ => h^n • (((n.factorial : ℝ)⁻¹) • (ε • axisY)^n))
      (NormedSpace.exp (h • (ε • axisY))) := by
    convert NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (h • (ε • axisY)) using 1
    funext n
    simp only [_root_.smul_pow,smul_smul]
    congr 1
    ring
  simpa only [timeErrorCoefficient,smul_sub] using hw.sub hi

theorem timeErrorCoefficient_term_bound (k n : ℕ) (ε h : ℝ) (hε : |ε| ≤ 1) :
    ‖h^n • timeErrorCoefficient k n ε‖ ≤
      |ε| * (((|h| *coefficientMassBound k)^n/(n.factorial : ℝ)) +
        |h|^n/(n.factorial : ℝ)) := by
  rw [norm_smul,Real.norm_eq_abs,abs_pow]
  calc
    _ ≤ |h|^n * (|ε| * coefficientEnvelope k n) :=
      mul_le_mul_of_nonneg_left (timeErrorCoefficient_epsilon_bound k n ε hε) (by positivity)
    _ = _ := by rw [coefficientEnvelope,mul_pow]; ring

theorem timeErrorCoefficient_norm_tail_summable (k m : ℕ) (ε h : ℝ) (hε : |ε| ≤ 1) :
    Summable (fun n : ℕ => ‖h^(n+m) • timeErrorCoefficient k (n+m) ε‖) := by
  have hm : 0 ≤ coefficientMassBound k := le_trans (by norm_num) (coefficientMassBound_ge_two k)
  have ha := (general_trotter_scalar_tail (|h| *coefficientMassBound k) (by positivity) m).1
  have hb := (general_trotter_scalar_tail |h| (abs_nonneg h) m).1
  exact ((ha.add hb).mul_left |ε|).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => timeErrorCoefficient_term_bound k (n+m) ε h hε)

theorem timeErrorCoefficient_tsum_tail_bound (k m : ℕ) (ε h : ℝ) (hε : |ε| ≤ 1) :
    ‖∑' n : ℕ,h^(n+m) • timeErrorCoefficient k (n+m) ε‖ ≤
      |ε| * (((|h| *coefficientMassBound k)^m/(m.factorial : ℝ)) *
        Real.exp (|h| *coefficientMassBound k) +
          (|h|^m/(m.factorial : ℝ)) * Real.exp |h|) := by
  have hm : 0 ≤ coefficientMassBound k := le_trans (by norm_num) (coefficientMassBound_ge_two k)
  obtain ⟨ha,haBound⟩ := general_trotter_scalar_tail (|h| *coefficientMassBound k) (by positivity) m
  obtain ⟨hb,hbBound⟩ := general_trotter_scalar_tail |h| (abs_nonneg h) m
  have hg := (ha.add hb).mul_left |ε|
  have hn := timeErrorCoefficient_norm_tail_summable k m ε h hε
  calc
    _ ≤ ∑' n : ℕ,‖h^(n+m) • timeErrorCoefficient k (n+m) ε‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ,|ε| *
        (((|h| *coefficientMassBound k)^(n+m)/((n+m).factorial : ℝ)) +
          |h|^(n+m)/((n+m).factorial : ℝ)) :=
      hn.tsum_le_tsum (fun n => timeErrorCoefficient_term_bound k (n+m) ε h hε) hg
    _ = |ε| * ((∑' n : ℕ,(|h| *coefficientMassBound k)^(n+m)/((n+m).factorial : ℝ)) +
        ∑' n : ℕ,|h|^(n+m)/((n+m).factorial : ℝ)) := by
      rw [tsum_mul_left,ha.tsum_add hb]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add haBound hbBound) (abs_nonneg ε)

/-- A factorial epsilon-uniform tail for the same actual two-matrix word.
This estimate is valid at every time, before the small-window simplification. -/
theorem near_error_taylor_tail (k m : ℕ) (ε h : ℝ) (hε : |ε| ≤ 1) :
    ‖suzukiExponentialWord (recursiveSuzukiGenerators [nearA ε,nearB ε] k) h -
        NormedSpace.exp (h • (ε • axisY)) -
          ∑ n ∈ Finset.range m,h^n • timeErrorCoefficient k n ε‖ ≤
      |ε| * (((|h| *coefficientMassBound k)^m/(m.factorial : ℝ)) *
        Real.exp (|h| *coefficientMassBound k) +
          (|h|^m/(m.factorial : ℝ)) * Real.exp |h|) := by
  have hs : Summable (fun n : ℕ => h^n • timeErrorCoefficient k n ε) := by
    simpa only [Nat.add_zero] using
      (timeErrorCoefficient_norm_tail_summable k 0 ε h hε).of_norm
  have he := hs.sum_add_tsum_nat_add m
  rw [(timeErrorCoefficient_hasSum k ε h).tsum_eq] at he
  have ht : suzukiExponentialWord (recursiveSuzukiGenerators [nearA ε,nearB ε] k) h -
      NormedSpace.exp (h • (ε • axisY)) -
        ∑ n ∈ Finset.range m,h^n • timeErrorCoefficient k n ε =
      ∑' n : ℕ,h^(n+m) • timeErrorCoefficient k (n+m) ε := by
    rw [← he]
    abel
  rw [ht]
  exact timeErrorCoefficient_tsum_tail_bound k m ε h hε

#print axioms timeErrorCoefficient_hasSum
#print axioms timeErrorCoefficient_norm_tail_summable
#print axioms timeErrorCoefficient_tsum_tail_bound
#print axioms near_error_taylor_tail
end TrotterNearOppositeResearch
