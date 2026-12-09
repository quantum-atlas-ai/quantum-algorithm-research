import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingSelectedTariff
open Qatlib.Concepts.FinitePrecision.ComputableInput.IntegerFourthRootSelector Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch Qatlib.Foundations.OperatorErrors.OperatorError
/-! Literal consumers: the returned integer, original coefficient/label list,
actual spin execution and resource ledger stay connected. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace TrotterConnectedIsingResearch.IntegerSegmentsTests
open Matrix Qatlib IntegerSegments LabelLedger SelectedTariff
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem literal_selected_run (n u v e f : ℕ) (t : ℝ) (cost : IsingLabel n → ℕ)
    (hv : 0 < v) (he : 0 < e) (hf : 0 < f) (henv : |t| ≤ (u : ℝ)/v) :
    let out := Qatlib.Concepts.FinitePrecision.ComputableInput.IntegerFourthRootSelector.fastSelect
      (120000*n*u^5*f) (v^5*e)
    let hs : List (Register n) := List.ofFn (fun j : Fin n => slot j (Complex.I • X)) ++
      List.ofFn (fun b : Fin (n-1) => Complex.I • (slot (edgeLeft b) Z*slot (edgeRight b) Z))
    let w := recursiveSuzukiWord hs 1 t out.segments
    let tags := taggedExecution (physicalLabels n) 1 t out.segments
    0 < out.segments ∧
      tags.map (fun z => NormedSpace.exp (evaluateTag physicalGenerator z)) = w ∧
      w.prod ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
      ‖w.prod-NormedSpace.exp (t • hs.sum)‖ ≤ (e : ℝ)/f ∧
      w.length = 10*(2*n-1)*out.segments ∧
      labelCharge cost tags = 10*out.segments*
        ((∑ j : Fin n, cost (.inl j)) + ∑ b : Fin (n-1), cost (.inr b)) ∧
      out.comparisons ≤ (120000*n*u^5*f).size :=
  selected_accuracy_and_tariff n u v e f t cost hv he hf henv

theorem negative_time (n u v e f : ℕ) (t : ℝ)
    (hv : 0 < v) (he : 0 < e) (hf : 0 < f) (henv : |t| ≤ (u : ℝ)/v) :
    let r := (rationalPlan n u v e f).segments
    ‖(recursiveSuzukiWord (isingGenerators n) 1 (-t) r).prod -
      NormedSpace.exp ((-t) • (isingGenerators n).sum)‖ ≤ (e : ℝ)/f :=
  (actual_rational_selected n u v e f (-t) hv he hf (by simpa using! henv)).2.2.1

theorem empty_plan (u v e f : ℕ) : rationalPlan 0 u v e f = ⟨1,0⟩ :=
  rationalPlan_zero_signal 0 u v e f (Or.inl rfl)

theorem zero_envelope (n v e f : ℕ) : rationalPlan n 0 v e f = ⟨1,0⟩ :=
  rationalPlan_zero_signal n 0 v e f (Or.inr rfl)

theorem executable_example : rationalPlan 3 1 60000 1 (10^20) = ⟨4,3⟩ := by decide

/-- A zero denominator does not acquire the positive-denominator certificate. -/
theorem zero_denominator_not_certified :
    ¬ numerator 1 1 1 ≤ denominator 0 1*(rationalPlan 1 1 0 1 1).segments^4 := by
  norm_num [numerator, denominator]

theorem each_field_visit (n : ℕ) (j : Fin n) (t : ℝ) (r : ℕ) :
    labelCharge (fun l : IsingLabel n => if l=Sum.inl j then 1 else 0)
      (taggedExecution (physicalLabels n) 1 t r) = 10*r := by
  rw [ising_fourth_label_charge]
  simp

theorem each_bond_visit (n : ℕ) (b : Fin (n-1)) (t : ℝ) (r : ℕ) :
    labelCharge (fun l : IsingLabel n => if l=Sum.inr b then 1 else 0)
      (taggedExecution (physicalLabels n) 1 t r) = 10*r := by
  rw [ising_fourth_label_charge]
  simp

/-- All zero-angle positions remain in the original charged execution. -/
theorem zero_time_raw_charge (n r : ℕ) :
    labelCharge (fun _ : IsingLabel n => 1)
      (taggedExecution (physicalLabels n) 1 0 r) = 10*(2*n-1)*r := by
  rw [ising_fourth_label_charge]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hn : n+(n-1)=2*n-1 := by omega
  rw [hn]
  ring

theorem angle_fee_consumer (n u v e f : ℕ) (t : ℝ)
    (fee : Tag (IsingLabel n) → ℕ) (cost : IsingLabel n → ℕ)
    (hfee : ∀ z ∈ taggedExecution (physicalLabels n) 1 t
      (rationalPlan n u v e f).segments, fee z ≤ cost z.2) :
    ((taggedExecution (physicalLabels n) 1 t (rationalPlan n u v e f).segments).map fee).sum ≤
      10*(rationalPlan n u v e f).segments*
        ((∑ j : Fin n, cost (.inl j)) + ∑ b : Fin (n-1), cost (.inr b)) :=
  selected_angle_fee_bound n u v e f t fee cost hfee

theorem literal_noisy_run (n u v e f : ℕ) (t : ℝ) (V : List (Register n))
    (hv : 0 < v) (he : 0 < e) (hf : 0 < f) (henv : |t| ≤ (u : ℝ)/v) :
    let r := (rationalPlan n u v e (2*f)).segments
    let w := recursiveSuzukiWord (isingGenerators n) 1 t r
    V.length = w.length →
    (∀ U ∈ V, U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) →
    (∀ j : ℕ, j < V.length → ‖V.getD j 0-w.getD j 0‖ ≤
      ((e : ℝ)/f)/(2*((max 1 V.length : ℕ) : ℝ))) →
    V.prod ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
      V.length = 10*(2*n-1)*r ∧
      ‖V.prod - NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ (e : ℝ)/f :=
  integer_selected_noisy n u v e f t V hv he hf henv

theorem literal_necessary_segments (n : ℕ) (hn : 2 ≤ n) (t ε : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) (hε : 0 < ε) (hε1 : ε < 1)
    (herr : ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ ε) :
    (n : ℝ)*|t|^5/(40*Real.pi*ε) ≤ (r : ℝ)^4 :=
  successful_segment_power_lower n hn t ε r hr ht hε hε1 herr

#print axioms literal_selected_run
#print axioms negative_time
#print axioms empty_plan
#print axioms zero_envelope
#print axioms executable_example
#print axioms zero_denominator_not_certified
#print axioms each_field_visit
#print axioms each_bond_visit
#print axioms zero_time_raw_charge
#print axioms angle_fee_consumer
#print axioms literal_noisy_run
#print axioms literal_necessary_segments
end TrotterConnectedIsingResearch.IntegerSegmentsTests
