import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingRawMass
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.SourceIntegralRecursion
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! A sparse entry-mass bound for the very same original ordered prefix
budget. Prefixes inherit nonnegative row/column ledgers; no factors merge. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Qatlib TrotterIntegralResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Convert position sums to list sums, without identifying repeated entries. -/
theorem sum_get_eq_map_sum {α : Type*} (ks : List α) (F : α → ℝ) :
    (∑ a : Fin ks.length, F (ks.get a)) = (ks.map F).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (F ∘ ks.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- Every nonnegative prefix ledger is bounded by the complete list ledger. -/
theorem take_ledger_le {α : Type*} (ks : List α) (F : α → ℝ)
    (hF : ∀ K, 0 ≤ F K) (j : ℕ) :
    ((ks.take j).map F).sum ≤ (ks.map F).sum := by
  exact ((List.take_sublist j ks).map F).sum_le_sum (by
    intro x hx
    obtain ⟨K, _, rfl⟩ := List.mem_map.mp hx
    exact hF K)

/-- Original prefix budget, controlled by row/column mass and total entry
mass of exactly the supplied real list. No support or terminal assumption. -/
theorem orderedPrefixBudget_rho_entryMass {n : ℕ} (ks : List (SingleParticle n))
    (hks : ∀ K ∈ ks, IsSkew K) (p : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hcol : ∀ k, (ks.map (fun K => ∑ i, |K i k|)).sum ≤ C)
    (hrow : ∀ k, (ks.map (fun K => ∑ j, |K k j|)).sum ≤ C) :
    orderedPrefixBudget (ks.map rho) p ≤
      (2*C)^p * (ks.map entryMass).sum / 4 := by
  have hpre (j : ℕ) :
      pfOrderedAdBudget ((ks.take j).map rho) (rho (ks.getD j 0)) p LinearMap.id ≤
        (2*C)^p * entryMass (ks.getD j 0) / 4 := by
    apply orderedAdBudget_rho_entryMass _
      (fun K hK => hks K (List.mem_of_mem_take hK)) _ p C hC
    · intro k
      rw [sum_get_eq_map_sum (ks.take j) (fun K => ∑ i, |K i k|)]
      exact (take_ledger_le ks _ (fun K =>
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)) j).trans (hcol k)
    · intro k
      rw [sum_get_eq_map_sum (ks.take j) (fun K => ∑ i, |K k i|)]
      exact (take_ledger_le ks _ (fun K =>
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)) j).trans (hrow k)
  have hs : orderedPrefixBudget (ks.map rho) p =
      ∑ j ∈ Finset.range (ks.map rho).length,
        pfOrderedAdBudget ((ks.map rho).take j) ((ks.map rho).getD j 0) p LinearMap.id := by
    unfold orderedPrefixBudget
    exact (Finset.sum_range (fun j : ℕ =>
      pfOrderedAdBudget ((ks.map rho).take j) ((ks.map rho).getD j 0) p LinearMap.id)).symm
  rw [hs]
  simp only [List.length_map]
  calc
    _ ≤ ∑ j ∈ Finset.range ks.length, (2*C)^p * entryMass (ks.getD j 0) / 4 := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j < ks.length := Finset.mem_range.mp hj
      have he : (ks.map rho).getD j 0 = rho (ks.getD j 0) := by
        simp [hj']
      rw [← List.map_take, he]
      exact hpre j
    _ = (2*C)^p * (∑ j ∈ Finset.range ks.length, entryMass (ks.getD j 0)) / 4 := by
      simp only [Finset.mul_sum, Finset.sum_div]
    _ = _ := by
      congr 2
      rw [Finset.sum_range, ← sum_get_eq_map_sum ks entryMass]
      simp

#print axioms sum_get_eq_map_sum
#print axioms take_ledger_le
#print axioms orderedPrefixBudget_rho_entryMass
end TrotterConnectedIsingResearch
