import QuantumAlgorithmResearch.CouplingCPCharacterization.GraphFibres
import QuantumAlgorithmResearch.CouplingCPCharacterization.LocalDisagreement
import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreContraction
set_option backward.isDefEq.respectTransparency false
/-! # Coloured Hamming distance and actual neighborhood influence

Only Boolean neighborhood/double-counting lemmas are reused from WARM. Its
shared-Bernoulli coupling or contraction theorem is not the CP source here.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
open LocalRecipe
open scoped BigOperators Classical

noncomputable def spinDistance {n : ℕ} (x y : SpinConfig n) : ℝ :=
  ∑ u : Fin n, spinDisagreement (x u) (y u)

theorem spinDisagreement_nonneg (a b : Fin 3) : 0 ≤ spinDisagreement a b := by
  unfold spinDisagreement
  split_ifs <;> norm_num

theorem spinDistance_nonneg {n : ℕ} (x y : SpinConfig n) : 0 ≤ spinDistance x y :=
  Finset.sum_nonneg (fun u _ => spinDisagreement_nonneg (x u) (y u))

theorem spinDistance_le_card {n : ℕ} (x y : SpinConfig n) : spinDistance x y ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ _u : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun u _ => by
      unfold spinDisagreement
      split_ifs <;> norm_num)
    _ = _ := by simp

theorem spinDistance_self {n : ℕ} (x : SpinConfig n) : spinDistance x x = 0 := by
  simp [spinDistance, spinDisagreement]

theorem one_le_spinDistance_of_ne {n : ℕ} (x y : SpinConfig n) (hxy : x ≠ y) :
    1 ≤ spinDistance x y := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hxy
  have h := Finset.single_le_sum (s := Finset.univ)
    (fun v _ => spinDisagreement_nonneg (x v) (y v)) (Finset.mem_univ u)
  simpa only [spinDisagreement, if_neg hu,spinDistance] using h

/-- Unchanged outside coordinates remove exactly the original site's cost. -/
theorem spinDistance_sameOutside {n : ℕ} (site : Fin n) (a b x y : SpinConfig n)
    (ha : sameOutside site a x) (hb : sameOutside site b y) :
    spinDistance a b = spinDistance x y - spinDisagreement (x site) (y site) +
      spinDisagreement (a site) (b site) := by
  have he : (∑ u ∈ Finset.univ.erase site, spinDisagreement (a u) (b u)) =
      ∑ u ∈ Finset.univ.erase site, spinDisagreement (x u) (y u) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [ha u (Finset.mem_erase.mp hu).1, hb u (Finset.mem_erase.mp hu).1]
  have hx := Finset.sum_erase_add Finset.univ (fun u => spinDisagreement (x u) (y u)) (Finset.mem_univ site)
  have hab := Finset.sum_erase_add Finset.univ (fun u => spinDisagreement (a u) (b u)) (Finset.mem_univ site)
  unfold spinDistance
  linarith

/-- Forgetting the occupied colour cannot increase the disagreement count. -/
theorem occupancy_distance_le_spinDistance {n : ℕ} (x y : SpinConfig n) :
    CouplingWarmStart.hcDistance (colouredOccupancy x) (colouredOccupancy y) ≤ spinDistance x y := by
  apply Finset.sum_le_sum
  intro u _
  by_cases h : x u = y u
  · simp [colouredOccupancy, spinDisagreement, h]
  · simp only [spinDisagreement, if_neg h]
    split_ifs <;> norm_num

/-- Freeness changes are charged to actual disagreeing neighbors, then counted
at most Δ times by undirected graph degree. No influence bound is an input. -/
theorem colourContext_free_disagreement_sum_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Δ : ℕ) (hdeg : ∀ u, G.degree u ≤ Δ) (x y : SpinConfig n) :
    (∑ site : Fin n, if contextFree (colourContext G site x) = contextFree (colourContext G site y)
      then (0 : ℝ) else 1) ≤ (Δ : ℝ) * spinDistance x y := by
  have hf := CouplingWarmStart.hc_free_disagreement_sum_le G Δ hdeg (colouredOccupancy x) (colouredOccupancy y)
  have ho := mul_le_mul_of_nonneg_left (occupancy_distance_le_spinDistance x y) (Nat.cast_nonneg Δ : (0 : ℝ) ≤ Δ)
  simp only [colourContext_free, colouredFree, CouplingWarmStart.hcFreeBit] at hf ⊢
  exact hf.trans ho

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
