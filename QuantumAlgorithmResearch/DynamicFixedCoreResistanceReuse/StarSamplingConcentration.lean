module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.StarElimination
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.BoundedSeedConcentration
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp

/-!

# Finite-word elimination at a fixed potential
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

private theorem harmonic_energy_le (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    harmonicConductance a b * (u - v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  unfold harmonicConductance
  by_cases hs : a + b = 0
  · rw [hs, div_zero, zero_mul]
    exact add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (lt_of_le_of_ne (add_nonneg ha hb) (fun he => hs he.symm))).mpr
    nlinarith only [sq_nonneg (a * u + b * v)]

/-- Weight words of the incident-edge occurrences. -/
def starWordWeight {w : ℕ} (edges : List (BitVec w)) (i : Fin edges.length) : ℝ :=
  (edges.get i).toNat

/-- The physical star energy at any chosen center potential. -/
def wordStarEnergy {w : ℕ} (edges : List (BitVec w)) (x : Fin edges.length → ℝ) (v : ℝ) : ℝ :=
  ∑ i, starWordWeight edges i * (v - x i) ^ 2

/-- The energy of the exact center minimizer. -/
noncomputable def wordStarMinimum {w : ℕ} (edges : List (BitVec w)) (x : Fin edges.length → ℝ) : ℝ :=
  wordStarEnergy edges x ((∑ i, starWordWeight edges i * x i) / (∑ i, starWordWeight edges i))

/-- Every sampled word edge is bounded by the initial star energy at any center.
This domination uses the actual output conductance and discards no outcomes. -/
theorem sampledStarEnergy_range {w : ℕ} (edges : List (BitVec w)) (x : Fin edges.length → ℝ)
    (i : Fin edges.length) (ticket : ℕ) (v : ℝ) :
    0 ≤ sampledStarEnergy edges x i ticket ∧
      sampledStarEnergy edges x i ticket ≤ wordStarEnergy edges x v := by
  classical
  let ws := edges.map BitVec.toNat
  let a := starWordWeight edges
  have ha (j : Fin edges.length) : 0 ≤ a j := Nat.cast_nonneg _
  have hNonneg (j : Fin edges.length) : 0 ≤ a j * (v - x j) ^ 2 :=
    mul_nonneg (ha j) (sq_nonneg _)
  unfold sampledStarEnergy sampleStar
  change 0 ≤ ((locateTicket ws ticket).bind _).elim 0 _ ∧
    ((locateTicket ws ticket).bind _).elim 0 _ ≤ _
  cases ht : locateTicket ws ticket with
  | none => exact ⟨le_rfl, sum_nonneg fun j _ => hNonneg j⟩
  | some j =>
    let k := j.cast (List.length_map BitVec.toNat : ws.length = edges.length)
    have he := harmonicWords_exact (edges.get i) (edges.get k)
    have hDen : ((harmonicWords (edges.get i) (edges.get k)).1.toNat : ℝ) /
        ((harmonicWords (edges.get i) (edges.get k)).2.toNat : ℝ) =
        harmonicConductance (a i) (a k) := by
      rw [he.1, he.2, Nat.cast_mul, Nat.cast_add]
      rfl
    by_cases h : i = k
    · have hz : (if i = k then none else some (i, k, harmonicWords (edges.get i) (edges.get k))) =
          none := ite_eq_left h
      simp only [Option.bind_some, show j.cast (List.length_map _) = k from rfl, hz, Option.elim_none]
      exact ⟨le_rfl, sum_nonneg fun j _ => hNonneg j⟩
    · simp only [Option.bind_some, show j.cast (List.length_map _) = k from rfl, h, ↓reduceIte,
        Option.elim_some, hDen]
      constructor
      · exact mul_nonneg (div_nonneg (mul_nonneg (ha i) (ha k)) (add_nonneg (ha i) (ha k))) (sq_nonneg _)
      · have hPair := harmonic_energy_le (a i) (a k) (v - x i) (v - x k) (ha i) (ha k)
        rw [show (v - x i - (v - x k)) ^ 2 = (x i - x k) ^ 2 by ring] at hPair
        refine hPair.trans ?_
        have hSubset := sum_le_sum_of_subset_of_nonneg
          (subset_univ ({i, k} : Finset (Fin edges.length))) (f := fun j => a j * (v - x j) ^ 2)
          (fun j _ _ => hNonneg j)
        simpa [h, wordStarEnergy, a] using hSubset

private theorem ticketTotal_eq {w : ℕ} (edges : List (BitVec w)) :
    ((edges.map BitVec.toNat).sum : ℝ) = ∑ i, starWordWeight edges i := by
  have h : (edges.map BitVec.toNat).sum = ∑ i : Fin edges.length, (edges.get i).toNat := by
    change (edges.map BitVec.toNat).sum = ((List.finRange edges.length).map fun i =>
      (edges.get i).toNat).sum
    rw [← List.ofFn_eq_map]
    exact congrArg List.sum (List.ofFn_getElem_eq_map edges BitVec.toNat).symm
  rw [h, Nat.cast_sum]
  rfl

/-- One actual uniform index-ticket pair has the center-minimized star energy divided
by the number of incident records as its expected energy. -/
theorem sampledStarEnergy_mean {w : ℕ} (edges : List (BitVec w)) (x : Fin edges.length → ℝ)
    (hTotal : 0 < (edges.map BitVec.toNat).sum) :
    seedMean (fun s : Fin edges.length × Fin (edges.map BitVec.toNat).sum =>
      sampledStarEnergy edges x s.1 s.2.val) =
      wordStarMinimum edges x / (edges.length : ℝ) := by
  have hPos : 0 < (∑ i, starWordWeight edges i) := by
    rw [← ticketTotal_eq]
    exact_mod_cast hTotal
  have hm : 0 < edges.length := by
    cases edges with
    | nil => simp at hTotal
    | cons => simp
  have hm' : (edges.length : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hNum := (sampledStarEnergy_exact edges x).trans (starClique_eq_schur (starWordWeight edges) x hPos)
  change 2 * (∑ i : Fin edges.length, ∑ t : Fin (edges.map BitVec.toNat).sum,
      sampledStarEnergy edges x i t.val) =
      2 * (∑ i, starWordWeight edges i) * wordStarMinimum edges x at hNum
  simp only [seedMean, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    ticketTotal_eq]
  field_simp
  linarith only [hNum]

/-- Repeated actual word samples concentrate the eliminated star at a fixed boundary
potential. A copy contains one index-ticket draw per incident record. -/
theorem sampledStar_failure {w : ℕ} (edges : List (BitVec w)) (x : Fin edges.length → ℝ)
    (hTotal : 0 < (edges.map BitVec.toNat).sum) (hEnergy : 0 < wordStarMinimum edges x)
    (copies : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let Ω := Fin edges.length × Fin (edges.map BitVec.toNat).sum
    let run (seed : Fin (copies * edges.length) → Ω) :=
      ∑ i, sampledStarEnergy edges x (seed i).1 (seed i).2.val
    seedChance (fun seed => run seed < (1 - ε) * (copies : ℝ) * wordStarMinimum edges x ∨
      (1 + ε) * (copies : ℝ) * wordStarMinimum edges x < run seed) ≤
      2 * Real.exp (-(copies : ℝ) * ε ^ 2 / 4) := by
  let Ω := Fin edges.length × Fin (edges.map BitVec.toNat).sum
  let M := wordStarMinimum edges x
  let cost (o : Ω) := sampledStarEnergy edges x o.1 o.2.val
  let normCost (o : Ω) := cost o / M
  have hm : 0 < edges.length := by cases edges <;> simp_all
  let : Nonempty Ω := ⟨(⟨0, hm⟩, ⟨0, hTotal⟩)⟩
  have hRange (o : Ω) : 0 ≤ normCost o ∧ normCost o ≤ 1 := by
    obtain ⟨hlo, hup⟩ := sampledStarEnergy_range edges x o.1 o.2.val
      ((∑ i, starWordWeight edges i * x i) / (∑ i, starWordWeight edges i))
    exact ⟨div_nonneg hlo hEnergy.le, (div_le_iff₀ hEnergy).mpr (one_mul M ▸ hup)⟩
  have hMean : seedMean normCost = 1 / (edges.length : ℝ) := by
    have h : seedMean normCost = (1 / M) * seedMean cost := by
      simp only [normCost, div_eq_mul_inv, one_mul]
      simpa only [mul_comm] using seedMean_mul M⁻¹ cost
    rw [h, sampledStarEnergy_mean edges x hTotal]
    change 1 / M * (M / (edges.length : ℝ)) = _
    field_simp
    exact div_self hEnergy.ne'
  have hCopies : ((copies * edges.length : ℕ) : ℝ) * seedMean normCost = copies := by
    rw [hMean, Nat.cast_mul]
    field_simp
  have hRun (seed : Fin (copies * edges.length) → Ω) :
      independentScore normCost seed = (∑ i, cost (seed i)) / M := by
    simp only [independentScore, normCost, div_eq_mul_inv, sum_mul]
  have h := independentScore_failure normCost hRange (copies * edges.length) ε hε hε₁
  simp_rw [hRun, mul_assoc, hCopies] at h
  have hExp : -((copies * edges.length : ℕ) : ℝ) * (seedMean normCost * ε ^ 2) =
      -(copies : ℝ) * ε ^ 2 := by rw [neg_mul, ← mul_assoc, hCopies, ← neg_mul]
  rw [hExp] at h
  apply (seedChance_mono ?_).trans h
  intro seed hf
  rcases hf with hf | hf
  · exact Or.inl ((div_lt_iff₀ hEnergy).mpr hf)
  · exact Or.inr ((lt_div_iff₀ hEnergy).mpr hf)

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
