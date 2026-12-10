module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.WordPivotSpectrum
import Mathlib.Data.Fintype.Pi

/-!

# Partial elimination of nonadjacent word stars
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {V : Type} {p m w : ℕ}

/-- The subgraph induced by the pivots is edgeless. Their incident lists can
share terminals, and all other edges are stored in the retained graph. -/
structure WordStarForest (V : Type) (p m w : ℕ) where
  retained : Fin m → ConductanceEdge V w
  incident : Fin p → List (BitVec w)
  terminal : ∀ i, Fin (incident i).length → V

namespace WordStarForest

variable (G : WordStarForest V p m w)

/-- Each independent draw has its own typed ticket range, so different pivots
can have unequal integer total conductance. -/
abbrev Tape (copies : ℕ) :=
  ∀ i : Fin p, Fin (copies * (G.incident i).length) → StarSeed (G.incident i)

noncomputable def inputEnergy (centers : Fin p → ℝ) (x : V → ℝ) : ℝ :=
  (∑ i, wordStarEnergy (G.incident i) (x ∘ G.terminal i) (centers i)) + edgeEnergy G.retained x

noncomputable def exactEnergy (x : V → ℝ) : ℝ :=
  (∑ i, wordStarMinimum (G.incident i) (x ∘ G.terminal i)) + edgeEnergy G.retained x

/-- The sampler output can be materialized independently by star. All
insertions preserve repeated endpoints of parallel occurrences. -/
def emitted (copies : ℕ) (seed : G.Tape copies) (i : Fin p) (j : Fin (copies * (G.incident i).length)) :
    Option (Fin (G.incident i).length × Fin (G.incident i).length ×
      (BitVec (w + w + 1) × BitVec (w + w + 1))) :=
  sampleStar (G.incident i) (seed i j).1 (seed i j).2.val

noncomputable def emittedStarEnergy (copies : ℕ)
    (i : Fin p) (seed : Fin (copies * (G.incident i).length) → StarSeed (G.incident i)) (x : V → ℝ) : ℝ :=
  (∑ j, sampledStarEnergy (G.incident i) (x ∘ G.terminal i) (seed j).1 (seed j).2.val) / (copies : ℝ)

noncomputable def emittedEnergy (copies : ℕ) (seed : G.Tape copies) (x : V → ℝ) : ℝ :=
  (∑ i, G.emittedStarEnergy copies i (seed i) x) + edgeEnergy G.retained x

theorem emittedEnergy_words (copies : ℕ) (seed : G.Tape copies) (x : V → ℝ) :
    G.emittedEnergy copies seed x = (∑ i, (∑ j,
      (G.emitted copies seed i j).elim 0 (fun e =>
        ((e.2.2.1.toNat : ℝ) / (e.2.2.2.toNat : ℝ)) *
          (x (G.terminal i e.1) - x (G.terminal i e.2.1)) ^ 2)) / (copies : ℝ)) +
        edgeEnergy G.retained x :=
  rfl

/-- Independent eliminations attain the graph minimum at the collection of
the weighted barycentres. This holds simultaneously for all terminal values. -/
theorem energy_minimum (hTotal : ∀ i, 0 < ∑ j, starWordWeight (G.incident i) j) (x : V → ℝ) :
    (∃ y, G.inputEnergy y x = G.exactEnergy x) ∧ ∀ y, G.exactEnergy x ≤ G.inputEnergy y x := by
  let center (i : Fin p) :=
    (∑ j, starWordWeight (G.incident i) j * x (G.terminal i j)) / (∑ j, starWordWeight (G.incident i) j)
  refine ⟨⟨center, rfl⟩, fun y => ?_⟩
  unfold inputEnergy exactEnergy
  apply add_le_add_left
  refine sum_le_sum fun i _ => ?_
  unfold wordStarMinimum wordStarEnergy
  rw [star_complete_square _ _ (hTotal i), star_complete_square _ _ (hTotal i), sub_self,
    zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  exact le_add_of_nonneg_right (mul_nonneg (hTotal i).le (sq_nonneg _))

private theorem marginalChance {I : Type} [Fintype I] [DecidableEq I] {Ω : I → Type}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (i : I) (bad : Ω i → Prop) :
    seedChance (fun seed : ∀ j, Ω j => bad (seed i)) = seedChance bad := by
  classical
  let mark (a : Ω i) : ℝ := if bad a then 1 else 0
  let factors (j : I) (a : Ω j) : ℝ := if h : j = i then mark (h ▸ a) else 1
  have hProduct (seed : ∀ j, Ω j) : (∏ j, factors j (seed j)) = mark (seed i) := by
    rw [prod_eq_single i]
    · simp [factors]
    · intro j _ hj
      simp [factors, hj]
    · simp
  have hMeans : (∏ j, seedMean (factors j)) = seedMean mark := by
    rw [prod_eq_single i]
    · exact congrArg seedMean (funext fun a => by simp [factors])
    · intro j _ hj
      simp [factors, hj, seedMean_const]
    · simp
  change seedMean (fun seed : ∀ j, Ω j => mark (seed i)) = seedMean mark
  have h : seedMean (fun seed : ∀ j, Ω j => ∏ j, factors j (seed j)) =
      ∏ j, seedMean (factors j) := by
    unfold seedMean
    rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Fintype.prod_sum]
  simpa only [hProduct, hMeans] using h

set_option maxHeartbeats 1000000 in
/-- The local finite-word spectral bound combines across an entire independent
pivot set. All actual pivot tapes appear in the same event, and only the
displayed local failure budgets are added. -/
theorem partialElimination_failure
    (hPos : ∀ i j, 0 < starWordWeight (G.incident i) j)
    (hDegree : ∀ i, 0 < (G.incident i).length)
    (hTotal : ∀ i, 0 < ((G.incident i).map BitVec.toNat).sum)
    (copies : ℕ) (hCopies : 0 < copies) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    seedChance (fun seed : G.Tape copies => ¬ ∀ x,
      (1 - ε) * G.exactEnergy x ≤ G.emittedEnergy copies seed x ∧
      G.emittedEnergy copies seed x ≤ (1 + ε) * G.exactEnergy x) ≤
      ∑ i, 2 * ((G.incident i).length : ℝ) * Real.exp (-(copies : ℝ) * ε ^ 2 / 4) := by
  let good (i : Fin p) (ω : Fin (copies * (G.incident i).length) → StarSeed (G.incident i)) :=
    ∀ x, (1 - ε) * wordStarMinimum (G.incident i) (x ∘ G.terminal i) ≤ G.emittedStarEnergy copies i ω x ∧
      G.emittedStarEnergy copies i ω x ≤ (1 + ε) * wordStarMinimum (G.incident i) (x ∘ G.terminal i)
  have hLocal (i : Fin p) : seedChance (fun ω => ¬good i ω) ≤
      2 * ((G.incident i).length : ℝ) * Real.exp (-(copies : ℝ) * ε ^ 2 / 4) := by
    let pivot : WordPivotState V 0 w := ⟨Fin.elim0, G.incident i⟩
    simpa only [good, emittedStarEnergy, WordPivotState.eliminated, WordPivotState.sampled,
      edgeEnergy, Fin.sum_univ_zero, add_zero] using
      pivot.spectral_failure (G.terminal i) (hPos i) (hDegree i) (hTotal i) copies hCopies ε hε hε₁
  let TapeAt (i : Fin p) := Fin (copies * (G.incident i).length) → StarSeed (G.incident i)
  let inhabited (i : Fin p) : Nonempty (TapeAt i) :=
    ⟨fun _ => ⟨⟨0, hDegree i⟩, ⟨0, hTotal i⟩⟩⟩
  calc
    _ ≤ seedChance (fun seed : G.Tape copies => ∃ i, ¬good i (seed i)) := by
      apply seedChance_mono
      intro seed hBad
      by_contra hNoFailure
      have hGood (i : Fin p) : good i (seed i) := by
        by_contra hn
        exact hNoFailure ⟨i, hn⟩
      apply hBad
      unfold emittedEnergy exactEnergy
      apply commonEnergy_spectral (by linarith only [hε]) (by linarith only [hε]) (edgeEnergy_nonneg G.retained)
      intro x
      simp only [mul_sum]
      exact ⟨sum_le_sum fun i _ => (hGood i x).1, sum_le_sum fun i _ => (hGood i x).2⟩
    _ ≤ ∑ i, seedChance (fun seed : G.Tape copies => ¬good i (seed i)) := seedChance_exists _
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      have h := @marginalChance (Fin p) _ _ TapeAt _ inhabited i (fun ω => ¬good i ω)
      exact h.trans_le (hLocal i)

end WordStarForest
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
