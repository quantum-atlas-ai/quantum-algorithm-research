module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.WordStarSpectrum
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.LayeredEnergy
import Mathlib.Tactic.FieldSimp

/-!

# Local graph spectral certificates from the executed word samples
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

open Finset
open scoped BigOperators

@[expose] public section

variable {V : Type} {m w : ℕ}

/-- A pivot is the centre of an incident word list. All untouched edges keep
their conductance and multiplicity. -/
abbrev WordPivotState (V : Type) (m w : ℕ) :=
  (Fin m → ConductanceEdge V w) × (List (BitVec w))

namespace WordPivotState

variable (G : WordPivotState V m w) (neighbor : Fin G.2.length → V)

noncomputable def before (pivot : V) (x : V → ℝ) : ℝ :=
  wordStarEnergy G.2 (x ∘ neighbor) (x pivot) + edgeEnergy G.1 x

noncomputable def eliminated (x : V → ℝ) : ℝ :=
  wordStarMinimum G.2 (x ∘ neighbor) + edgeEnergy G.1 x

/-- Decode the two words of each returned edge, then combine their energies
with those of the unchanged graph. The batch contains degree times copies
independent tickets, with a common scale of one over copies. -/
noncomputable def sampled (copies : ℕ) (seed : Fin (copies * G.2.length) → StarSeed G.2)
    (x : V → ℝ) : ℝ :=
  (∑ i, sampledStarEnergy G.2 (x ∘ neighbor) (seed i).1 (seed i).2.val) / (copies : ℝ) +
    edgeEnergy G.1 x

theorem eliminates [DecidableEq V] (S : Finset V) (pivot : V) (hPivot : pivot ∉ S)
    (hNeighbor : ∀ i, neighbor i ∈ S)
    (hEnds : ∀ i, (G.1 i).source ∈ S ∧ (G.1 i).target ∈ S)
    (hTotal : 0 < ∑ i, starWordWeight G.2 i) :
    ReducesEnergy S (G.before neighbor pivot) (G.eliminated neighbor) := by
  intro y
  let x := y ∘ neighbor
  let center := (∑ i, starWordWeight G.2 i * x i) / (∑ i, starWordWeight G.2 i)
  have hAgree (z : V → ℝ) (hz : ExtendsOn S y z) :
      z ∘ neighbor = x ∧ edgeEnergy G.1 z = edgeEnergy G.1 y := by
    refine ⟨funext fun i => hz _ (hNeighbor i), ?_⟩
    unfold edgeEnergy
    exact sum_congr rfl fun i _ => by rw [hz _ (hEnds i).1, hz _ (hEnds i).2]
  let harmonic := Function.update y pivot center
  have hExt : ExtendsOn S y harmonic := by
    intro v hv
    have hvp : v ≠ pivot := fun he => hPivot (he ▸ hv)
    exact Function.update_of_ne hvp _ _
  obtain ⟨hNeighborEq, hUntouched⟩ := hAgree harmonic hExt
  constructor
  · refine ⟨harmonic, hExt, ?_⟩
    rw [before, eliminated, hNeighborEq, hUntouched]
    unfold harmonic
    rw [Function.update_self]
    rfl
  · intro z hz
    obtain ⟨hn, he⟩ := hAgree z hz
    rw [before, eliminated, hn, he]
    apply add_le_add_left
    unfold wordStarMinimum wordStarEnergy
    rw [star_complete_square _ _ hTotal, star_complete_square _ _ hTotal,
      sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hTotal.le (sq_nonneg _))

/-- The normalized matrix theorem supplies the local graph comparison. No
per-direction tail bound or local graph spectral assumption is required. -/
theorem spectral_failure (hPos : ∀ i, 0 < starWordWeight G.2 i) (hm : 0 < G.2.length)
    (hTickets : 0 < (G.2.map BitVec.toNat).sum) (copies : ℕ) (hc : 0 < copies)
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    seedChance (fun seed : Fin (copies * G.2.length) → StarSeed G.2 => ¬ ∀ x,
      (1 - ε) * G.eliminated neighbor x ≤ G.sampled neighbor copies seed x ∧
      G.sampled neighbor copies seed x ≤ (1 + ε) * G.eliminated neighbor x) ≤
      2 * (G.2.length : ℝ) * Real.exp (-(copies : ℝ) * ε ^ 2 / 4) := by
  have hCount : ((copies * G.2.length : ℕ) : ℝ) * (1 / (G.2.length : ℝ)) = copies := by
    have hn : (G.2.length : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, mul_assoc, mul_one_div_cancel hn, mul_one]
  have h := wordStar_spectral_failure G.2 hPos hm hTickets (copies * G.2.length) ε hε hε₁
  dsimp only at h
  simp only [mul_assoc, hCount, neg_mul] at h ⊢
  refine (seedChance_mono ?_).trans h
  intro seed hBad hGood
  apply hBad
  have hc' : (0 : ℝ) < copies := by exact_mod_cast hc
  unfold eliminated sampled
  apply commonEnergy_spectral (by linarith only [hε]) (by linarith only [hε]) (edgeEnergy_nonneg G.1)
  intro x
  have hx := hGood (x ∘ neighbor)
  constructor
  · apply (le_div_iff₀ hc').mpr
    convert hx.1 using 1
    ring
  · apply (div_le_iff₀ hc').mpr
    convert hx.2 using 1
    ring

end WordPivotState
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
