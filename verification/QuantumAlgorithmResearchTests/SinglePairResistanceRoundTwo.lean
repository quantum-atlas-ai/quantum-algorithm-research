module

import QuantumAlgorithmResearch.SinglePairResistance.ClippedDiffusion
import QuantumAlgorithmResearch.SinglePairResistance.ResistanceWitness

open scoped BigOperators Classical
open QuantumAlgorithmResearch.SinglePairResistance

namespace QuantumAlgorithmResearchTests.SinglePairResistanceRoundTwo

/-- The updated potential and the readout use the same rank-one solve. -/
theorem rankOneReadout {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] V) (edge voltage : V →ₗ[ℝ] ℝ) (e b u : V)
    (c : ℝ) (hc : 0 < c) (he : 0 ≤ edge (L.symm e))
    (reciprocal : voltage (L.symm e) = edge (L.symm b))
    (updated : L u + (c * edge u) • e = b) :
    edge u = edge (L.symm b) / (1 + c * edge (L.symm e)) ∧
      voltage (L.symm b) - voltage u =
        c * (edge (L.symm b)) ^ 2 / (1 + c * edge (L.symm e)) :=
  rankOne_drop L edge voltage e b u c hc he reciprocal updated

/-- The low- and high-conductance currents give separate bounds for the same drop. -/
theorem bothFlipDirections {c r d : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (hcr : c * r ≤ 1) :
    (c * d) ^ 2 / (4 * c) ≤ c * d ^ 2 / (1 + c * r) ∧
      (2 * c * (d / (1 + c * r))) ^ 2 / (4 * c) ≤ c * d ^ 2 / (1 + c * r) :=
  drop_ge_both_currents hc hr hcr

/-- The main precision uses the exact vertex count and disjoint output intervals. -/
theorem directFlipCount {q : ℕ} (hq : 4 ≤ q) (j flip : Fin q → ℝ) (R : ℝ)
    (unitFlow : ∑ i, j i = 1) (energy : ∑ i, j i ^ 2 ≤ 2 / (q : ℝ))
    (hR : R < 2) (hflip : ∀ i, flip i < 2)
    (gap : ∀ i, j i ^ 2 / 4 ≤ |R - flip i|) :
    (q : ℝ) / 72 ≤ ((Finset.univ.filter fun i =>
      ∀ y : ℝ, |y - R| ≤ (1 / (2 * (4 * (q : ℝ) - 2) ^ 2)) * R →
        ¬ |y - flip i| ≤ (1 / (2 * (4 * (q : ℝ) - 2) ^ 2)) * flip i).card : ℝ) :=
  directWitness_card hq j R flip unitFlow energy hR hflip gap

/-- The padded count is uniform across the stated precision band. -/
theorem paddedFlipCount {q : ℕ} (hq : 0 < q) (j flip : Fin q → ℝ) (R ε : ℝ)
    (nonneg : 0 ≤ ε) (band : ε ≤ 1 / (16 * (q : ℝ) ^ 2))
    (unitFlow : ∑ i, j i = 1) (energy : ∑ i, j i ^ 2 ≤ 2 / (q : ℝ))
    (hR : R ≤ 2) (hflip : ∀ i, flip i ≤ 2)
    (gap : ∀ i, j i ^ 2 / 2 ≤ |R - flip i|) :
    (q : ℝ) / 32 ≤ ((Finset.univ.filter fun i =>
      ∀ y : ℝ, |y - R| ≤ ε * R → ¬ |y - flip i| ≤ ε * flip i).card : ℝ) :=
  paddedWitness_card hq j R ε flip nonneg band unitFlow energy hR hflip gap

/-- A strict threshold crossing at some round suffices to charge one row. -/
theorem distinctRows {V : Type*} [Fintype V] {P : V → V → ℝ} {τ : ℝ}
    (nonneg : ∀ v u, 0 ≤ P v u) (columns : ∀ u, ∑ v, P v u = 1)
    (threshold : 0 < τ) {start : V → ℝ} (hstart : ∀ v, 0 ≤ start v)
    (unitMass : ∑ v, start v = 1) (T : ℕ) (rows : Finset V)
    (charged : ∀ v ∈ rows, ∃ k ≤ T, τ < Clipped.run P τ start k v) :
    (rows.card : ℝ) ≤ 1 / τ :=
  Clipped.usedRows_card nonneg columns threshold hstart unitMass T rows charged

/-- The signed difference of the two clipped distributions has zero mass and bounded energy. -/
theorem signedResidual {V : Type*} [Fintype V] {P : V → V → ℝ} {τ : ℝ}
    (nonneg : ∀ v u, 0 ≤ P v u) (columns : ∀ u, ∑ v, P v u = 1)
    (threshold : 0 ≤ τ) {s t : V → ℝ} (hs : ∀ v, 0 ≤ s v) (ht : ∀ v, 0 ≤ t v)
    (ms : ∑ v, s v = 1) (mt : ∑ v, t v = 1) (T : ℕ)
    (bs : ∀ v, Clipped.heat P s T v ≤ 2 * τ)
    (bt : ∀ v, Clipped.heat P t T v ≤ 2 * τ) :
    (∑ v, (Clipped.run P τ s T v - Clipped.run P τ t T v)) = 0 ∧
      (∑ v, (Clipped.run P τ s T v - Clipped.run P τ t T v) ^ 2) ≤ 6 * τ :=
  Clipped.residual_energy nonneg columns threshold hs ht ms mt T bs bt

end QuantumAlgorithmResearchTests.SinglePairResistanceRoundTwo
