module

import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.StarElimination
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FlowCorrection
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.SignedSketch

open QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

example {w : ℕ} (edges : List (BitVec w)) (x : Fin edges.length → ℝ)
    (hTotal : 0 < ∑ i : Fin edges.length, ((edges.get i).toNat : ℝ)) :
    let weight (i : Fin edges.length) : ℝ := (edges.get i).toNat
    let centre := (∑ i, weight i * x i) / (∑ i, weight i)
    2 * (∑ i : Fin edges.length, ∑ t : Fin (edges.map BitVec.toNat).sum,
      sampledStarEnergy edges x i t.val) = 2 * (∑ i, weight i) *
        (∑ i, weight i * (centre - x i) ^ 2) := by
  dsimp only
  rw [sampledStarEnergy_exact]
  exact starClique_eq_schur (fun i => ((edges.get i).toNat : ℝ)) x hTotal

example (n : ℕ) (r : Fin n → ℕ) (f c : Fin n → ℤ) (scale : ℕ) (hs : 0 < scale)
    (hc : 0 < flowEnergy (fun i => (r i : ℝ)) (fun i => (c i : ℝ))) :
    let r' (i : Fin n) : ℝ := r i
    let f' (i : Fin n) : ℝ := f i
    let c' (i : Fin n) : ℝ := c i
    let step := (integerCycleNumerator r f c scale : ℝ) / scale
    flowEnergy r' (correctFlow f' c' step) ≤ flowEnergy r' f' -
      cycleResidual r' f' c' ^ 2 / flowEnergy r' c' + flowEnergy r' c' * (1 / (scale : ℝ)) ^ 2 := by
  dsimp only
  rw [integerCycleNumerator_refines]
  exact cycleNumerator_energy _ _ _ scale hs hc

example (n w : ℕ) (word : Fin n → BitVec w) :
    (∑ bits : Fin n → Bool, (signedWordRow bits word : ℝ) ^ 2) =
      (Fintype.card (Fin n → Bool) : ℝ) * (∑ i, ((word i).toInt : ℝ) ^ 2) := by
  simp only [signedWordRow_refines]
  exact signedRow_secondMoment _

example (n m w L : ℕ) (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (routes : ∀ v, ∃ d ≤ L, GroundRoute edges g v d) (x : Fin n → ℝ) (hx : x g = 0) :
    (∑ v, x v ^ 2) ≤ (n : ℝ) * (L : ℝ) ^ 2 * edgeEnergy edges x := by
  simpa only [Fintype.card_fin] using grounded_energy_coercive edges g L routes x hx
