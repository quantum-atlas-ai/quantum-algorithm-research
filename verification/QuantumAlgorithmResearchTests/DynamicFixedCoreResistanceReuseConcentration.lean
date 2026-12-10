module

import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GroundedGreen
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.CycleAccessTrace
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.FiniteWordRejection
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.TicketSpectralSampling
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.StarSamplingConcentration
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.LayeredSeedRun

open QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
open scoped MatrixOrder ComplexOrder

example (n m w d L : ℕ) (edges : Fin m → ConductanceEdge (Fin n) w) (g : Fin n)
    (paths : ∀ v, ∃ l ≤ L, GroundRoute edges g v l)
    (ε δ : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    (hRows : Real.log (2 * (n : ℝ) ^ 2 / δ) ≤ (d : ℝ) * ε ^ 2 / 16) :
    ∃ green : Fin n → Fin n → ℝ,
      (∀ v, green v g = 0) ∧ (∀ v f, f g = 0 → edgeBilinear edges (green v) f = f v) ∧
      seedChance (fun seed : Fin d → Fin m → Bool => ∃ s t : Fin n,
        sketchPairFails d ε ((green s s - green t s) - (green s t - green t t))
          (sketchEnergy seed fun e => edgeEmbedding edges (green s) e - edgeEmbedding edges (green t) e)) ≤ δ := by
  let : Nonempty (Fin n) := ⟨g⟩
  obtain ⟨green, hGround, hSolve, hProb⟩ := wordGraph_greenSketch (d := d) edges g L paths ε hε hε₁
  exact ⟨green, hGround, hSolve, hProb.trans
    (sketchRows_enough (V := Fin n) d ε δ hδ (by simpa only [Fintype.card_fin] using hRows))⟩

example (n m d scale : ℕ) (G : IntegerCycles (Fin n) (Fin (n + 1)) m) (hm : 0 < m)
    (hs : 0 < scale) (initial : Vector ℤ n) (opt : Fin n → ℝ)
    (hDemand : G.divergence (decodeFlow scale (fun i => initial[i])) = G.divergence opt)
    (hOpt : ∀ z, G.divergence z = 0 → cycleResidual G.weight opt z = 0)
    (hR : 0 < flowEnergy G.weight opt) (ε : ℝ) (hε : 0 < ε) :
    (∀ seed : Fin d → Fin G.scores.sum,
      (executeSolverKernel G initial seed).2.length = (14 * n + 2) * d) ∧
    seedChance (fun seed : Fin d → Fin G.scores.sum =>
      |(G.readoutNumerator (fun i : Fin n => (executeSolverKernel G initial seed).1[i]) : ℝ) /
          (scale : ℝ) ^ 2 - flowEnergy G.weight opt| > ε * flowEnergy G.weight opt) ≤
        (G.contraction ^ d * G.gap scale opt (fun i => initial[i]) +
          G.rounding scale * (G.scores.sum : ℝ)) / (ε * flowEnergy G.weight opt) := by
  refine ⟨fun seed => (executeSolverKernel_spec G initial seed).2, ?_⟩
  have hFlow (seed : Fin d → Fin G.scores.sum) :
      (fun i : Fin n => (executeSolverKernel G initial seed).1[i]) = G.solve (fun i => initial[i]) seed :=
    funext (executeSolverKernel_spec G initial seed).1
  simp_rw [hFlow]
  exact G.readout_relative_failure hm scale hs _ opt hDemand hOpt hR d ε hε

example (k : ℕ) (hk : 0 < k) (tickets : List ℕ) (hTotal : 0 < tickets.sum)
    (P : Fin tickets.length → FinMatrix k) (hWeight : ∀ i, 0 < tickets.get i)
    (hSum : (∑ i, P i) = 1) (hPos : ∀ i, (P i).PosSemidef) (bound : ℝ) (hb : 0 < bound)
    (hEnv : ∀ i, P i ≤ (bound * (tickets.get i : ℝ)) • (1 : FinMatrix k))
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let μ := 1 / (bound * (tickets.sum : ℝ))
    seedChance (fun seed : Fin d → Fin tickets.sum =>
      ¬ ((1 - ε) * (d : ℝ) * μ) • (1 : FinMatrix k) ≤ sampledMatrixSum (ticketMatrix tickets P bound) seed ∨
      ¬ sampledMatrixSum (ticketMatrix tickets P bound) seed ≤ ((1 + ε) * (d : ℝ) * μ) • (1 : FinMatrix k)) ≤
      2 * (k : ℝ) * Real.exp (-(d : ℝ) * μ * ε ^ 2 / 4) :=
  ticketSpectral_failure hk tickets hTotal P hWeight hSum hPos bound hb hEnv d ε hε hε₁
