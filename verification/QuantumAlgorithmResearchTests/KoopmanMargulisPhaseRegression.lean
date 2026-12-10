module

import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.MargulisFrequency
import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.DeviceXor
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped BigOperators
open Real
open QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device
open QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PhaseEstimation

example {n L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 3 ≤ n) (defect : MGGVertex n → MGGSlot × Fin L → Bool)
    (flip : MGGVertex n → MGGVertex n) (hflip : Function.Involutive flip)
    (α : ℂ) (τ : ℝ) (ht : 0 < τ) (htop : τ ≤ 1/16)
    (basis : (MGGVertex n → ℂ) ≃ₗ[ℂ] (I → ℂ)) (mass σ : I → ℝ) (observed : ℝ)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1)
    (hiso : ∀ c, coeffNorm (basis c) = coeffNorm c)
    (hdiag : ∀ c, whitenedSnapshotEnergy α 1 (fun a : MGGSlot × Fin L => lazySlot n a.1) defect flip c =
      ∑ i, σ i^2 * Complex.normSq (basis c i))
    (hm : ∀ i, 0 ≤ mass i ∧ mass i ≤ 1) (hsum : ∑ i, mass i = 1)
    (hmass : ∀ i, 1-mass i = coeffNorm (centered (basis.symm (coordinate i))))
    (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 4)
    (hobs :
      let M := 2^(phaseBits τ ht)
      |observed - lowProbability mass (fun i =>
        acceptance τ (publicEstimate M)
          (fun r => probability M (singularTurn (σ i)-(r.val : ℝ)/M)))| ≤ 1/12) :
    let e := whitenedSnapshotEnergy α 1 (fun a : MGGSlot × Fin L => lazySlot n a.1) defect flip
    let b := phaseBits τ ht
    ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → 2/3 ≤ observed) ∧
    ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → 2/3 ≤ 1-observed) ∧
    (program b).count .deviceForward + 1 = 2^b ∧
    (program b).count .deviceInverse + 1 = 2^b ∧
    τ*(2 : ℝ)^b < 2*(34*(32*π)) :=
  margulis_unit_detector hn defect flip hflip α τ ht htop basis mass σ observed hα
    hiso hdiag hm hsum hmass hσ hobs

example {n L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 3 ≤ n) (defect : MGGVertex n → MGGSlot × Fin L → Bool)
    (flip : MGGVertex n → MGGVertex n) (hflip : Function.Involutive flip)
    (α : ℂ) (x y τ : ℝ) (hx : 1/2 ≤ x) (ht : 0 < τ) (htop : τ ≤ 1/16)
    (basis : (MGGVertex n → ℂ) ≃ₗ[ℂ] (I → ℂ)) (mass σ : I → ℝ) (observed : ℝ)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1)
    (hiso : ∀ c, coeffNorm (basis c) = coeffNorm c)
    (hdiag : ∀ c, whitenedSnapshotEnergy α ((x : ℂ)+(y : ℂ)*Complex.I) (fun a : MGGSlot × Fin L => lazySlot n a.1) defect flip c =
      ∑ i, σ i^2 * Complex.normSq (basis c i))
    (hm : ∀ i, 0 ≤ mass i ∧ mass i ≤ 1) (hsum : ∑ i, mass i = 1)
    (hmass : ∀ i, 1-mass i = coeffNorm (centered (basis.symm (coordinate i))))
    (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 4)
    (hobs :
      let M := 2^(phaseBits τ ht)
      |observed - lowProbability mass (fun i =>
        acceptance τ (publicEstimate M)
          (fun r => probability M (singularTurn (σ i)-(r.val : ℝ)/M)))| ≤ 1/12) :
    let e := whitenedSnapshotEnergy α ((x : ℂ)+(y : ℂ)*Complex.I) (fun a : MGGSlot × Fin L => lazySlot n a.1) defect flip
    let b := phaseBits τ ht
    ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → 2/3 ≤ observed) ∧
    ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → 2/3 ≤ 1-observed) ∧
    (program b).count .deviceForward + 1 = 2^b ∧
    (program b).count .deviceInverse + 1 = 2^b ∧
    τ*(2 : ℝ)^b < 2*(34*(32*π)) ∧
    let tape := DeviceXor.transportTape (program b)
    tape.count .xorForward + tape.count .xorInverse + 4 = 4*2^b := by
  obtain ⟨low,high,forward,inverse,cost⟩ :=
    margulis_frequency_detector hn defect flip hflip α x y τ hx ht htop basis mass σ
      observed hα hiso hdiag hm hsum hmass hσ hobs
  exact ⟨low,high,forward,inverse,cost,DeviceXor.program_raw_transport_calls _⟩

example : (program 8).count .deviceForward = 255 ∧
    (program 8).count .deviceInverse = 255 := by
  obtain ⟨h₀,h₁⟩ := program_calls 8
  exact ⟨by omega,by omega⟩

example : ∑ i : Fin 16, probability 16 (0 - (i.val : ℝ)/16) = 1 := by
  exact probability_total (by decide) 0

#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.margulis_keep_gap
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.margulis_population_keep_one
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PhaseEstimation.centered_tail
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PhaseEstimation.grid_phase_tail
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.margulis_unit_detector
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.margulis_frequency_detector
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.DeviceXor.encoded_margulis_forward
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.DeviceXor.program_raw_transport_calls
