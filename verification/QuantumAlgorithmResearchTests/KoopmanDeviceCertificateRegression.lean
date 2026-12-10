module

import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.KoopmanPopulationThreshold
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped BigOperators
open QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device

example {V A I O : Type*}
    [Fintype V] [Fintype A] [Fintype I] [Fintype O] [DecidableEq I]
    (slot : A → Equiv.Perm V) (defect : V → A → Bool)
    (flip : V → V) (hflip : Function.Involutive flip)
    (α : ℂ) (x y distance τ : ℝ) (b perBlock : ℕ)
    (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (mass σ : I → ℝ)
    (estimate prob : I → O → ℝ) (observed : ℝ)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1)
    (ht : 0 < τ) (htop : τ ≤ 1/16) (hx : 1/2 ≤ x) (hd : 0 ≤ distance)
    (hiso : ∀ c, coeffNorm (basis c) = coeffNorm c)
    (hdiag : ∀ c,
      whitenedSnapshotEnergy α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect flip c =
        ∑ i, σ i ^ 2 * Complex.normSq (basis c i))
    (hm : ∀ i, 0 ≤ mass i ∧ mass i ≤ 1) (hsum : ∑ i, mass i = 1)
    (hkeep : ∀ i, distance/2 + x*(1-mass i)/20 ≤
      whitenedSnapshotEnergy α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect flip
        (basis.symm (coordinate i)))
    (hs : ∀ i, 0 ≤ σ i ∧ σ i ≤ 4)
    (hp : ∀ i o, 0 ≤ prob i o) (htotal : ∀ i, ∑ o, prob i o = 1)
    (hbad : ∀ i, (∑ o ∈ Finset.univ.filter
        (fun o => ¬ |estimate i o - phase (σ i)| ≤ τ/16), prob i o) ≤ 1/32)
    (hobs : |observed - lowProbability mass (fun i => acceptance τ (estimate i) (prob i))| ≤ 1/12) :
    let e := whitenedSnapshotEnergy α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect flip
    ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → 2/3 ≤ observed) ∧
    ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → 2/3 ≤ 1 - observed) ∧
    deviceCalls b perBlock + 2*perBlock = 2^b * (2*perBlock) :=
  snapshot_population_threshold slot defect flip hflip α x y distance τ b perBlock basis mass σ
    estimate prob observed hα ht htop hx hd hiso hdiag hm hsum hkeep hs hp htotal hbad hobs

example : (transport (fun _ : Unit => Equiv.refl Unit) (fun _ _ => true))
    ((), (), true, false) = ((), (), true, true) := rfl

example : (transport (fun _ : Unit => Equiv.refl Unit) (fun _ _ => true))
    ((), (), false, false) = ((), (), false, false) := rfl

example : deviceCalls 6 2 = 252 := rfl

example : 31/32 ≤ acceptance (1/16) (fun _ : Unit => 0) (fun _ => 1) := by
  norm_num [acceptance]

#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.embedding_isometry
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.acceptance_of_phase_tail
#print axioms QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.snapshot_population_threshold
