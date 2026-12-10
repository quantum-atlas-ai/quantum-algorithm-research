module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.MargulisKeep
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PhaseEstimation
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!

The unit-frequency detector is uniform over all hidden defects and uses the
actual lazy graph, the unitary Fourier bin law, and expanded forward/inverse
device calls.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device

open scoped BigOperators
open Real PhaseEstimation

noncomputable section

/-- A dyadic grid meeting the public error budget exists for every positive tolerance. -/
theorem phase_grid_exists (τ : ℝ) (hτ : 0 < τ) :
    ∃ bits : ℕ, 34*(32*π) ≤ τ*(2 : ℝ)^bits := by
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (34*(32*π)/τ) (show (1 : ℝ) < 2 by norm_num)
  have h := (div_lt_iff₀ hτ).1 hb
  exact ⟨b, by linarith only [h]⟩

/-- The phase register depends only on the requested resolution, not the hidden
    device or one choice of the population singular directions. -/
def phaseBits (τ : ℝ) (hτ : 0 < τ) : ℕ := Nat.find (phase_grid_exists τ hτ)

/-- The chosen register gives the proven Fourier tail at the required resolution. -/
theorem phaseBits_lower (τ : ℝ) (hτ : 0 < τ) :
    34*(32*π) ≤ τ*(2 : ℝ)^(phaseBits τ hτ) :=
  Nat.find_spec (phase_grid_exists τ hτ)

/-- The public grid uses fewer than twice the target number of points. -/
theorem phaseBits_upper (τ : ℝ) (hτ : 0 < τ) (htop : τ ≤ 1/16) :
    τ*(2 : ℝ)^(phaseBits τ hτ) < 2*(34*(32*π)) := by
  have hb : phaseBits τ hτ ≠ 0 := by
    intro h
    have hh := phaseBits_lower τ hτ
    rw [h, pow_zero, mul_one] at hh
    linarith [two_le_pi]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hb
  have hprev : ¬ 34*(32*π) ≤ τ*(2 : ℝ)^k := by
    apply Nat.find_min (phase_grid_exists τ hτ)
    change k < phaseBits τ hτ
    omega
  rw [hk, pow_succ]
  linarith only [lt_of_not_ge hprev]

/-- The two-reflection phase expressed in turns for the public inverse Fourier readout. -/
def singularTurn (σ : ℝ) : ℝ := phase σ/(2*π)

/-- Every actual normalized singular direction sits within the folded half-turn. -/
theorem singularTurn_range {σ : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ singularTurn σ ∧ singularTurn σ ≤ 1/2 := by
  unfold singularTurn phase
  have ha : 0 ≤ arcsin (σ/4) := by
    rw [← arcsin_zero]
    exact arcsin_le_arcsin (by positivity)
  have hb := arcsin_le_pi_div_two (σ/4)
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩

/-- The unit-frequency device theorem uses the original snapshot dictionary,
    with the mean-zero gap supplied by the actual retained Margulis branch.
    The same Fourier detector and gate list apply to every promised defect. -/
theorem margulis_unit_detector {n L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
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
    τ*(2 : ℝ)^b < 2*(34*(32*π)) := by
  let b := phaseBits τ ht
  let M := 2^b
  let slot := fun a : MGGSlot × Fin L => lazySlot n a.1
  let p := fun (i : I) (r : Fin M) => probability M (singularTurn (σ i)-(r.val : ℝ)/M)
  have hM : 0 < M := by dsimp [M]; positivity
  have hsize : 34*(32*π) ≤ τ*(M : ℝ) := by
    simpa [M,b] using phaseBits_lower τ ht
  have hkeep (i : I) : 0/2+1*(1-mass i)/20 ≤
      whitenedSnapshotEnergy α 1 slot defect flip (basis.symm (coordinate i)) := by
    rw [whitenedSnapshotEnergy_eq α 1 slot defect flip hflip, hmass]
    have h := margulis_population_keep_one hn α defect (basis.symm (coordinate i)) hα
    change (1/20 : ℝ)*coeffNorm (centered (basis.symm (coordinate i))) ≤
      energy α 1 slot defect (basis.symm (coordinate i)) at h
    linarith only [h]
  have htail (i : I) : (∑ r ∈ Finset.univ.filter (fun r : Fin M =>
        ¬ |publicEstimate M r-phase (σ i)| ≤ τ/16), p i r) ≤ 1/32 := by
    have hturn : 2*π*singularTurn (σ i) = phase (σ i) := by
      unfold singularTurn
      field_simp [pi_ne_zero]
    rw [← hturn]
    exact grid_phase_tail hM _ τ (singularTurn_range (hσ i).1).1
      (singularTurn_range (hσ i).1).2 ht hsize
  have hZ : ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ)*Complex.I = 1 := by norm_num
  have hd := snapshot_population_threshold slot defect flip hflip α 1 0 0 τ b 1 basis mass
    σ (fun _ => publicEstimate M) p observed hα ht htop (by norm_num) (by norm_num) hiso
    (by rw [hZ]; exact hdiag) hm hsum (by rw [hZ]; exact hkeep) hσ
    (fun _ _ => sq_nonneg _) (fun i => probability_total hM (singularTurn (σ i))) htail hobs
  rw [hZ] at hd
  exact ⟨hd.1,hd.2.1,(program_calls b).1,(program_calls b).2,phaseBits_upper τ ht htop⟩

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device
