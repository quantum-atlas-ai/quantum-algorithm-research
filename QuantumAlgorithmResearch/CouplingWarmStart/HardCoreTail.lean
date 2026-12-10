import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreModel
import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreContraction
import QuantumAlgorithmResearch.CouplingWarmStart.Potential
set_option backward.isDefEq.respectTransparency false
/-!
# Survival tails of the actual hard-core shared update

The seed is a vertex and a shared Boolean Bernoulli bit. The kernel is the
pushforward of the actual update on legal n-bit configurations. The equivalence
to `Fin N` only renames proof coordinates; no independent-set enumeration or
rank oracle is used by the update. One-step contraction is proved from the
graph's degree bound in `HardCoreContraction`, and transported through actual
powers of this C. The final survival theorem has no assumed mixing certificate.
-/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators
set_option autoImplicit false

variable {n N : ℕ}

noncomputable def hcSeedProbability (p : ℝ) (s : Fin n × Bool) : ℝ :=
  (if s.2 then p else 1-p) / (n : ℝ)

noncomputable def hcEncodedUpdate (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (s : Fin n × Bool) (i : Fin N) : Fin N :=
  e.symm (hcUpdate G s.1 s.2 (e i))

noncomputable def hcCoupling (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (p : ℝ) : CouplingMatrix N :=
  grandKernel (hcSeedProbability p) (hcEncodedUpdate G e)

noncomputable def hcMarginal (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (p : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  grandMarginal (hcSeedProbability p) (hcEncodedUpdate G e)

noncomputable def hcPairPotential (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (q : PairState N) : ℝ :=
  hcDistance (e q.1).val (e q.2).val

theorem hcSeedProbability_nonneg (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Fin n × Bool) : 0 ≤ hcSeedProbability p s := by
  apply div_nonneg _ (Nat.cast_nonneg n)
  split <;> linarith

theorem hcSeedProbability_sum (p : ℝ) (hn : 0 < n) :
    (∑ s : Fin n × Bool, hcSeedProbability p s) = 1 := by
  simp only [hcSeedProbability, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte]
  simp_rw [← add_div]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [hnR]

theorem hcCoupling_stochastic (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n) :
    hcCoupling G e p ∈ Matrix.colStochastic ℝ (PairState N) :=
  grandKernel_column_stochastic (hcSeedProbability p) (hcEncodedUpdate G e)
    (hcSeedProbability_nonneg p hp hp1) (hcSeedProbability_sum p hn)

theorem hcPairPotential_one_le (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (i j : Fin N) (hij : i ≠ j) :
    1 ≤ hcPairPotential G e (i,j) := by
  apply one_le_hcDistance_of_ne
  intro h
  exact hij (e.injective (Subtype.ext h))

theorem hcCoupling_potential_step (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n) (q : PairState N) :
    (∑ z, hcCoupling G e p z q * hcPairPotential G e z) ≤
      (1-(1-(Δ : ℝ)*p)/(n : ℝ)) * hcPairPotential G e q := by
  rcases q with ⟨i,j⟩
  rw [hcCoupling, grandKernel_potential_sum]
  have he : (∑ k : Fin n × Bool, hcSeedProbability p k *
      hcPairPotential G e (hcEncodedUpdate G e k i, hcEncodedUpdate G e k j)) =
      (∑ v : Fin n,
        ((1-p)*hcDistance (hcRawUpdate G v false (e i).val) (hcRawUpdate G v false (e j).val) +
        p*hcDistance (hcRawUpdate G v true (e i).val) (hcRawUpdate G v true (e j).val))) / (n : ℝ) := by
    simp only [hcSeedProbability, hcPairPotential, hcEncodedUpdate, Equiv.apply_symm_apply,
      hcUpdate, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    norm_num
    ring
  rw [he]
  exact hc_one_step_hamming_contraction G Δ hdeg p hp hp1 hn (e i).val (e j).val

theorem hcContraction_nonneg (Δ : ℕ) (p : ℝ) (hp : 0 ≤ p) (hn : 0 < n) :
    0 ≤ 1-(1-(Δ : ℝ)*p)/(n : ℝ) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdp : 0 ≤ (Δ : ℝ)*p := mul_nonneg (Nat.cast_nonneg _) hp
  have hdiv : (1-(Δ : ℝ)*p)/(n : ℝ) ≤ 1 :=
    (div_le_one hnpos).mpr (by linarith)
  linarith

/-- Explicit coalescence tail of the actual encoded graph coupling. -/
theorem hc_survival_power (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n)
    (t : ℕ) (i j : Fin N) :
    survival (hcCoupling G e p) t i j ≤
      (n : ℝ) * (1-(1-(Δ : ℝ)*p)/(n : ℝ))^t := by
  exact survival_le_uniform_potential_power (hcCoupling G e p)
    (hcCoupling_stochastic G e p hp hp1 hn) (hcPairPotential G e)
    (fun q => hcDistance_nonneg _ _) (hcPairPotential_one_le G e)
    (n : ℝ) _ (fun q => hcDistance_le_card _ _) (hcContraction_nonneg Δ p hp hn)
    (hcCoupling_potential_step G e Δ hdeg p hp hp1 hn) t i j

/-- In the low-fugacity regime the exponent is negative. The theorem itself
also remains valid outside that regime, but then does not assert decay. -/
theorem hc_survival_exp (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n)
    (t : ℕ) (i j : Fin N) :
    survival (hcCoupling G e p) t i j ≤
      (n : ℝ) * Real.exp (-((1-(Δ : ℝ)*p)/(n : ℝ)) * (t : ℝ)) := by
  exact survival_le_uniform_potential_exp (hcCoupling G e p)
    (hcCoupling_stochastic G e p hp hp1 hn) (hcPairPotential G e)
    (fun q => hcDistance_nonneg _ _) (hcPairPotential_one_le G e)
    (n : ℝ) _ (Nat.cast_nonneg _) (fun q => hcDistance_le_card _ _)
    (hcContraction_nonneg Δ p hp hn)
    (hcCoupling_potential_step G e Δ hdeg p hp hp1 hn) t i j

end QuantumAlgorithmResearch.CouplingWarmStart
