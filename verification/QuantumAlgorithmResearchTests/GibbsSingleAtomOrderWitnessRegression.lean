import QuantumAlgorithmResearch.GibbsParentHamiltonian.SingleAtomOrderWitness

open Filter Set
open scoped Topology
open QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- A candidate physical denominator may be identified only locally on the
positive side. The consumer requires the actual identity as a premise. -/
example (p q g : ℝ → ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hp : Tendsto p (𝓝[>] 0) (𝓝 p₀)) (hq : Tendsto q (𝓝[>] 0) (𝓝 (2*p₀)))
    (hg : ∀ᶠ b in 𝓝[>] (0:ℝ), g b = singleAtomWitnessDamped p q b) :
    Tendsto (fun b => (p b/g b-1)/b^2) (𝓝[>] 0) (𝓝 (-3/4 : ℝ)) := by
  apply (singleAtomWitness_relative_quadratic p q hp₀ hp hq).congr'
  filter_upwards [hg] with b hb
  rw [hb]

/-- The normalized error cannot tend to zero: the quadratic term is present. -/
example (p q : ℝ → ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hp : Tendsto p (𝓝[>] 0) (𝓝 p₀)) (hq : Tendsto q (𝓝[>] 0) (𝓝 (2*p₀))) :
    ¬ Tendsto (fun b => (p b / singleAtomWitnessDamped p q b - 1) / b^2)
      (𝓝[>] 0) (𝓝 0) := by
  intro hz
  have h := tendsto_nhds_unique (singleAtomWitness_relative_quadratic p q hp₀ hp hq) hz
  norm_num at h

#print axioms singleAtomWitnessChi_quadratic
#print axioms singleAtomWitness_relative_quadratic
#print axioms singleAtomWitness_relative_quadratic_rescaled
