import QuantumAlgorithmResearch.GibbsParentHamiltonian.SymmetricNodeRadiusScalars

/-! Exact consumers of the constructive scalar radius. These tests do not
assert a physical comparison without the separately proved full-source bridge.
The weights below are pair masses, not twice the original physical time mass.
-/
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators
namespace QuantumAlgorithmResearchTests.GibbsSymmetricNodeRadiusRegression

example (v : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ (1 / 2 : ℝ)) :
    Real.exp v - 1 ≤ 2 * v ∧ Real.exp v - 1 - v ≤ 2 * v ^ 2 :=
  exp_remainders_le_half_interval v hv0 hv

example (B v : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ (5 / 2 : ℝ))
    (hv0 : 0 ≤ v) (hv : v ≤ (1 / 2 : ℝ)) :
    B ^ 2 * (Real.exp v - 1) ^ 2 +
      2 * Real.sqrt 2 * B * (Real.exp v - 1 - v) ≤ 40 * v ^ 2 :=
  symmetricTimeError_le_forty_mul_sq B v hB0 hB hv0 hv

example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (t : ℝ)
    (ht : 7 * noncommutingPauliSharpRate β K k * |t| ≤ Real.sqrt ε) :
    noncommutingEvenTimeError β (noncommutingPauliSharpRate β K k) t ≤ ε :=
  noncommutingEvenTimeError_le_epsilon_oneFifth β K hK0 k hsmall ε hε0 hε1 t ht

example {ξ : Type*} [Fintype ξ] (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (weights offsets : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (hmass : ∑ i, weights i = 1)
    (hradius : ∀ i, 0 < weights i →
      7 * noncommutingPauliSharpRate β K k * |offsets i| ≤ Real.sqrt ε) :
    (∑ i, weights i * noncommutingEvenTimeError β
      (noncommutingPauliSharpRate β K k) (offsets i)) ≤ ε :=
  sum_noncommutingEvenTimeError_le_epsilon_oneFifth β K hK0 k hsmall
    ε hε0 hε1 weights offsets hw hmass hradius

private noncomputable def masses (i : Fin 3) : ℝ :=
  if i = 0 then 1 / 3 else if i = 1 then 2 / 3 else 0
private def offsets (far : ℝ) (i : Fin 3) : ℝ := if i = 2 then far else 0

example (β κ far : ℝ) :
    (∑ i, masses i * noncommutingEvenTimeError β κ (offsets far i)) = 0 := by
  simp [masses, offsets, Fin.sum_univ_three]

/-- The far node has zero mass; a correct window hypothesis may ignore it. -/
example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) (far : ℝ) :
    (∑ i, masses i * noncommutingEvenTimeError β
      (noncommutingPauliSharpRate β K k) (offsets far i)) ≤ 0 := by
  apply sum_noncommutingEvenTimeError_le_epsilon_oneFifth β K hK0 k hsmall
    0 (by norm_num) (by norm_num) masses (offsets far)
  · intro i; fin_cases i <;> norm_num [masses]
  · simp [masses, Fin.sum_univ_three]; norm_num
  · intro i hi
    fin_cases i <;> simp_all [masses, offsets]

example (β t : ℝ) : noncommutingEvenTimeError β 0 t = 0 :=
  noncommutingEvenTimeError_zero_rate β t

#print axioms exp_remainders_le_half_interval
#print axioms symmetricTimeError_le_forty_mul_sq
#print axioms noncommutingEvenTimeError_le_forty_mul_sq_oneFifth
#print axioms noncommutingEvenTimeError_le_epsilon_oneFifth
#print axioms sum_noncommutingEvenTimeError_le_epsilon_oneFifth

end QuantumAlgorithmResearchTests.GibbsSymmetricNodeRadiusRegression
