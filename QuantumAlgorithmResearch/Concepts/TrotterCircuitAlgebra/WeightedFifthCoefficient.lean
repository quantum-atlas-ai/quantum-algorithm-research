module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingWeightedJet
public import Mathlib.Tactic

@[expose] public section
/-! The actual normalized fifth coefficient, via weighted Strang defects. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch

def fourthWeightedJet (a : ℝ) : WeightedJetParameters :=
  advanceWeightedJet
    (advanceWeightedJet
      (advanceWeightedJet
        (advanceWeightedJet (advanceWeightedJet zeroWeightedJet a) a) (1-4*a)) a) a

def fifthLambda (a : ℝ) : ℝ := -2/25 + (52/75)*a - (41/25)*a^2
def fifthKappa (a : ℝ) : ℝ := -1/300 + (13/450)*a - (2/75)*a^2

theorem fourthWeightedJet_parameters (a : ℝ)
    (ha : 60*a^3 - 48*a^2 + 12*a - 1 = 0) :
    fourthWeightedJet a =
      ⟨1,0,0,0,fifthKappa a,-2*fifthKappa a,fifthKappa a,fifthLambda a⟩ := by
  unfold fourthWeightedJet advanceWeightedJet zeroWeightedJet fifthKappa fifthLambda
  congr 1
  · ring
  · linear_combination -ha
  · linear_combination (-1/2 : ℝ)*ha
  · linear_combination (-1/2 : ℝ)*ha
  · linear_combination ((-2/3 : ℝ)*a^2+(29/90)*a-17/100)*ha
  · linear_combination ((4/3 : ℝ)*a^2-(29/45)*a-4/25)*ha
  · linear_combination ((-2/3 : ℝ)*a^2+(29/90)*a-17/100)*ha
  · linear_combination (-17*a^2+(116/15)*a-27/25)*ha

variable {R : Type} [Ring R] [Algebra ℝ R]

def fourthCoefficientSeries (A B : R) (a : ℝ) : PowerSeries R :=
  strangCoefficientSeries A B a * strangCoefficientSeries A B a *
    strangCoefficientSeries A B (1-4*a) * strangCoefficientSeries A B a *
    strangCoefficientSeries A B a

theorem fourth_coefficient_weightedJet (A B : R) (a : ℝ) :
    HasWeightedJet (fourthCoefficientSeries A B a) (A+B)
      (strangDefectThree A B) (strangDefectFive A B) (fourthWeightedJet a) := by
  have h0 := weightedJet_one (A+B) (strangDefectThree A B) (strangDefectFive A B)
  have ha := strang_weightedJet A B a
  have hb := strang_weightedJet A B (1-4*a)
  have h1 := weightedJet_append _ _ _ _ _ _ _ h0 ha
  have h2 := weightedJet_append _ _ _ _ _ _ _ h1 ha
  have h3 := weightedJet_append _ _ _ _ _ _ _ h2 hb
  have h4 := weightedJet_append _ _ _ _ _ _ _ h3 ha
  have h5 := weightedJet_append _ _ _ _ _ _ _ h4 ha
  simpa only [one_mul, fourthCoefficientSeries, fourthWeightedJet] using! h5

theorem fourth_fifth_defect (A B : R) (a : ℝ)
    (ha : 60*a^3 - 48*a^2 + 12*a - 1 = 0) :
    PowerSeries.coeff 5 (fourthCoefficientSeries A B a) - (1/120 : ℝ) • (A+B)^5 =
      fifthLambda a • strangDefectFive A B +
      fifthKappa a • ((A+B)^2 * strangDefectThree A B -
        2 • ((A+B) * strangDefectThree A B * (A+B)) +
        strangDefectThree A B * (A+B)^2) := by
  have h := (fourth_coefficient_weightedJet A B a).five
  rw [fourthWeightedJet_parameters a ha] at h
  rw [h]
  norm_num only [one_pow, WeightedJetParameters.s, WeightedJetParameters.x,
    WeightedJetParameters.y, WeightedJetParameters.z, WeightedJetParameters.e]
  module

theorem fourth_coefficients_through_four (A B : R) (a : ℝ)
    (ha : 60*a^3 - 48*a^2 + 12*a - 1 = 0) (j : ℕ) (hj : j ≤ 4) :
    PowerSeries.coeff j (fourthCoefficientSeries A B a) =
      ((j.factorial : ℝ)⁻¹) • (A+B)^j := by
  have h := fourth_coefficient_weightedJet A B a
  rw [fourthWeightedJet_parameters a ha] at h
  rcases h with ⟨h0,h1,h2,h3,h4,_⟩
  interval_cases j <;> norm_num [h0,h1,h2,h3,h4,Nat.factorial]

end TrotterConnectedIsingResearch
