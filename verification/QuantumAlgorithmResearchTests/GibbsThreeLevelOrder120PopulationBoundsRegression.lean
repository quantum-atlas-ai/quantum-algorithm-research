import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120PopulationBounds
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernsteinBridge
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelClockInvariantForm
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace
import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelPermutations
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120HighFace
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelOrder120LowFace
open QuantumAlgorithmResearch.GibbsParentHamiltonian


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCluster ThreeLevelInvariant Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain
open Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120PopulationBounds Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120
open scoped BigOperators

namespace QuantumAlgorithmResearchTests.GibbsThreeLevelOrder120PopulationBoundsRegression
set_option autoImplicit false
set_option warningAsError true
noncomputable section

theorem physical_constraint_is_essential :
    40 < Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelBernstein.quadratic (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120HighFace.literalFaceGram 0 1)
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCoordinateMetric.fullCoordinates 1 1 0) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120PopulationBounds.relaxed_high_population_counterexample

theorem actual_high_population_formula (S : ℝ) (hs : 0 ≤ S) (c d : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 S 0 c d 0 =
      (20/9 : ℝ) * Complex.normSq c +
      (52/9 : ℝ) * Complex.normSq (c+(Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain S:ℂ)*d) +
      (532/81 : ℝ) * Complex.normSq d :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120PopulationBounds.high_population_stack_formula S hs c d

theorem actual_low_population_formula (s : ℝ) (hs : 0 ≤ s) (c d : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 s c d 0 =
      (20/9 : ℝ) * Complex.normSq c +
      (52/9 : ℝ) * Complex.normSq (((Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.halfWeight s*Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelCompactDomain.gain s:ℝ):ℂ)*c+d) +
      (532/81 : ℝ) * Complex.normSq d :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120PopulationBounds.low_population_stack_formula s hs c d

theorem actual_high_population_upper (S : ℝ) (hs : 0 ≤ S) (c d : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 S 0 c d 0 ≤
      20 * (Complex.normSq c + Complex.normSq d) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120PopulationBounds.high_population_stack_le_twenty S hs c d

theorem actual_low_population_upper (s : ℝ) (hs : 0 ≤ s) (c d : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 s c d 0 ≤
      20 * (Complex.normSq c + Complex.normSq d) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120PopulationBounds.low_population_stack_le_twenty s hs c d

theorem scalar_endpoint (c d : ℂ) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.stackSquare Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 0 c d 0 ≤
      20 * (Complex.normSq c + Complex.normSq d) :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120PopulationBounds.high_population_stack_le_twenty 0 (by norm_num) c d

theorem actual_high_population_normalization (S : ℝ) (hs : 0 ≤ S) (X : Operator 4)
    (hX : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 X = 0) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 S 0 X ≤
      (5/3 : ℝ)*Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 S 0 X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120PopulationBounds.high_population_plainEnergy_le S hs X hX

theorem actual_low_population_normalization (s : ℝ) (hs : 0 ≤ s) (X : Operator 4)
    (hX : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.fastPart Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 X = 0) :
    Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.plainEnergy Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 s X ≤
      (5/3 : ℝ)*Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelInvariant.invariantMass Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120.order120 0 s X :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelOrder120PopulationBounds.low_population_plainEnergy_le s hs X hX

#print axioms physical_constraint_is_essential
#print axioms actual_high_population_formula
#print axioms actual_low_population_formula
#print axioms actual_high_population_upper
#print axioms actual_low_population_upper
#print axioms scalar_endpoint
#print axioms actual_high_population_normalization
#print axioms actual_low_population_normalization
end
end QuantumAlgorithmResearchTests.GibbsThreeLevelOrder120PopulationBoundsRegression
