module

public import QuantumAlgorithmResearch.BlaschkeBaxterExtension.OneFactorCoefficient
public import QuantumAlgorithmResearch.ConstrainedQaoaMixerAdvantage.K4DepthOne
public import QuantumAlgorithmResearch.NormalizedKroneckerDequantization.StandardFamily
public import QuantumAlgorithmResearch.StructuredSdpPrecision.RationalCertificate
import QuantumAlgorithmResearch.WeldedTreePath.Witness

namespace QuantumAlgorithmResearchTests.ColdPursuitFiniteModels

open QuantumAlgorithmResearch

open WeldedTreePath in
theorem weldedPathReconstruction (n : Nat) (hn : 2 ≤ n) (word : List Color)
    (hw : word ∈ colorWords n) :
    (dbOf word).length = n ∧ acceptsPath (dbOf word) (labelSeq word) :=
  ⟨(witness_reconstruction_tight n hn word hw).2.1, (witness_reconstruction_tight n hn word hw).2.2.1⟩

public theorem blaschkeLinearCoefficient (n : Nat) (hn : 1 ≤ n) :
    -((BlaschkeBaxterExtension.OneFactorCoefficient.scaledPartial n).coeff 1) /
      ((2 : ℚ) ^ n) = -(1 / 2 : ℚ) :=
  (BlaschkeBaxterExtension.OneFactorCoefficient.oneFactor_scalar_baxter_certificate n hn).2.2.2.1

open ConstrainedQaoaMixerAdvantage in
public theorem k4MixerCoefficients :
    quadCoeff voidEntry = quadCoeff stayEntry ∧
      degreeFourNumerator voidEntry = -64 ∧
      degreeFourNumerator stayEntry = -100 ∧
      staySplitFactors = 2 * packedLayerTerms :=
  ⟨quadratic_coefficients_agree.1.trans quadratic_coefficients_agree.2.symm,
    degree_four_numerators.1, degree_four_numerators.2, stay_split_doubles_packed⟩

open NormalizedKroneckerDequantization in
public theorem kroneckerMassNormalization (n : Nat) (hn : 4 ≤ n) :
    normalizedTrivial n + normalizedStd n + normalizedPair n + normalizedWedge n = 1 :=
  normalizedFamily_sums_to_one n hn

open StructuredSdpPrecision in
public theorem sdpIntermediateBudget : budgetValue 2 4 = 77 / 85 := budget_chain_four.2.1

end QuantumAlgorithmResearchTests.ColdPursuitFiniteModels
