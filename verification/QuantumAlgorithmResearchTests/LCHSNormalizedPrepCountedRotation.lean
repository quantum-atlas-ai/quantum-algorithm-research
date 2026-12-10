module

public import QuantumAlgorithmResearch.Concepts.BitWordCompiler.NativeRotationSearch

/-! # Exact answer and work of the counted rotation search -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.LCHSNormalizedPrepCountedRotation

open QuantumAlgorithmResearch.LCHSNormalizedPreparation

/-- The three-four-five input exhausts 121 predicates at depth four and
finds the first accepted word after 160 predicates at depth five. -/
theorem three_four_five_exact_receipts :
    certifiedRotationReceipt 3 4 5 (1 / 7) 4 = (none, 121) ∧
      certifiedRotationReceipt 3 4 5 (1 / 7) 5 = (some [0, 1, 1, 0, 2], 160) := by
  constructor
  · rw [certifiedRotationReceipt_spec, findCertifiedRotation_threeFourFive.1,
      nativeRotationCertificateTests_threeFourFive.1]
  · rw [certifiedRotationReceipt_spec, findCertifiedRotation_threeFourFive.2,
      nativeRotationCertificateTests_threeFourFive.2]

end QuantumAlgorithmResearchTests.LCHSNormalizedPrepCountedRotation
