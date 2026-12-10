module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochCoordinateComparison
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochMaterialSchur
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSourceEnergy

/-!

# The lowest Schur block of the actual periodic material
-/

set_option autoImplicit false
set_option warningAsError true

open scoped InnerProductSpace

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- The canonical Hilbert coordinates are constructed from the original
periodic cell, its actual material coefficient and its physical source. -/
public noncomputable def actualPhysicalSchurCoordinates {M : ℕ} (label : Option (Fin M)) :
    PhysicalSchurCoordinates (H := PhysicalEnergy label) label where
  K := physicalLinearOperator label
  L := physicalQuadraticOperator label
  mass := physicalMassOperator label
  source := physicalSchurSource label
  Ksymm x y := by
    refine (physicalLinear_inner label x y).trans (Eq.trans ?_ (physicalLinear_inner label y x).symm)
    rw [real_inner_comm (physicalGaugeMap label y) (physicalTangentMap label x),
      real_inner_comm (physicalTangentMap label y) (physicalGaugeMap label x),add_comm]
  Lsymm x y :=
    (physicalQuadratic_inner label x y).trans
      ((real_inner_comm _ _).trans (physicalQuadratic_inner label y x).symm)
  massSymm x y :=
    (physicalMass_inner label x y).trans
      ((real_inner_comm _ _).trans (physicalMass_inner label y x).symm)
  massNonneg x := (physicalMass_inner label x x).symm ▸ real_inner_self_nonneg
  Knorm := physicalLinearOperator_norm label
  Lnorm := physicalQuadraticOperator_norm label
  massNorm := physicalMassOperator_norm label
  sourceNorm := physicalSchurSource_norm label
  sourceEnergy := physicalSchurSource_energy label
  formWitness θ _ := physical_form_witness label θ
  lowestLe θ _ := physical_form_lower label θ

/-- The Schur expansion applies to the bottom of the actual periodic
magnetic variational form and the full separated source energy. -/
public noncomputable def actualLowestSchur {M : ℕ} (label : Option (Fin M)) (θ : ℝ)
    (hθ : 0 ≤ θ) (ht : θ ≤ 1/4) :
    LowestSchur (H := PhysicalEnergy label) blochSpeed θ (materialLowest label θ)
      (materialModalEnergy label) :=
  (actualPhysicalSchurCoordinates label).toLowestSchur θ hθ ht

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
