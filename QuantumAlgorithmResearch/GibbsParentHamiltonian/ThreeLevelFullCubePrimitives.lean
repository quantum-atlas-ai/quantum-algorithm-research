module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubePrimitiveData
public import Mathlib.Tactic.FinCases
public import Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Kernel-checked PSD for a bounded full-cube primitive batch

Each full rational LDL identity and each reverse phase relation is checked by
ordinary kernel reduction. Positivity is then transported to the original
complex matrix. No stored determinant, external computation, checksum or
positive-matrix premise is trusted by these theorems.

This certifies exactly 16 selected primitive matrices. Canonical Bernstein
coefficient incidence and the remainder of the 5970-primitive pool are separate.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubePrimitives
open Matrix ThreeLevelFullCubePrimitiveData
open scoped BigOperators ComplexOrder

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem certificate0 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational0 lower0 diagonal0 = true := by
  decide +kernel

theorem rational0_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational0).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational0 lower0 diagonal0 certificate0

theorem primitive0_parts :
    (∀ i j, primitive0Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational0 i j) ∧
    (∀ i j, primitive0Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational0 i j) := by
  decide +kernel

theorem primitive0_eq_phaseGauge : primitive0 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational0 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational0 primitive0Real primitive0Imag
    primitive0_parts.1 primitive0_parts.2

theorem primitive0_posSemidef : primitive0.PosSemidef := by
  rw [primitive0_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational0 rational0_posSemidef

theorem certificate1 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational1 lower1 diagonal1 = true := by
  decide +kernel

theorem rational1_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational1).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational1 lower1 diagonal1 certificate1

theorem primitive1_parts :
    (∀ i j, primitive1Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational1 i j) ∧
    (∀ i j, primitive1Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational1 i j) := by
  decide +kernel

theorem primitive1_eq_phaseGauge : primitive1 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational1 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational1 primitive1Real primitive1Imag
    primitive1_parts.1 primitive1_parts.2

theorem primitive1_posSemidef : primitive1.PosSemidef := by
  rw [primitive1_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational1 rational1_posSemidef

theorem certificate2 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational2 lower2 diagonal2 = true := by
  decide +kernel

theorem rational2_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational2).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational2 lower2 diagonal2 certificate2

theorem primitive2_parts :
    (∀ i j, primitive2Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational2 i j) ∧
    (∀ i j, primitive2Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational2 i j) := by
  decide +kernel

theorem primitive2_eq_phaseGauge : primitive2 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational2 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational2 primitive2Real primitive2Imag
    primitive2_parts.1 primitive2_parts.2

theorem primitive2_posSemidef : primitive2.PosSemidef := by
  rw [primitive2_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational2 rational2_posSemidef

theorem certificate3 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational3 lower3 diagonal3 = true := by
  decide +kernel

theorem rational3_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational3).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational3 lower3 diagonal3 certificate3

theorem primitive3_parts :
    (∀ i j, primitive3Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational3 i j) ∧
    (∀ i j, primitive3Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational3 i j) := by
  decide +kernel

theorem primitive3_eq_phaseGauge : primitive3 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational3 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational3 primitive3Real primitive3Imag
    primitive3_parts.1 primitive3_parts.2

theorem primitive3_posSemidef : primitive3.PosSemidef := by
  rw [primitive3_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational3 rational3_posSemidef

theorem certificate4 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational4 lower4 diagonal4 = true := by
  decide +kernel

theorem rational4_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational4).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational4 lower4 diagonal4 certificate4

theorem primitive4_parts :
    (∀ i j, primitive4Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational4 i j) ∧
    (∀ i j, primitive4Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational4 i j) := by
  decide +kernel

theorem primitive4_eq_phaseGauge : primitive4 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational4 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational4 primitive4Real primitive4Imag
    primitive4_parts.1 primitive4_parts.2

theorem primitive4_posSemidef : primitive4.PosSemidef := by
  rw [primitive4_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational4 rational4_posSemidef

theorem certificate5 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational5 lower5 diagonal5 = true := by
  decide +kernel

theorem rational5_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational5).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational5 lower5 diagonal5 certificate5

theorem primitive5_parts :
    (∀ i j, primitive5Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational5 i j) ∧
    (∀ i j, primitive5Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational5 i j) := by
  decide +kernel

theorem primitive5_eq_phaseGauge : primitive5 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational5 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational5 primitive5Real primitive5Imag
    primitive5_parts.1 primitive5_parts.2

theorem primitive5_posSemidef : primitive5.PosSemidef := by
  rw [primitive5_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational5 rational5_posSemidef

theorem certificate6 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational6 lower6 diagonal6 = true := by
  decide +kernel

theorem rational6_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational6).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational6 lower6 diagonal6 certificate6

theorem primitive6_parts :
    (∀ i j, primitive6Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational6 i j) ∧
    (∀ i j, primitive6Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational6 i j) := by
  decide +kernel

theorem primitive6_eq_phaseGauge : primitive6 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational6 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational6 primitive6Real primitive6Imag
    primitive6_parts.1 primitive6_parts.2

theorem primitive6_posSemidef : primitive6.PosSemidef := by
  rw [primitive6_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational6 rational6_posSemidef

theorem certificate7 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational7 lower7 diagonal7 = true := by
  decide +kernel

theorem rational7_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational7).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational7 lower7 diagonal7 certificate7

theorem primitive7_parts :
    (∀ i j, primitive7Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational7 i j) ∧
    (∀ i j, primitive7Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational7 i j) := by
  decide +kernel

theorem primitive7_eq_phaseGauge : primitive7 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational7 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational7 primitive7Real primitive7Imag
    primitive7_parts.1 primitive7_parts.2

theorem primitive7_posSemidef : primitive7.PosSemidef := by
  rw [primitive7_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational7 rational7_posSemidef

theorem certificate8 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational8 lower8 diagonal8 = true := by
  decide +kernel

theorem rational8_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational8).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational8 lower8 diagonal8 certificate8

theorem primitive8_parts :
    (∀ i j, primitive8Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational8 i j) ∧
    (∀ i j, primitive8Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational8 i j) := by
  decide +kernel

theorem primitive8_eq_phaseGauge : primitive8 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational8 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational8 primitive8Real primitive8Imag
    primitive8_parts.1 primitive8_parts.2

theorem primitive8_posSemidef : primitive8.PosSemidef := by
  rw [primitive8_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational8 rational8_posSemidef

theorem certificate9 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational9 lower9 diagonal9 = true := by
  decide +kernel

theorem rational9_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational9).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational9 lower9 diagonal9 certificate9

theorem primitive9_parts :
    (∀ i j, primitive9Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational9 i j) ∧
    (∀ i j, primitive9Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational9 i j) := by
  decide +kernel

theorem primitive9_eq_phaseGauge : primitive9 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational9 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational9 primitive9Real primitive9Imag
    primitive9_parts.1 primitive9_parts.2

theorem primitive9_posSemidef : primitive9.PosSemidef := by
  rw [primitive9_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational9 rational9_posSemidef

theorem certificate10 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational10 lower10 diagonal10 = true := by
  decide +kernel

theorem rational10_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational10).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational10 lower10 diagonal10 certificate10

theorem primitive10_parts :
    (∀ i j, primitive10Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational10 i j) ∧
    (∀ i j, primitive10Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational10 i j) := by
  decide +kernel

theorem primitive10_eq_phaseGauge : primitive10 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational10 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational10 primitive10Real primitive10Imag
    primitive10_parts.1 primitive10_parts.2

theorem primitive10_posSemidef : primitive10.PosSemidef := by
  rw [primitive10_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational10 rational10_posSemidef

theorem certificate11 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational11 lower11 diagonal11 = true := by
  decide +kernel

theorem rational11_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational11).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational11 lower11 diagonal11 certificate11

theorem primitive11_parts :
    (∀ i j, primitive11Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational11 i j) ∧
    (∀ i j, primitive11Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational11 i j) := by
  decide +kernel

theorem primitive11_eq_phaseGauge : primitive11 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational11 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational11 primitive11Real primitive11Imag
    primitive11_parts.1 primitive11_parts.2

theorem primitive11_posSemidef : primitive11.PosSemidef := by
  rw [primitive11_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational11 rational11_posSemidef

theorem certificate12 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational12 lower12 diagonal12 = true := by
  decide +kernel

theorem rational12_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational12).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational12 lower12 diagonal12 certificate12

theorem primitive12_parts :
    (∀ i j, primitive12Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational12 i j) ∧
    (∀ i j, primitive12Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational12 i j) := by
  decide +kernel

theorem primitive12_eq_phaseGauge : primitive12 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational12 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational12 primitive12Real primitive12Imag
    primitive12_parts.1 primitive12_parts.2

theorem primitive12_posSemidef : primitive12.PosSemidef := by
  rw [primitive12_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational12 rational12_posSemidef

theorem certificate13 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational13 lower13 diagonal13 = true := by
  decide +kernel

theorem rational13_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational13).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational13 lower13 diagonal13 certificate13

theorem primitive13_parts :
    (∀ i j, primitive13Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational13 i j) ∧
    (∀ i j, primitive13Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational13 i j) := by
  decide +kernel

theorem primitive13_eq_phaseGauge : primitive13 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational13 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational13 primitive13Real primitive13Imag
    primitive13_parts.1 primitive13_parts.2

theorem primitive13_posSemidef : primitive13.PosSemidef := by
  rw [primitive13_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational13 rational13_posSemidef

theorem certificate14 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational14 lower14 diagonal14 = true := by
  decide +kernel

theorem rational14_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational14).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational14 lower14 diagonal14 certificate14

theorem primitive14_parts :
    (∀ i j, primitive14Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational14 i j) ∧
    (∀ i j, primitive14Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational14 i j) := by
  decide +kernel

theorem primitive14_eq_phaseGauge : primitive14 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational14 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational14 primitive14Real primitive14Imag
    primitive14_parts.1 primitive14_parts.2

theorem primitive14_posSemidef : primitive14.PosSemidef := by
  rw [primitive14_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational14 rational14_posSemidef

theorem certificate15 : Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL rational15 lower15 diagonal15 = true := by
  decide +kernel

theorem rational15_posSemidef : (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.complexify rational15).PosSemidef :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.checkLDL_sound rational15 lower15 diagonal15 certificate15

theorem primitive15_parts :
    (∀ i j, primitive15Real i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j + Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational15 i j) ∧
    (∀ i j, primitive15Imag i j =
      (Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal j - Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseReal i * Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseImag j) * rational15 i j) := by
  decide +kernel

theorem primitive15_eq_phaseGauge : primitive15 = Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge rational15 :=
  Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.fromParts_eq_phaseGauge rational15 primitive15Real primitive15Imag
    primitive15_parts.1 primitive15_parts.2

theorem primitive15_posSemidef : primitive15.PosSemidef := by
  rw [primitive15_eq_phaseGauge]
  exact Qatlib.Papers.GibbsSampl26.FiniteModels.ThreeLevelGramCertificate.phaseGauge_posSemidef rational15 rational15_posSemidef

theorem primitive_posSemidef (i : Fin 16) : (primitive i).PosSemidef := by
  fin_cases i
  · exact primitive0_posSemidef
  · exact primitive1_posSemidef
  · exact primitive2_posSemidef
  · exact primitive3_posSemidef
  · exact primitive4_posSemidef
  · exact primitive5_posSemidef
  · exact primitive6_posSemidef
  · exact primitive7_posSemidef
  · exact primitive8_posSemidef
  · exact primitive9_posSemidef
  · exact primitive10_posSemidef
  · exact primitive11_posSemidef
  · exact primitive12_posSemidef
  · exact primitive13_posSemidef
  · exact primitive14_posSemidef
  · exact primitive15_posSemidef

theorem primitive_quadratic_nonneg (i : Fin 16) (z : Fin 15 → ℂ) :
    0 ≤ star z ⬝ᵥ (primitive i *ᵥ z) :=
  (primitive_posSemidef i).dotProduct_mulVec_nonneg z

end QuantumAlgorithmResearch.GibbsParentHamiltonian.ThreeLevelFullCubePrimitives
