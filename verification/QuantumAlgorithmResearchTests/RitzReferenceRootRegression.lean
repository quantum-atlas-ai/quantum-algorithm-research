import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGRoot
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1BooleanRootAccuracy
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootArguments
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootMean
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootNorm
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootNormalizer
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootPhysicalError
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootRatio
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootRun
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReferenceRootSource
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1TransverseNonzeroGuard
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/- BooleanRootAccuracyAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.BooleanRootAccuracyAudit
open QuantumAlgorithmResearch.RitzQuantumAccess.BooleanRootAccuracy
set_option autoImplicit false

-- The error concerns the actual native graph result, not a replacement root.
example (w k : ℕ) (x : Reg (2*w))
    (hD : 0 < booleanWordLSBValue w (booleanWordAdderRight w x))
    (hA : booleanWordLSBValue w (booleanWordAdderLeft w x) <
      booleanWordLSBValue w (booleanWordAdderRight w x)) :
    let A := booleanWordLSBValue w (booleanWordAdderLeft w x)
    let D := booleanWordLSBValue w (booleanWordAdderRight w x)
    let r := booleanWordLSBValue k (booleanRootResult w k x)
    0 ≤ Real.sqrt ((A:ℝ)/(D:ℝ))-(r:ℝ)/(2:ℝ)^k ∧
      Real.sqrt ((A:ℝ)/(D:ℝ))-(r:ℝ)/(2:ℝ)^k < 1/(2:ℝ)^k := by
  dsimp only
  rw [boolean_root_value]
  exact real_error _ _ k hD hA

example : booleanRootApprox 5 16 4 = 8 := by decide
example : booleanRootApprox 0 1 0 = 0 := rfl
example (A D k : ℕ) : booleanRootApprox A D k < 2^k := nat_word_bound A D k

#print axioms nat_word_bound
#print axioms nat_square_bracket
#print axioms real_error
#print axioms boolean_root_value
#print axioms boolean_root_resources
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.BooleanRootAccuracyAudit

/- ReferenceRootAccessAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ReferenceRootAccessAudit
open Matrix
open scoped Classical Matrix.Norms.L2Operator
set_option autoImplicit false

example (n t : ℕ) :
    ‖(ShiftedSchurReferenceRootAccess.accessFrame n t)ᴴ *
        reflectionProgramMatrix (ShiftedSchurReferenceRootAccess.steps n t) *
        ShiftedSchurReferenceRootAccess.accessFrame n t -
      Matrix.diagonal (fun a : ShiftedSchurCoherentMagnitude.ValidLabel n =>
        ((Real.sqrt (q1ShiftedSchurScaledTau 1
          (q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) a.val.2.2 a.val.2.1))/
          ShiftedSchurReferenceRootRatio.referenceSymbol 1 (q1PeriodicCos (2^n) a.val.1)
            (q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) a.val.2.2 a.val.2.1)))/2:ℝ):ℂ))‖ ≤
      (37/128:ℝ)/(2:ℝ)^t := by
  simpa only [ShiftedSchurReferenceRootAccess.target,
    ShiftedSchurReferenceRootPhysicalError.physicalMean] using
    ShiftedSchurReferenceRootAccess.error n t

#print axioms ShiftedSchurReferenceRootAccess.labelInput_injective
#print axioms ShiftedSchurReferenceRootAccess.labelFrame_isometry
#print axioms ShiftedSchurReferenceRootAccess.frame_isometry
#print axioms ShiftedSchurReferenceRootAccess.corner
#print axioms ShiftedSchurReferenceRootAccess.scalar_error
#print axioms ShiftedSchurReferenceRootAccess.error
#print axioms ShiftedSchurReferenceRootAccess.resources
end QuantumAlgorithmResearch.RitzQuantumAccess.ReferenceRootAccessAudit

/- ReferenceRootArgumentsAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ReferenceRootArgumentsAudit
open Matrix
open scoped Classical
set_option autoImplicit false

example (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    let q := ShiftedSchurReferenceRootSource.precision n Q
    let x := q1NodalGreenInput (2^n) k l (0,e)
    let A := ShiftedSchurReferenceRootSource.unsignedNumerator n Q l e
    let D := ShiftedSchurReferenceRootSource.unsignedDenominator n Q k l e
    booleanWordLSBValue (ShiftedSchurReferenceRootArguments.width q)
      (ShiftedSchurReferenceRootArguments.numeratorBits (2^n) (2^n).size q x) = A ∧
    booleanWordLSBValue (ShiftedSchurReferenceRootArguments.width q)
      (ShiftedSchurReferenceRootArguments.denominatorBits (2^n) (2^n).size q x) = D ∧
    A < 2^(ShiftedSchurReferenceRootArguments.width q) ∧
    D < 2^(ShiftedSchurReferenceRootArguments.width q) ∧ 0 < D ∧ A < D :=
  ShiftedSchurReferenceRootArguments.actual_values n Q k l e hne

example (N n q : ℕ) :
    let p := ShiftedSchurReferenceRootArguments.program N n q
    let gs := booleanDAGSteps p.graph p.output
    reflectionLegal gs ∧ gs.length ≤ 30*p.nodes+2*ShiftedSchurReferenceRootArguments.width q ∧
      QueryCount (reflectionCompile gs) = 0 ∧ GateCount (reflectionCompile gs) = gs.length :=
  ShiftedSchurReferenceRootArguments.resources N n q

example (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n))
    (y : Reg (2*ShiftedSchurReferenceRootArguments.width q)) :
    let p := ShiftedSchurReferenceRootArguments.program N n q
    Run (1 : Matrix (Reg (q1NodalGreenInputWidth n+p.nodes+
        2*ShiftedSchurReferenceRootArguments.width q)) _ ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (q1NodalGreenInputWidth n) p.nodes
        (2*ShiftedSchurReferenceRootArguments.width q) x y)) =
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (q1NodalGreenInputWidth n) p.nodes
        (2*ShiftedSchurReferenceRootArguments.width q) x
        (booleanDAGOutput p.graph p.output x y)) :=
  ShiftedSchurReferenceRootArguments.basis N n q x y

#print axioms ShiftedSchurReferenceRootArguments.width_exact
#print axioms ShiftedSchurReferenceRootArguments.signed_literal_values
#print axioms ShiftedSchurReferenceRootArguments.actual_values
#print axioms ShiftedSchurReferenceRootArguments.nodes_le_bound
#print axioms ShiftedSchurReferenceRootArguments.bounded_resources
#print axioms ShiftedSchurReferenceRootArguments.resources
#print axioms ShiftedSchurReferenceRootArguments.basis
end QuantumAlgorithmResearch.RitzQuantumAccess.ReferenceRootArgumentsAudit

/- ReferenceRootMeanAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ReferenceRootMeanAudit
open Matrix
set_option autoImplicit false

example (N n q bits : ℕ) :
    let p := ShiftedSchurReferenceRootMean.program N n q bits
    (q1ComputedMeanFrame p)ᴴ *
      reflectionProgramMatrix (ShiftedSchurReferenceRootMean.steps N n q bits) *
      q1ComputedMeanFrame p =
      Matrix.diagonal (fun x : Reg (q1NodalGreenInputWidth n) =>
        (((booleanWordLSBValue bits
          (ShiftedSchurReferenceRootRun.result N n q bits x):ℝ)/(2:ℝ)^bits):ℂ)) :=
    by simpa only [ShiftedSchurReferenceRootMean.value, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat] using
      ShiftedSchurReferenceRootMean.corner N n q bits

example (N n q : ℕ) (x : Reg (q1NodalGreenInputWidth n)) :
    q1ComparisonValue 1
      (q1ComputedMeanWord (ShiftedSchurReferenceRootMean.program N n q 0) x) = 0 :=
  ShiftedSchurReferenceRootMean.zero_bits_mean N n q x

example (n t : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    let q := ShiftedSchurReferenceRootSource.precision n (2*t+8)
    let x := q1NodalGreenInput (2^n) k l (0,e)
    |q1ComparisonValue (t+2+1)
        (q1ComputedMeanWord
          (ShiftedSchurReferenceRootMean.program (2^n) (2^n).size q (t+2)) x)-
      ShiftedSchurReferenceRootPhysicalError.physicalMean n k l e| <
        (37/128:ℝ)/(2:ℝ)^t :=
  ShiftedSchurReferenceRootMean.actual_physical_error n t k l e hne

#print axioms ShiftedSchurReferenceRootMean.produced_word
#print axioms ShiftedSchurReferenceRootMean.threshold_value
#print axioms ShiftedSchurReferenceRootMean.comparison_value
#print axioms ShiftedSchurReferenceRootMean.zero_bits_mean
#print axioms ShiftedSchurReferenceRootMean.corner
#print axioms ShiftedSchurReferenceRootMean.frame_isometry
#print axioms ShiftedSchurReferenceRootMean.actual_physical_error
#print axioms ShiftedSchurReferenceRootMean.resources
end QuantumAlgorithmResearch.RitzQuantumAccess.ReferenceRootMeanAudit

/- ReferenceRootNormAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Audit.ReferenceRootNormAudit
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical Matrix.Norms.L2Operator
set_option autoImplicit false

example (n u : ℕ) (z : ValidLabel n) :
    0 ≤ ShiftedSchurReferenceRootAccess.actualValue n u z ∧
      ShiftedSchurReferenceRootAccess.actualValue n u z ≤ Real.sqrt 5 / 4 :=
  ShiftedSchurReferenceRootNorm.actual_value_bounds n u z

example (n u : ℕ) :
    ‖(ShiftedSchurReferenceRootAccess.accessFrame n u)ᴴ *
      reflectionProgramMatrix (ShiftedSchurReferenceRootAccess.steps n u) *
      ShiftedSchurReferenceRootAccess.accessFrame n u‖ ≤ Real.sqrt 5 / 4 :=
  ShiftedSchurReferenceRootNorm.corner_norm n u

example (n : ℕ) :
    ‖Matrix.diagonal (fun z : ValidLabel n =>
      ((Real.sqrt (q1ShiftedSchurScaledTau 1
          (q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) z.val.2.2 z.val.2.1)) /
        ShiftedSchurReferenceRootRatio.referenceSymbol 1 (q1PeriodicCos (2^n) z.val.1)
          (q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) z.val.2.2 z.val.2.1))) / 2 : ℝ) : ℂ))‖ ≤
        Real.sqrt 5 / 4 :=
  ShiftedSchurReferenceRootNorm.target_norm n

/-- The same actual successful corner has BOTH its gamma bound and the
original physical error estimate; no physical inwardness is assumed. -/
example (n u : ℕ) :
    ‖(ShiftedSchurReferenceRootAccess.accessFrame n u)ᴴ *
      reflectionProgramMatrix (ShiftedSchurReferenceRootAccess.steps n u) *
      ShiftedSchurReferenceRootAccess.accessFrame n u‖ ≤ Real.sqrt 5 / 4 ∧
    ‖(ShiftedSchurReferenceRootAccess.accessFrame n u)ᴴ *
      reflectionProgramMatrix (ShiftedSchurReferenceRootAccess.steps n u) *
      ShiftedSchurReferenceRootAccess.accessFrame n u-ShiftedSchurReferenceRootAccess.target n‖ ≤
      (37/128:ℝ)/(2:ℝ)^u :=
  ⟨ShiftedSchurReferenceRootNorm.corner_norm n u,ShiftedSchurReferenceRootAccess.error n u⟩

#print axioms ShiftedSchurReferenceRootNorm.proxy_mean_bounds
#print axioms ShiftedSchurReferenceRootNorm.physical_mean_bounds
#print axioms ShiftedSchurReferenceRootNorm.actual_value_bounds
#print axioms ShiftedSchurReferenceRootNorm.actual_norm
#print axioms ShiftedSchurReferenceRootNorm.target_norm
#print axioms ShiftedSchurReferenceRootNorm.corner_norm
end QuantumAlgorithmResearch.RitzQuantumAccess.Audit.ReferenceRootNormAudit

/- ReferenceRootNormalizerAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Audit.ReferenceRootNormalizerAudit
open Matrix
open scoped Classical
set_option autoImplicit false

example (n : ℕ) (v : ShiftedSchurOriginalEnergy.Transverse n) :
    Matrix.diagonal (fun k : Fin (2^n) =>
      (ShiftedSchurReferenceRootPhysicalError.physicalMean n k v.val.1 v.val.2 : ℂ)) =
    ((Real.sqrt (ShiftedSchurEnergyEmbedding.transverseTau n v.val.1 v.val.2)/2 : ℝ) : ℂ) •
      ShiftedSchurFourierFactor.normalizer (2^n)
        (ShiftedSchurEnergyEmbedding.endpointWeight n v.val.1 v.val.2)
        (ShiftedSchurEnergyEmbedding.edgeWeight n v.val.1 v.val.2) :=
  ShiftedSchurReferenceRootNormalizer.X_eq_scaled_D n v

example (n J : ℕ) (a b : ℚ) (v : ShiftedSchurOriginalEnergy.Transverse n) :
    ShiftedSchurOriginalEnergy.G n J a b v =
      (ShiftedSchurReferenceRootNormalizer.D n v)ᴴ * (QFTMatrix (2^n))ᴴ *
        q1PairedCellSchur (2^n) (fun c => (ShiftedSchurOriginalEnergy.cellMaterial n J a b c : ℂ))
          (ShiftedSchurEnergyEmbedding.transverseTau n v.val.1 v.val.2 : ℂ) *
        QFTMatrix (2^n) * ShiftedSchurReferenceRootNormalizer.D n v := rfl

theorem root_target_fibre (n : ℕ) (v : ShiftedSchurOriginalEnergy.Transverse n)
    (k l : Fin (2^n)) :
    ShiftedSchurReferenceRootNormalizer.X n v k l =
      ShiftedSchurReferenceRootAccess.target n
        (ShiftedSchurOriginalEnergy.labels n (v,k)) (ShiftedSchurOriginalEnergy.labels n (v,l)) := by
  by_cases h : k=l
  · subst l
    simp only [ShiftedSchurReferenceRootNormalizer.X,ShiftedSchurReferenceRootAccess.target,
      Matrix.diagonal_apply]
    rfl
  · have hn : ShiftedSchurOriginalEnergy.labels n (v,k) ≠
        ShiftedSchurOriginalEnergy.labels n (v,l) := by
      intro hkl
      exact h (congrArg Prod.snd ((ShiftedSchurOriginalEnergy.labels n).injective hkl))
    simp only [ShiftedSchurReferenceRootNormalizer.X,ShiftedSchurReferenceRootAccess.target,
      Matrix.diagonal_apply,ite_eq_right h,ite_eq_right hn]

example (n : ℕ) (v : ShiftedSchurOriginalEnergy.Transverse n) :
    ShiftedSchurReferenceRootNormalizer.A n v * ShiftedSchurReferenceRootNormalizer.D n v=1 ∧
      ShiftedSchurReferenceRootNormalizer.D n v * ShiftedSchurReferenceRootNormalizer.A n v=1 ∧
      (ShiftedSchurReferenceRootNormalizer.D n v)ᴴ=ShiftedSchurReferenceRootNormalizer.D n v :=
  ⟨ShiftedSchurReferenceRootNormalizer.A_mul_D n v,
    ShiftedSchurReferenceRootNormalizer.D_mul_A n v,ShiftedSchurReferenceRootNormalizer.D_adjoint n v⟩

#print axioms ShiftedSchurReferenceRootNormalizer.scaled_tau_eq
#print axioms ShiftedSchurReferenceRootNormalizer.symbol_eq_reference
#print axioms ShiftedSchurReferenceRootNormalizer.sref_pos
#print axioms ShiftedSchurReferenceRootNormalizer.D_adjoint
#print axioms ShiftedSchurReferenceRootNormalizer.A_mul_D
#print axioms ShiftedSchurReferenceRootNormalizer.D_mul_A
#print axioms ShiftedSchurReferenceRootNormalizer.physical_value
#print axioms ShiftedSchurReferenceRootNormalizer.X_eq_scaled_D
#print axioms root_target_fibre
end QuantumAlgorithmResearch.RitzQuantumAccess.Audit.ReferenceRootNormalizerAudit

/- ReferenceRootPhysicalAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.ReferenceRootPhysicalAudit
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurReferenceRootSource ShiftedSchurReferenceRootPhysicalError
set_option autoImplicit false

-- Original physical mean is written with true tau/sref, not proxy weights.
example (n t : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    |(booleanRootApprox (unsignedNumerator n (2*t+8) l e)
        (unsignedDenominator n (2*t+8) k l e) (t+2):ℝ)/(2:ℝ)^(t+2)-
      (Real.sqrt (q1ShiftedSchurScaledTau 1
          (q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l))/
        ShiftedSchurReferenceRootRatio.referenceSymbol 1 (q1PeriodicCos (2^n) k)
          (q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)))/2)| <
        (37/128:ℝ)/(2:ℝ)^t := actual_greedy_physical_error n t k l e hne

-- Legal k0/n0 fibre remains in the physical approximation domain.
example (t : ℕ) :
    |proxyMean 0 (2*t+8) 0 0 1-physicalMean 0 0 0 1| < (5/128:ℝ)/(2:ℝ)^t :=
  actual_proxy_mean_error_strict 0 t 0 0 1 (by decide)

#print axioms actual_ratio_error
#print axioms actual_proxy_mean_error
#print axioms actual_proxy_mean_error_strict
#print axioms actual_greedy_physical_error
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.ReferenceRootPhysicalAudit

/- ReferenceRootRatioAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.ReferenceRootRatioAudit
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurReferenceRootRatio
set_option autoImplicit false

example (R X Y : ℝ) (hR : 0 < R) (hX : -R ≤ X ∧ X ≤ R)
    (hY : -R ≤ Y ∧ Y < R) :
    Real.sqrt (q1ShiftedSchurScaledTau R Y/referenceSymbol R X Y)/2 =
      Real.sqrt ((3*R*(R-Y)*(4*R-Y))/
        (2*(2*q1ShiftedSchurEndpointNumerator R Y+
          q1ShiftedSchurDifferenceNumerator R X Y))) := reference_root_mean R X Y hR hX hY

-- The sharp bound is attained at longitudinal k0 and transverse Nyquist.
example (R : ℝ) (hR : 0 < R) : numerator R (-R)/denominator R R (-R) = 5/16 := by
  have hn : R ≠ 0 := hR.ne'
  unfold numerator denominator q1ShiftedSchurEndpointNumerator q1ShiftedSchurDifferenceNumerator
  field_simp [hn]
  ring

#print axioms denominator_pos
#print axioms ratio_bounds
#print axioms numerator_lt_denominator
#print axioms reference_symbol_readback
#print axioms tau_reference_ratio
#print axioms reference_root_mean
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.ReferenceRootRatioAudit

/- ReferenceRootRunAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ReferenceRootRunAudit
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

example (n t : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l≠0) :
    let q := ShiftedSchurReferenceRootSource.precision n (2*t+8)
    let x := q1NodalGreenInput (2^n) k l (0,e)
    |(booleanWordLSBValue (t+2)
        (ShiftedSchurReferenceRootRun.result (2^n) (2^n).size q (t+2) x):ℝ)/(2:ℝ)^(t+2)-
      Real.sqrt (q1ShiftedSchurScaledTau 1
        (q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l))/
        ShiftedSchurReferenceRootRatio.referenceSymbol 1 (q1PeriodicCos (2^n) k)
          (q1PeriodicCos (2*(2^n)) (q1AliasIndex (2^n) e l)))/2|<
      (37/128:ℝ)/(2:ℝ)^t :=
  ShiftedSchurReferenceRootRun.actual_physical_error n t k l e hne

example (N n q bits : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Reg (q1NodalGreenInputWidth n) × Reg bits)) :
    let p := ShiftedSchurReferenceRootRun.program N n q bits
    Run (1 : Matrix (Reg (q1NodalGreenInputWidth n+p.nodes+bits)) _ ℂ)
      (reflectionCompile (booleanDAGSteps p.graph p.output))
      (booleanDAGEmbed (q1NodalGreenInputWidth n) p.nodes bits psi) =
      ∑ xy, psi xy • Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (q1NodalGreenInputWidth n) p.nodes bits xy.1
        (fun j => xy.2 j ^^ ShiftedSchurReferenceRootRun.result N n q bits xy.1 j)) :=
  ShiftedSchurReferenceRootRun.coherent N n q bits psi

#print axioms ShiftedSchurReferenceRootRun.produced_word
#print axioms ShiftedSchurReferenceRootRun.actual_value
#print axioms ShiftedSchurReferenceRootRun.actual_proxy_error
#print axioms ShiftedSchurReferenceRootRun.actual_physical_error
#print axioms ShiftedSchurReferenceRootRun.nodes_le_bound
#print axioms ShiftedSchurReferenceRootRun.resources
#print axioms ShiftedSchurReferenceRootRun.basis
#print axioms ShiftedSchurReferenceRootRun.coherent
end QuantumAlgorithmResearch.RitzQuantumAccess.ReferenceRootRunAudit

/- ReferenceRootSourceAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Regression.ReferenceRootSourceAudit
open QuantumAlgorithmResearch.RitzQuantumAccess
open ShiftedSchurReferenceRootSource
set_option autoImplicit false

example (n Q : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    0 ≤ integerNumerator n Q l e ∧
      integerNumerator n Q l e < integerDenominator n Q k l e ∧
      0 < integerDenominator n Q k l e := actual_integer_guards n Q k l e hne

-- Finite n0/k0 is a valid nonzero transverse fibre, not an invalid dummy.
example (Q : ℕ) : 0 < unsignedDenominator 0 Q 0 0 1 :=
  (actual_unsigned_guards 0 Q 0 0 1 (by decide)).2.2.1

example (n Q bits : ℕ) (k l : Fin (2^n)) (e : Fin 2)
    (hne : q1AliasIndex (2^n) e l ≠ 0) :
    0 ≤ proxyMean n Q k l e-
      (booleanRootApprox (unsignedNumerator n Q l e) (unsignedDenominator n Q k l e) bits:ℝ)/
        (2:ℝ)^bits ∧
      proxyMean n Q k l e-
        (booleanRootApprox (unsignedNumerator n Q l e) (unsignedDenominator n Q k l e) bits:ℝ)/
          (2:ℝ)^bits < 1/(2:ℝ)^bits := actual_reference_root_error n Q bits k l e hne

#print axioms actual_source_ranges
#print axioms denominator_readback
#print axioms actual_integer_guards
#print axioms actual_unsigned_guards
#print axioms actual_proxy_mean_readback
#print axioms actual_reference_root_error
end QuantumAlgorithmResearch.RitzQuantumAccess.Regression.ReferenceRootSourceAudit

/- TransverseGuardAudit: independently restated interfaces and edge cases. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.TransverseGuardAudit
set_option autoImplicit false

example (n : ℕ) (k l : Fin (2^n)) (e : Fin 2) :
    ShiftedSchurTransverseNonzeroGuard.result (2^n).size
      (q1NodalGreenInput (2^n) k l (0,e)) = decide (q1AliasIndex (2^n) e l ≠ 0) :=
  ShiftedSchurTransverseNonzeroGuard.dyadic_literal_value n k l e

-- Nonzero longitudinal frequency must not select the positive-shift branch.
example : ShiftedSchurTransverseNonzeroGuard.result (2:ℕ).size
    (q1NodalGreenInput 2 1 0 (0,0)) = false := by
  rw [ShiftedSchurTransverseNonzeroGuard.literal_value 2 1 0 0]
  decide

-- The transverse alias bit must remain visible even at the smallest grid.
example : ShiftedSchurTransverseNonzeroGuard.result (1:ℕ).size
    (q1NodalGreenInput 1 0 0 (0,1)) = true := by
  rw [ShiftedSchurTransverseNonzeroGuard.literal_value 1 0 0 1]
  decide

#print axioms ShiftedSchurTransverseNonzeroGuard.zero_value
#print axioms ShiftedSchurTransverseNonzeroGuard.value
#print axioms ShiftedSchurTransverseNonzeroGuard.compact_value
#print axioms ShiftedSchurTransverseNonzeroGuard.literal_value
#print axioms ShiftedSchurTransverseNonzeroGuard.literal_k_independent
#print axioms ShiftedSchurTransverseNonzeroGuard.resources
#print axioms ShiftedSchurTransverseNonzeroGuard.basis
end QuantumAlgorithmResearch.RitzQuantumAccess.TransverseGuardAudit
