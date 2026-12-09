import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeCanonicalNative
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeSourceFamily

/-! Positive-time local certificates for original onsite/pair sources yield
the same local certificates at every rational time through the actual native
canonical dispatcher. Global correctness is not part of the input contract. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def canonicalNativeOneFamily {V : Type}
    (positiveOne : V → ℚ → ℚ → List (SelectedNativeInstruction (Fin 2))) (ε : ℚ) :
    V → ℚ → List (SelectedNativeInstruction (Fin 2)) :=
  fun x q => canonicalSelectedNativeWord (positiveOne x) q ε

def canonicalNativePairFamily {V : Type}
    (positivePair : V × V → ℚ → ℚ → List (SelectedNativeInstruction (Fin 3))) (ε : ℚ) :
    V × V → ℚ → List (SelectedNativeInstruction (Fin 3)) :=
  fun e q => canonicalSelectedNativeWord (positivePair e) q ε

def PositiveNativeSourceContract {V : Type}
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (positiveOne : V → ℚ → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (positivePair : V × V → ℚ → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (lab : PhysicalLabel V) (ε : ℚ) : Prop :=
  ∀ q : ℚ, 0<q → NativeLocalSourceCertificate A B
    (fun x q => positiveOne x q ε) (fun e q => positivePair e q ε) lab q (ε : ℝ)

def NativeSourceHermitian {V : Type}
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : PhysicalLabel V → Prop
  | .inl x => (A x).IsHermitian
  | .inr e => (B e).IsHermitian

/-- Exact basis transport of the original source exponential, preserving its
complete complex matrix, before any helper lift is introduced. -/
theorem nativeSource_relabel_exp_time {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (X : Matrix I I ℂ) (s : ℝ) :
    relabelGate e (NormedSpace.exp (s • X))=
      NormedSpace.exp (s • relabelGate e X) := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h := NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ e)
    (Matrix.reindexAlgEquiv ℂ ℂ e).toLinearMap.continuous_of_finiteDimensional (s • X)
  exact h

private theorem positiveNative_relabel_skew {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (H : Matrix I I ℂ) (hH : H.IsHermitian) :
    (relabelGate e ((-Complex.I) • H))ᴴ= -(relabelGate e ((-Complex.I) • H)) := by
  have hs : (((-Complex.I) • H))ᴴ= -((-Complex.I) • H) := by
    simp [Matrix.conjTranspose_smul,hH.eq]
  change relabelGate e (((-Complex.I) • H))ᴴ= -(relabelGate e ((-Complex.I) • H))
  rw [hs]
  rfl

/-- Only the requested original source is required Hermitian. Local line
nearestness and full lifted-matrix accuracy are derived for the actual
canonical word at zero, negative, and positive rational request times. -/
theorem canonicalNativeSourceCertificate {V : Type}
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (positiveOne : V → ℚ → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (positivePair : V × V → ℚ → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (lab : PhysicalLabel V) (hHerm : NativeSourceHermitian A B lab)
    (ε : ℚ) (hε : 0≤(ε : ℝ))
    (hpositive : PositiveNativeSourceContract A B positiveOne positivePair lab ε) (q : ℚ) :
    NativeLocalSourceCertificate A B (canonicalNativeOneFamily positiveOne ε)
      (canonicalNativePairFamily positivePair ε) lab q (ε : ℝ) := by
  cases lab with
  | inl x =>
    change (∀ g ∈ canonicalSelectedNativeWord (positiveOne x) q ε,
      selectedNativeLineNearest g) ∧ _
    constructor
    · exact canonicalSelectedNativeWord_nearest (positiveOne x) q ε
        (fun a ha => (hpositive a ha).1)
    · have hh := canonicalSelectedNativeWord_error (n := 1) (positiveOne x)
        (relabelGate onsiteConfigEquiv ((-Complex.I) • A x))
        (positiveNative_relabel_skew onsiteConfigEquiv (A x) hHerm) q ε hε
        (fun a ha => by
          simpa only [← nativeSource_relabel_exp_time] using (hpositive a ha).2)
      simpa only [canonicalNativeOneFamily,← nativeSource_relabel_exp_time] using hh
  | inr e =>
    change (∀ g ∈ canonicalSelectedNativeWord (positivePair e) q ε,
      selectedNativeLineNearest g) ∧ _
    constructor
    · exact canonicalSelectedNativeWord_nearest (positivePair e) q ε
        (fun a ha => (hpositive a ha).1)
    · have hh := canonicalSelectedNativeWord_error (n := 2) (positivePair e)
        (relabelGate pairConfigEquiv ((-Complex.I) • B e))
        (positiveNative_relabel_skew pairConfigEquiv (B e) hHerm) q ε hε
        (fun a ha => by
          simpa only [← nativeSource_relabel_exp_time] using (hpositive a ha).2)
      simpa only [canonicalNativePairFamily,← nativeSource_relabel_exp_time] using hh

#print axioms canonicalNativeOneFamily
#print axioms canonicalNativePairFamily
#print axioms PositiveNativeSourceContract
#print axioms NativeSourceHermitian
#print axioms nativeSource_relabel_exp_time
#print axioms canonicalNativeSourceCertificate
end TrotterLongRangeResearch
