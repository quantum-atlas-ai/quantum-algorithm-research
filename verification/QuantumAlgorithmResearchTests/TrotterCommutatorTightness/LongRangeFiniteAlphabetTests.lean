import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeFiniteAlphabetBoundary
open Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.UniformBqp.FiniteGateWord Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

/-! A legal norm-bounded traceful physical input rejects an arbitrarily
accurate fixed-alphabet local backend without assuming its error as input. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterLongRangeFiniteAlphabetTests
open Matrix TrotterLongRangeResearch
open scoped Classical Matrix.Norms.L2Operator

theorem traceful_valid_input :
    finiteAlphabetHamiltonian.IsHermitian ∧ ‖finiteAlphabetHamiltonian‖ ≤ 1 ∧
      Matrix.trace finiteAlphabetHamiltonian ≠ 0 := by
  refine ⟨finiteAlphabetHamiltonian_isHermitian,finiteAlphabetHamiltonian_norm_le_one,?_⟩
  have hpos := finiteAlphabetAngle_bounds.1
  simp only [finiteAlphabetHamiltonian,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin]
  exact smul_ne_zero (neg_ne_zero.mpr (ne_of_gt hpos)) (by norm_num)

theorem literal_backend_rejection
    (codes : ℚ → List FiniteGateCode)
    (hlegal : ∀ q : ℚ, 0 < q → finiteWordLegal 1 (codes q)=true)
    (B : Fin 1 × Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (pair : Fin 1 × Fin 1 → ℚ → List (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) :
    finiteAlphabetHamiltonian.IsHermitian ∧ ‖finiteAlphabetHamiltonian‖ ≤ 1 ∧
    Matrix.trace finiteAlphabetHamiltonian ≠ 0 ∧
    ¬ PhysicalProviderContract (fun _ : Fin 1 => finiteAlphabetHamiltonian) B
      (fun _ : Fin 1 => fun q => finiteAlphabetLocalWord (codes q)) pair (.inl 0) (1/64) :=
  ⟨traceful_valid_input.1,traceful_valid_input.2.1,traceful_valid_input.2.2,
    finiteAlphabet_no_physicalProviderContract codes hlegal B pair (1/64) (by norm_num)⟩

#print axioms traceful_valid_input
#print axioms literal_backend_rejection
end TrotterLongRangeFiniteAlphabetTests
