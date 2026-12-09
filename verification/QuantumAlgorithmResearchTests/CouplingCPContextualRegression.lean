import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualImplementation
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Complete independent consumers of the frozen SAME contextual prototype.
No research-contract import or conclusion-as-premise substitutes for any type.
The last example joins actual syntax fees, actual tagged non-grandness and
all-complex/reference source accuracy in one physical consumer.
-/
set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Matrix.Norms.L2Operator

namespace CouplingPrefixRegression
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord

example :
    (∀ site : Bool,
      actualPrefix site ∈ Matrix.unitaryGroup (Reg 11) ℂ ∧
      idealPrefix site ∈ Matrix.unitaryGroup (Reg 11) ℂ ∧
      ‖actualPrefix site - idealPrefix site‖ ≤ (1 / 256 : ℝ)) ∧
    (∀ (site : Bool) (r : ℕ)
        (X : Matrix (Fin 2048 × Fin r) (Fin 2048 × Fin r) ℂ),
      let U : Operator 2048 := relabelGate (bitVecEquiv 11) (actualPrefix site)
      let V : Operator 2048 := relabelGate (bitVecEquiv 11) (idealPrefix site)
      Matrix.traceNorm
        (TensorGate U (1 : Operator r) * X * (TensorGate U (1 : Operator r)).conjTranspose -
         TensorGate V (1 : Operator r) * X * (TensorGate V (1 : Operator r)).conjTranspose) / 2 ≤
        (1 / 256 : ℝ) * Matrix.traceNorm X) :=
  prefix_endpoint

example :
    (∀ (n : ℕ) (a b t : Fin n), a ≠ b → a ≠ t → b ≠ t →
      finiteWordLegal n (toffoliCode a.val b.val t.val) = true ∧
      (toffoliCode a.val b.val t.val).length = 15 ∧
      ∀ x : Reg n,
        Run 1 (finiteCodeCircuit n (toffoliCode a.val b.val t.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
          Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ (x a && x b)))) ∧
    (∀ (n : ℕ) (c t : Fin n), c ≠ t →
      finiteWordLegal n (controlledHCode c.val t.val) = true ∧
      (controlledHCode c.val t.val).length = 17 ∧
      ∀ x : Reg n,
        Run 1 (finiteCodeCircuit n (controlledHCode c.val t.val)) (Qatlib.Foundations.PureStateMath.Ket x) =
          if x c then ∑ b : Bool, Hadamard b (x t) • Qatlib.Foundations.PureStateMath.Ket (Function.update x t b)
          else Qatlib.Foundations.PureStateMath.Ket x) :=
  scaffold_endpoint
end CouplingPrefixRegression

namespace CouplingSourceRegression
open QuantumAlgorithmResearch.CouplingCPCharacterization.GibbsEdge


example :
    (∀ x : State, 0 < stationary x) ∧
    (∑ x : State, stationary x) = 1 ∧
    (∀ site : Bool,
      (∀ x : State, ∑ a : State, kernel site a x = 1) ∧
      (∀ a : State, ∑ x : State, kernel site a x * stationary x = stationary a) ∧
      IsLegal site) ∧
    (∀ (site : Bool) (A : Operator 5), weightedLift site A = sourceLift site A) ∧
    (∀ site : Bool,
      KrausForm (sourceMap site) (kraus site) ∧
      KrausComplete (kraus site) ∧
      CompletelyPositive (sourceMap site) ∧ TracePreserving (sourceMap site)) ∧
    (sourceLift false (matrixUnit 0 3) 0 3 = (1 / 2 : ℂ) ∧
      sourceLift false (matrixUnit 0 3) 1 3 = (Real.sqrt 2 : ℂ) / 4) :=
  source_endpoint
end CouplingSourceRegression

namespace CouplingGrandRegression
open QuantumAlgorithmResearch.CouplingCPCharacterization
open GrandObstruction

example :
    (∀ (I : Type) (C : I → I → I → I → ℝ) (a b x y z : I),
      a ≠ b → HasGrand C → 0 ≤ cut C a b x y z) ∧
    (∀ site : Bool, ¬ HasGrand (GibbsEdge.coupling site)) ∧
    ¬ HasGrand ContextualSource.taggedCoupling :=
  grand_endpoint
end CouplingGrandRegression

namespace CouplingContextualRegression
open QuantumAlgorithmResearch.CouplingCPCharacterization
open FixedWord ContextualSource

-- Every raw physical input, including padding and arbitrary workspace content.
example :
    ∀ (r : ℕ) (X : Matrix (Fin 2048 × Fin r) (Fin 2048 × Fin r) ℂ),
      Matrix.traceNorm
        (withReference (programMap contextualProgram) r X -
         withReference (programMap idealProgram) r X) / 2 ≤
        (1 / 64 : ℝ) * Matrix.traceNorm X :=
  program_error_endpoint

-- All four frozen obligations: embedding, clean columns, source identity, actual error.
example :
    embedding.conjTranspose * embedding = 1 ∧
    (∀ (site : Bool) (a : GibbsEdge.State),
      ApplyGate (idealPrefix site) (Qatlib.Foundations.PureStateMath.Ket (encode a site 0)) =
        ∑ x : GibbsEdge.State, ∑ env : Fin 4, ∑ label : Bool,
          (GibbsEdge.kraus site env x a / (Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (encode x label env)) ∧
    (∀ A : Matrix Logical Logical ℂ,
      programMap idealProgram (embed A) = embed (taggedWeightedLift A)) ∧
    (∀ (r : ℕ) (X : Matrix (Logical × Fin r) (Logical × Fin r) ℂ),
      Matrix.traceNorm
        (withReference (programMap contextualProgram) r (embedReference r X) -
         embedReference r (withReference taggedWeightedLift r X)) / 2 ≤
        (1 / 64 : ℝ) * Matrix.traceNorm X) :=
  contextual_endpoint

example :
    observedWellFormed contextualProgram ∧
    (∀ (ψ : Qatlib.Foundations.PureStateMath.QState (Reg 11)) (t : BranchTrace (Reg 11)),
      t ∈ observedTraces 1 contextualProgram ψ →
        t.queries = 0 ∧ t.gates ≤ 978 ∧ t.measurements = 3) ∧
    ¬ GrandObstruction.HasGrand taggedCoupling ∧
    (∀ (r : ℕ) (X : Matrix (Logical × Fin r) (Logical × Fin r) ℂ),
      Matrix.traceNorm
        (withReference (programMap contextualProgram) r (embedReference r X) -
         embedReference r (withReference taggedWeightedLift r X)) / 2 ≤
        (1 / 64 : ℝ) * Matrix.traceNorm X) :=
  finite_contextual_step

-- Rectangular embedding cannot silently lose raw/reference trace-norm mass.
example (r : ℕ) (X : Matrix (Logical × Fin r) (Logical × Fin r) ℂ) :
    Matrix.traceNorm (embedReference r X) = Matrix.traceNorm X :=
  embedReference_traceNorm r X
end CouplingContextualRegression

#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord.prefix_endpoint
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord.scaffold_endpoint
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.GibbsEdge.source_endpoint
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.GrandObstruction.grand_endpoint
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource.program_error_endpoint
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource.contextual_endpoint
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource.finite_contextual_step
