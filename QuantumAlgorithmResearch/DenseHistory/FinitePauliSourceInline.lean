import QuantumAlgorithmResearch.DenseHistory.FinitePauliPortSource
import QuantumAlgorithmResearch.DenseHistory.TaylorPrefixLift
import QuantumAlgorithmResearch.DenseHistory.TaylorQueryPrefixLift
import QuantumAlgorithmResearch.DenseHistory.TaylorSourceSubstitution
import QuantumAlgorithmResearch.DenseHistory.TaylorFiniteEvolution
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QsvtCore.QueryLowerBound

/-!
Actual finite port-source substitution into the actual coherent repeated
Taylor word, including its appended OAA scratch. The finite source is first
renamed by the already proved prefix lift on the old physical wires. Every
forward query is then replaced by that entire actual word, and every backward
query by its literal finite inverse. No semantic source matrix is a constructor.

The final word has no source queries. Both directions pay the complete same
known source length, and the whole-space evaluate law supplies the actual port
matrix with spectator scratch. This file supplies no clean corner, Htilde,
Hamiltonian bias, normalization change, enclosure, or success certificate.

Every port argument is a genuine Fin K. These wrappers cover an available
fixed port; the K=0 known-only branch needs no port and is not wrapped here.
The existing Taylor SELECT contract expects port zero. Arbitrary-port evaluate
theorems below specify that port's matrix only; firstInstructions supplies the
actual first-port constructor for consumers using that original contract.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.FinitePauliSourceInline

open Matrix
open TaylorFiniteInstructions TaylorFrameReflection TaylorPrefixMasses
open PauliDyadicWeights
open scoped Classical Matrix.Norms.L2Operator

abbrev sourceAux {n : ℕ} (p : Packet n) := FinitePauliPortSource.sourceAux p
abbrev Extended {n : ℕ} (p : Packet n) (q K : ℕ) := Reg (extendedWidth q K (sourceAux p) n)

/-- Genuine old-prefix placement, with all appended scratch spectator.
The original fixed-port word already contains every internal preparation and
comparison gate; neither control nor inverse access is manufactured here. -/
def liftedSource {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K) :
    List (Instruction (extendedWidth q K (sourceAux p) n)) :=
  TaylorPrefixLift.prefixWord (scratchWidth q K (sourceAux p))
    (FinitePauliPortSource.instructions p kH q K port)

theorem liftedSource_legal {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K) :
    reflectionLegal ((liftedSource p kH q K port).map interpret) :=
  (TaylorPrefixLift.prefixWord_resources _ _
    (FinitePauliPortSource.instructions_legal p kH q K port)).1

theorem liftedSource_length {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K) :
    (liftedSource p kH q K port).length=(FinitePauliSourceWord.controlled p kH).length := by
  rw [liftedSource,TaylorPrefixLift.prefixWord_length,FinitePauliPortSource.instructions_length]

/-- The inverse is the literal inverse of the same actual prefix-placed word. -/
theorem liftedSource_adjoint {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K) :
    wordAdjoint (liftedSource p kH q K port)=
      TaylorPrefixLift.prefixWord (scratchWidth q K (sourceAux p))
        (wordAdjoint (FinitePauliPortSource.instructions p kH q K port)) :=
  (TaylorPrefixLift.prefixWord_adjoint _ _).symm

/-- Exact whole-space source interpretation, including arbitrary dirty new
scratch. The target is the same old controlled source tensor spectator I. -/
theorem liftedSource_matrix {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K) :
    TaylorSourceSubstitution.sourceMatrix (liftedSource p kH q K port)=
      TaylorCoherentOAA.source q K (sourceAux p) n
        (TaylorRoutedStage.portOracle q K (sourceAux p) n port (FinitePauliPortSource.body p kH)) := by
  unfold TaylorSourceSubstitution.sourceMatrix liftedSource
  rw [TaylorPrefixLift.prefixWord_matrix _ _ (FinitePauliPortSource.instructions_legal p kH q K port),
    FinitePauliPortSource.instructions_matrix]
  rfl

theorem liftedSource_adjoint_matrix {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K) :
    TaylorSourceSubstitution.sourceMatrix (wordAdjoint (liftedSource p kH q K port))=
      (TaylorCoherentOAA.source q K (sourceAux p) n
        (TaylorRoutedStage.portOracle q K (sourceAux p) n port (FinitePauliPortSource.body p kH)))ᴴ := by
  unfold TaylorSourceSubstitution.sourceMatrix
  rw [interpret_wordAdjoint,reflectionAdjoint_matrix _ (liftedSource_legal p kH q K port)]
  change (TaylorSourceSubstitution.sourceMatrix (liftedSource p kH q K port))ᴴ=_
  rw [liftedSource_matrix]

/-- The original fixed-port hsrc for the actual emitted known old source,
derived for port zero rather than supplied as a successful-source assumption. -/
theorem first_source_contract {n : ℕ} (p : Packet n) (kH q K : ℕ) (hK : 0<K) :
    ∀ hK' : 0<K,
      TaylorSourceSubstitution.sourceMatrix (FinitePauliPortSource.instructions p kH q K ⟨0,hK⟩)=
        TaylorRoutedStage.portOracle q K (sourceAux p) n ⟨0,hK'⟩ (FinitePauliPortSource.body p kH) := by
  intro hK'
  exact FinitePauliPortSource.instructions_matrix p kH q K ⟨0,hK⟩

/-- The finite substitution reads only the actual finite source and outer tags. -/
def inlineWord {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K)
    (word : List (TaylorQueryInstructions.Instruction (extendedWidth q K (sourceAux p) n))) :
    List (TaylorQueryInstructions.Instruction (extendedWidth q K (sourceAux p) n)) :=
  TaylorSourceSubstitution.substitute (liftedSource p kH q K port) word

theorem inlineWord_legal {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K)
    (word : List (TaylorQueryInstructions.Instruction (extendedWidth q K (sourceAux p) n)))
    (hw : TaylorQueryInstructions.Legal word) :
    TaylorQueryInstructions.Legal (inlineWord p kH q K port word) :=
  TaylorSourceSubstitution.substitute_legal _ (liftedSource_legal p kH q K port) word hw

/-- Actual chronological substitution compiles to the existing Frozen word,
including its reversed-adjoint replacement in the backward branch. -/
theorem compile_inlineWord {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K)
    (word : List (TaylorQueryInstructions.Instruction (extendedWidth q K (sourceAux p) n))) :
    TaylorQueryInstructions.compile (inlineWord p kH q K port word)=
      substituteAdjointCircuit
        (TaylorQueryInstructions.compile (TaylorSourceSubstitution.knownWord (liftedSource p kH q K port)))
        (TaylorQueryInstructions.compile word) :=
  TaylorSourceSubstitution.compile_substitute _ (liftedSource_legal p kH q K port) word

theorem inlineWord_evaluate {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K)
    (word : List (TaylorQueryInstructions.Instruction (extendedWidth q K (sourceAux p) n)))
    (O : Matrix (Extended p q K) (Extended p q K) ℂ) :
    evaluate O (TaylorQueryInstructions.compile (inlineWord p kH q K port word))=
      evaluate (TaylorCoherentOAA.source q K (sourceAux p) n
        (TaylorRoutedStage.portOracle q K (sourceAux p) n port (FinitePauliPortSource.body p kH)))
        (TaylorQueryInstructions.compile word) := by
  rw [inlineWord,TaylorSourceSubstitution.evaluate_substitute _ (liftedSource_legal p kH q K port),
    liftedSource_matrix]

theorem inlineWord_raw_counts {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K)
    (word : List (TaylorQueryInstructions.Instruction (extendedWidth q K (sourceAux p) n))) :
    TaylorQueryInstructions.forwardCount (inlineWord p kH q K port word)=0 ∧
      TaylorQueryInstructions.backwardCount (inlineWord p kH q K port word)=0 ∧
      TaylorQueryInstructions.gateCount (inlineWord p kH q K port word)=
        TaylorQueryInstructions.gateCount word+
          (TaylorQueryInstructions.forwardCount word+TaylorQueryInstructions.backwardCount word)*
            (FinitePauliSourceWord.controlled p kH).length := by
  have h := TaylorSourceSubstitution.substitute_counts (liftedSource p kH q K port) word
  simpa only [inlineWord,liftedSource_length] using h

theorem inlineWord_resources {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K)
    (word : List (TaylorQueryInstructions.Instruction (extendedWidth q K (sourceAux p) n))) :
    adjointQueryCount (TaylorQueryInstructions.compile (inlineWord p kH q K port word))=0 ∧
      adjointGateCount (TaylorQueryInstructions.compile (inlineWord p kH q K port word))=
        adjointGateCount (TaylorQueryInstructions.compile word)+
          adjointQueryCount (TaylorQueryInstructions.compile word)*
            (FinitePauliSourceWord.controlled p kH).length := by
  have h := TaylorSourceSubstitution.compiled_resources (liftedSource p kH q K port) word
  simpa only [inlineWord,liftedSource_length] using h

theorem inlineWord_unitary {n : ℕ} (p : Packet n) (kH q K : ℕ) (port : Fin K)
    (word : List (TaylorQueryInstructions.Instruction (extendedWidth q K (sourceAux p) n)))
    (hw : TaylorQueryInstructions.Legal word)
    (O : Matrix (Extended p q K) (Extended p q K) ℂ) :
    evaluate O (TaylorQueryInstructions.compile (inlineWord p kH q K port word)) ∈
      Matrix.unitaryGroup (Extended p q K) ℂ :=
  TaylorSourceSubstitution.expanded_unitary _ (liftedSource_legal p kH q K port) word hw O

/-- The actual repeated coherent Taylor word with the complete actual Pauli
port body expanded at every forward and backward query. -/
def instructions {n : ℕ} (p : Packet n) (kH : ℕ) (weights : List ℕ) (k K r : ℕ)
    (τ : ℚ) (seed : Reg (sourceAux p)) (port : Fin K) :
    List (TaylorQueryInstructions.Instruction (extendedWidth (width weights) K (sourceAux p) n)) :=
  inlineWord p kH (width weights) K port
    (TaylorCoherentRepeat.instructions weights k K (sourceAux p) n r τ seed)

/-- First-port actual constructor for the existing Taylor source contract. -/
def firstInstructions {n : ℕ} (p : Packet n) (kH : ℕ) (weights : List ℕ) (k K r : ℕ)
    (τ : ℚ) (seed : Reg (sourceAux p)) (hK : 0<K) :
    List (TaylorQueryInstructions.Instruction (extendedWidth (width weights) K (sourceAux p) n)) :=
  instructions p kH weights k K r τ seed ⟨0,hK⟩

theorem instructions_legal {n : ℕ} (p : Packet n) (kH : ℕ) (weights : List ℕ) (k K r : ℕ)
    (τ : ℚ) (seed : Reg (sourceAux p)) (port : Fin K) :
    TaylorQueryInstructions.Legal (instructions p kH weights k K r τ seed port) :=
  inlineWord_legal _ _ _ _ _ _ (TaylorCoherentRepeat.instructions_legal _ _ _ _ _ _ _ _)

theorem instructions_evaluate {n : ℕ} (p : Packet n) (kH : ℕ) (weights : List ℕ) (k K r : ℕ)
    (τ : ℚ) (seed : Reg (sourceAux p)) (port : Fin K)
    (O : Matrix (Extended p (width weights) K) (Extended p (width weights) K) ℂ) :
    evaluate O (TaylorQueryInstructions.compile (instructions p kH weights k K r τ seed port))=
      evaluate (TaylorCoherentOAA.source (width weights) K (sourceAux p) n
        (TaylorRoutedStage.portOracle (width weights) K (sourceAux p) n port (FinitePauliPortSource.body p kH)))
        (TaylorQueryInstructions.compile
          (TaylorCoherentRepeat.instructions weights k K (sourceAux p) n r τ seed)) :=
  inlineWord_evaluate p kH (width weights) K port _ O

/-- Every real source occurrence is paid, including all backwards. The old
known count includes the actual OAA reflections and global-minus words. -/
theorem instructions_resources {n : ℕ} (p : Packet n) (kH : ℕ) (weights : List ℕ) (k K r : ℕ)
    (τ : ℚ) (seed : Reg (sourceAux p)) (port : Fin K) :
    adjointQueryCount (TaylorQueryInstructions.compile (instructions p kH weights k K r τ seed port))=0 ∧
      adjointGateCount (TaylorQueryInstructions.compile (instructions p kH weights k K r τ seed port))=
        adjointGateCount (TaylorQueryInstructions.compile
          (TaylorCoherentRepeat.instructions weights k K (sourceAux p) n r τ seed))+
          (3*r*K)*(FinitePauliSourceWord.controlled p kH).length := by
  have h := inlineWord_resources p kH (width weights) K port
    (TaylorCoherentRepeat.instructions weights k K (sourceAux p) n r τ seed)
  rw [(TaylorCoherentRepeat.compiled_counts weights k K (sourceAux p) n r τ seed).1] at h
  exact h

/-- Finite total-time/precision data select the same actual repeated outer
word. Passing the finite check and identifying its target remain separate
consumer obligations; this constructor does not read H or alpha. -/
def evolutionInstructions {n : ℕ} (p : Packet n) (kH : ℕ) (L U T : ℚ) (s r : ℕ)
    (seed : Reg (sourceAux p))
    (port : Fin (TaylorFinitePrecision.truncation (TaylorFiniteEvolution.jointPrecision s r))) :
    List (TaylorQueryInstructions.Instruction
      (extendedWidth (width (TaylorFiniteEvolution.table L U T s r))
        (TaylorFinitePrecision.truncation (TaylorFiniteEvolution.jointPrecision s r)) (sourceAux p) n)) :=
  inlineWord p kH (width (TaylorFiniteEvolution.table L U T s r))
    (TaylorFinitePrecision.truncation (TaylorFiniteEvolution.jointPrecision s r)) port
    (TaylorFiniteEvolution.instructions L U T s r (sourceAux p) n seed)

theorem evolutionInstructions_legal {n : ℕ} (p : Packet n) (kH : ℕ) (L U T : ℚ) (s r : ℕ)
    (seed : Reg (sourceAux p))
    (port : Fin (TaylorFinitePrecision.truncation (TaylorFiniteEvolution.jointPrecision s r))) :
    TaylorQueryInstructions.Legal (evolutionInstructions p kH L U T s r seed port) :=
  inlineWord_legal _ _ _ _ _ _ (TaylorFiniteEvolution.instructions_legal _ _ _ _ _ _ _ _)

theorem evolutionInstructions_evaluate {n : ℕ} (p : Packet n) (kH : ℕ) (L U T : ℚ) (s r : ℕ)
    (seed : Reg (sourceAux p))
    (port : Fin (TaylorFinitePrecision.truncation (TaylorFiniteEvolution.jointPrecision s r)))
    (O : Matrix
      (Extended p (width (TaylorFiniteEvolution.table L U T s r))
        (TaylorFinitePrecision.truncation (TaylorFiniteEvolution.jointPrecision s r)))
      (Extended p (width (TaylorFiniteEvolution.table L U T s r))
        (TaylorFinitePrecision.truncation (TaylorFiniteEvolution.jointPrecision s r))) ℂ) :
    evaluate O (TaylorQueryInstructions.compile (evolutionInstructions p kH L U T s r seed port))=
      evaluate (TaylorCoherentOAA.source (width (TaylorFiniteEvolution.table L U T s r))
        (TaylorFinitePrecision.truncation (TaylorFiniteEvolution.jointPrecision s r)) (sourceAux p) n
        (TaylorRoutedStage.portOracle (width (TaylorFiniteEvolution.table L U T s r))
          (TaylorFinitePrecision.truncation (TaylorFiniteEvolution.jointPrecision s r))
          (sourceAux p) n port (FinitePauliPortSource.body p kH)))
        (TaylorQueryInstructions.compile (TaylorFiniteEvolution.instructions L U T s r (sourceAux p) n seed)) :=
  inlineWord_evaluate p kH _ _ port _ O

theorem evolutionInstructions_resources {n : ℕ} (p : Packet n) (kH : ℕ) (L U T : ℚ) (s r : ℕ)
    (seed : Reg (sourceAux p))
    (port : Fin (TaylorFinitePrecision.truncation (TaylorFiniteEvolution.jointPrecision s r))) :
    adjointQueryCount (TaylorQueryInstructions.compile (evolutionInstructions p kH L U T s r seed port))=0 ∧
      adjointGateCount (TaylorQueryInstructions.compile (evolutionInstructions p kH L U T s r seed port))=
        adjointGateCount (TaylorQueryInstructions.compile
          (TaylorFiniteEvolution.instructions L U T s r (sourceAux p) n seed))+
          (3*r*TaylorFinitePrecision.truncation (TaylorFiniteEvolution.jointPrecision s r))*
            (FinitePauliSourceWord.controlled p kH).length := by
  have h := inlineWord_resources p kH _ _ port
    (TaylorFiniteEvolution.instructions L U T s r (sourceAux p) n seed)
  rw [(TaylorFiniteEvolution.compiled_resources L U T s r (sourceAux p) n seed).1] at h
  exact h

end QuantumAlgorithmResearch.DenseHistory.FinitePauliSourceInline
