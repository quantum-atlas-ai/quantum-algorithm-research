import QuantumAlgorithmResearch.DenseHistory.TaylorSelectStage
import QuantumAlgorithmResearch.DenseHistory.TaylorBankCoordinates
import QuantumAlgorithmResearch.DenseHistory.TaylorControlledFresh
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! The actual finite stage evaluates to a routed controlled operation.
The only oracle interpretation in this file is an explicit fixed-port
controlled-source contract. It is not manufactured from uncontrolled access.
The finite word and its literal inverse routing remain charged lists. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorRoutedStage

open Matrix
open TaylorFiniteInstructions TaylorSelectStage TaylorBankCoordinates TaylorControlledFresh

def prefixFlag (q : ℕ) : Fin (bankOffset q) :=
  ⟨q+(20*q+10), by dsimp [bankOffset, compareWidth]; omega⟩

/-- Semantic matrix required of the original supplied fixed-port controlled call. -/
noncomputable def portOracle (q K a n : ℕ) (p : Fin K)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) :
    Matrix (Reg (TaylorSelectStage.wireCount q K a n))
      (Reg (TaylorSelectStage.wireCount q K a n)) ℂ :=
  relabelGate (fullReadEquiv (bankOffset q) K a n).symm
    (prefixOracle (fun s : Reg (bankOffset q) => s (prefixFlag q)) p V)

noncomputable def compareMatrix (q K a n : ℕ) (j : Fin K) :=
  reflectionProgramMatrix ((compareInstructions q K a n j).map interpret)

theorem portOracle_unitary (q K a n : ℕ) (p : Fin K)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Reg a × Reg n) ℂ) :
    portOracle q K a n p V ∈ Matrix.unitaryGroup (Reg (TaylorSelectStage.wireCount q K a n)) ℂ :=
  relabelGate_mem_unitary (prefixOracle_unitary _ p V hV) _

noncomputable def phaseMatrix (q K a n : ℕ) (τ : ℚ) :=
  reflectionProgramMatrix ((phaseInstructions q K a n τ).map interpret)

noncomputable def routeMatrix (q K a n : ℕ) (p j : Fin K) :
    Matrix (Reg (TaylorSelectStage.wireCount q K a n))
      (Reg (TaylorSelectStage.wireCount q K a n)) ℂ :=
  wordMatrix (bankOffset q) K a n p j

theorem actual_routing (q K a n : ℕ) (p j : Fin K)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ) :
    (routeMatrix q K a n p j)ᴴ * portOracle q K a n p V *
      routeMatrix q K a n p j = portOracle q K a n j V := by
  have ha : (routeMatrix q K a n p j)ᴴ = routeMatrix q K a n p j :=
    wordMatrix_adjoint (bankOffset q) K a n p j
  rw [ha]
  have hs : routeMatrix q K a n p j =
      relabelGate (fullReadEquiv (bankOffset q) K a n).symm
        (prefixSwap (P := Reg (bankOffset q)) (B := Reg a) (I := Reg n) p j) := by
    rw [routeMatrix, wordMatrix_eq_relabel, prefixSwap, parallelOracle_eq_kronecker]
    rfl
  rw [hs]
  simp only [portOracle, ← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul, prefixSwap_oracle]

/-- Exact evaluation of the emitted word, before choosing a supplied oracle. -/
theorem evaluate_factorization (q K a n : ℕ) (p j : Fin K) (τ : ℚ)
    (Q : Matrix (Reg (TaylorSelectStage.wireCount q K a n))
      (Reg (TaylorSelectStage.wireCount q K a n)) ℂ) :
    evaluate Q (TaylorQueryInstructions.compile (instructions q K a n p j τ)) =
      (compareMatrix q K a n j)ᴴ * phaseMatrix q K a n τ *
      ((routeMatrix q K a n p j)ᴴ * Q *
        routeMatrix q K a n p j) * compareMatrix q K a n j := by
  simp only [instructions, knownWord, TaylorQueryInstructions.evaluate_compile_append,
    TaylorQueryInstructions.evaluate_known]
  simp only [TaylorQueryInstructions.compile, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.map_cons, List.map_nil, TaylorQueryInstructions.interpret,
    evaluate, instructionMatrix, Matrix.mul_one]
  rw [interpret_wordAdjoint, reflectionAdjoint_matrix _ (compareInstructions_legal q K a n j),
    interpret_wordAdjoint, reflectionAdjoint_matrix _ (routeInstructions_legal q K a n p j)]
  simp only [compareMatrix, phaseMatrix, routeMatrix, wordMatrix, routeInstructions, Matrix.mul_assoc]

/-- Only the original fixed-port source equality is supplied; routing and all
known instruction effects are derived from the actual finite word. -/
theorem evaluate_supplied_port (q K a n : ℕ) (p j : Fin K) (τ : ℚ)
    (V : Matrix (Reg a × Reg n) (Reg a × Reg n) ℂ)
    (Q : Matrix (Reg (TaylorSelectStage.wireCount q K a n))
      (Reg (TaylorSelectStage.wireCount q K a n)) ℂ)
    (hQ : Q = portOracle q K a n p V) :
    evaluate Q (TaylorQueryInstructions.compile (instructions q K a n p j τ)) =
      (compareMatrix q K a n j)ᴴ * phaseMatrix q K a n τ *
        portOracle q K a n j V * compareMatrix q K a n j := by
  rw [evaluate_factorization, hQ, actual_routing]

end QuantumAlgorithmResearch.DenseHistory.TaylorRoutedStage
