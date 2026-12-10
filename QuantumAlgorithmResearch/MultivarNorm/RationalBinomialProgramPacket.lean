module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialProgramPacketData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketRational
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarCircuit

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Saved finite records determine the entire original-query instruction list -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem scalar_gate (c : ℚ × ℚ) (N : ℕ) (hN : 0 < N) :
    binomialPacketScalarGate (binomialRationalPacket c N) = binomialScalarGate c N := by
  rw [binomialPacketScalarGate,binomial_rational_packet_decode c N hN]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binomialScalarGate,binomialScalarTable,rationalBinomialComplex]

private theorem rotation_gate (t : ℚ) (N : ℕ) (hN : 0 < N) :
    binomialPacketRotation (binomialRationalPacket (t,0) N) = binomialApproxRotation t N := by
  rw [binomialPacketRotation,binomial_rational_packet_decode (t,0) N hN]
  rfl

/-- The stored three scalar packets interpret to the previously constructed whole auxiliary gate. -/
theorem binomial_packet_numerical (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    binomialPacketNumericalGate (binomialProgramPacket t d u η) = binomialApproxNumericalGate t d u η := by
  have hN : 0 < binomialScalarPrecisionGrid η := by unfold binomialScalarPrecisionGrid; omega
  have hz : binomialScalarDilation 0 = (!![0,1; 1,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [binomialScalarDilation,binomialScalarResidual]
  simp only [binomialPacketNumericalGate,binomialProgramPacket,scalar_gate _ _ hN,
    rotation_gate _ _ hN,binomialApproxNumericalGate,binomialApproxSmall,
    binomialApproxPair,binomialApproxPlane,binomialApproxMiddle,hz]

private theorem grade_permutation (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) (s : Fin 2) :
    binomialPacketGrade (binomialProgramPacket t d u η) s = binomialGradePermutation t u s := by
  fin_cases s <;> rfl

private theorem grade_table (t : ℚ) (u : ℚ × ℚ) (s : Fin 2) :
    (binomialGradeGateRat t u s).map (fun q => (q : ℂ)) =
      Qatlib.Foundations.PureStateMath.permMatrix (binomialGradePermutation t u s) := by
  ext r c
  by_cases h : r = binomialGradePermutation t u s c <;>
    simp [binomialGradeGateRat,Qatlib.Foundations.PureStateMath.permMatrix,h]

private theorem packet_step (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) (s : Fin 2)
    (S : Type) [Fintype S] [DecidableEq S] :
    binomialPacketStep (S := S) (binomialProgramPacket t d u η) s =
      binomialEmittedStep (S := S) t u s := by
  simp only [binomialPacketStep,binomialEmittedStep,grade_permutation,grade_table]

/-- G84: the saved record is enough; no original coefficient or root oracle is consulted. -/
theorem binomial_program_packet (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    binomialPacketNumericalGate (binomialProgramPacket t d u η) = binomialApproxNumericalGate t d u η ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S],
      binomialPacketWord (S := S) (binomialProgramPacket t d u η) =
        binomialCoordinateWord (S := S) t (rationalBinomialComplex u) (binomialApproxNumericalGate t d u η) 1 := by
  refine ⟨binomial_packet_numerical t d u η,?_⟩
  intro S _ _
  rw [binomialPacketWord,binomial_packet_numerical,packet_step,packet_step]
  change binomialEmittedWord (S := S) t u (binomialApproxNumericalGate t d u η) 1 = _
  rw [binomial_emitted_word,binomial_coordinate_word]

/-- G85: a compact target record runs on every compatible original raw oracle. -/
theorem binomial_target_packet_circuit (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let p := binomialTargetPacket d z τ η
    let cs := binomialPacketWord (S := S) p.program
    let Q := (p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  dsimp only [binomialTargetPacket]
  rw [(binomial_program_packet _ _ _ _).2 S]
  exact rational_binomial_approximate_circuit d z τ η hτ hc hη S A U hU hs

end QuantumAlgorithmResearch.MultivarNorm
