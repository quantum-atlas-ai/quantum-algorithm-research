module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialFloorDivision
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialRegisterProgram

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Six Boolean-divided floor inputs in the actual target generator

The division and root bills are kept separate. The unchanged root bound does not
bound the added floor divisions, rational preprocessing or the entire machine runtime.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

private theorem down_spec (q : ℚ) (N : ℕ) :
    (binomialSqrtDownDivided q N).1 = (binomialSqrtDownRegisters q N).1 ∧
    (binomialSqrtDownDivided q N).2.2 = (binomialSqrtDownRegisters q N).2 := by
  have h := (binomial_rat_floor_divided (q*(N : ℚ)^2)).1
  constructor <;> simp only [binomialSqrtDownDivided,binomialSqrtDownRegisters,h]

private theorem upper_spec (c : ℚ × ℚ) (ε : ℚ) :
    (binomialComplexUpperDivided c ε).1 = (binomialComplexUpperRegisters c ε).1 ∧
    (binomialComplexUpperDivided c ε).2.2 = (binomialComplexUpperRegisters c ε).2 := by
  have h := down_spec (rationalBinomialComplexSquare c/rationalBinomialComplexSize c^2)
    (rationalBinomialGrid ε)
  constructor <;> simp only [binomialComplexUpperDivided,binomialComplexUpperRegisters,h.1,h.2]

private theorem integer_spec (A B : ℤ) (D N : ℕ) :
    (binomialIntegerPacketDivided A B D N).1 = (binomialIntegerPacketRegisters A B D N).1 ∧
    (binomialIntegerPacketDivided A B D N).2.2 = (binomialIntegerPacketRegisters A B D N).2 := by
  have h := (binomial_rat_floor_divided
    ((1-rationalBinomialComplexSquare (binomialCommonInput A B D))*(N : ℚ)^2)).1
  constructor <;> simp only [binomialIntegerPacketDivided,binomialIntegerPacketRegisters,
    binomialFloorRootDivided,h]

private theorem rational_spec (c : ℚ × ℚ) (N : ℕ) :
    (binomialRationalPacketDivided c N).1 = (binomialRationalPacketRegisters c N).1 ∧
    (binomialRationalPacketDivided c N).2.2 = (binomialRationalPacketRegisters c N).2 :=
  integer_spec _ _ _ _

private theorem program_spec (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    (binomialProgramPacketDivided t d u η).1 = (binomialProgramPacketRegisters t d u η).1 ∧
    (binomialProgramPacketDivided t d u η).2.2 = (binomialProgramPacketRegisters t d u η).2 := by
  have hU := rational_spec u (binomialScalarPrecisionGrid η)
  have hA := rational_spec (binomialRationalCoupling t d) (binomialScalarPrecisionGrid η)
  have hT := rational_spec (t,0) (binomialScalarPrecisionGrid η)
  constructor
  · simp only [binomialProgramPacketDivided,binomialProgramPacketRegisters,hU.1,hA.1,hT.1]
  · simp only [binomialProgramPacketDivided,binomialProgramPacketRegisters,hU.2,hA.2,hT.2]

/-- All six divided floors supply the actual result; adding their bill does not erase any root work. -/
theorem binomial_target_divided (d z : ℚ × ℚ) (τ η : ℚ) :
    let r := binomialTargetPacketDivided d z τ η
    r.1 = (binomialTargetPacketRegisters d z τ η).1 ∧
    r.2.2 = (binomialTargetPacketRegisters d z τ η).2 ∧
    (binomialTargetPacketRegisters d z τ η).2 ≤ r.2.1+r.2.2 := by
  let ε := rationalBinomialComplexSlack τ
  let D := binomialComplexUpperRegisters d ε
  let Z := binomialComplexUpperRegisters z ε
  let β := rationalBinomialScale D.1.1 Z.1.1 ε
  let T := binomialSqrtDownRegisters (1-|D.1.1|/β) (rationalBinomialGrid ε)
  have hD := upper_spec d ε
  have hZ := upper_spec z ε
  have hT := down_spec (1-|D.1.1|/β) (rationalBinomialGrid ε)
  have hP := program_spec T.1.1 (d.1/β,d.2/β) (z.1/(2*β*T.1.1^2),z.2/(2*β*T.1.1^2)) η
  dsimp only [ε,D,Z,β,T] at hD hZ hT hP
  have hv : (binomialTargetPacketDivided d z τ η).1 = (binomialTargetPacketRegisters d z τ η).1 := by
    simp only [binomialTargetPacketDivided,binomialTargetPacketRegisters,hD.1,hZ.1,hT.1,hP.1]
  have hg : (binomialTargetPacketDivided d z τ η).2.2 = (binomialTargetPacketRegisters d z τ η).2 := by
    simp only [binomialTargetPacketDivided,binomialTargetPacketRegisters,hD.1,hZ.1,hT.1,
      hD.2,hZ.2,hT.2,hP.2]
  exact ⟨hv,hg,by rw [hg]; omega⟩

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- Division-produced floors feed this very oracle consumer; only the root part uses the old bound. -/
theorem binomial_divided_target_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let r := binomialTargetPacketDivided d z τ η
    let L := binomialTargetInputBits d z τ η
    let W := 126+36*L
    let p := r.1.1
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ •
      reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    r.2.2 ≤ W*(11*(2*W+1)^2+20*(2*W+1)) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  dsimp only
  rw [(binomial_target_divided d z τ η).1,(binomial_target_divided d z τ η).2.1]
  exact binomial_register_target_resources d z τ η hτ hc hη S A U hU hs

end QuantumAlgorithmResearch.MultivarNorm
