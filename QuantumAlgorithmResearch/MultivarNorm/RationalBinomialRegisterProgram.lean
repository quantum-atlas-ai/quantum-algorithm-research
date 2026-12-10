module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialRegisterRoot
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialProgramTrace

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Register-backed complete targets and their arithmetic gate budget

Changing the representation changes scheduled padding costs; no equality with the
previous canonical-width cost ledger is claimed. Boundary and machine costs remain separate.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

private theorem sqrt_down_spec (q : ℚ) (N : ℕ) :
    (binomialSqrtDownRegisters q N).1 = binomialSqrtDownTraced q N ∧
    (binomialSqrtDownRegisters q N).2 ≤
      (binomialSqrtDownTraced q N).2.length*binomialRegisterGateCap (binomialSqrtDownTraced q N).2.length := by
  have h := binomial_register_root ⌊q*(N : ℚ)^2⌋₊
  constructor
  · simp only [binomialSqrtDownRegisters,binomialSqrtDownTraced,h.1]
  · simpa only [binomialSqrtDownRegisters,binomialSqrtDownTraced,(binomial_binary_sqrt _).2.1] using h.2

private theorem upper_spec (c : ℚ × ℚ) (ε : ℚ) :
    (binomialComplexUpperRegisters c ε).1 = binomialComplexUpperTraced c ε ∧
    (binomialComplexUpperRegisters c ε).2 ≤
      (binomialComplexUpperTraced c ε).2.length*binomialRegisterGateCap (binomialComplexUpperTraced c ε).2.length := by
  have h := sqrt_down_spec (rationalBinomialComplexSquare c/rationalBinomialComplexSize c^2)
    (rationalBinomialGrid ε)
  constructor
  · simp only [binomialComplexUpperRegisters,binomialComplexUpperTraced,h.1]
  · exact h.2

private theorem integer_spec (A B : ℤ) (D N : ℕ) :
    (binomialIntegerPacketRegisters A B D N).1 = binomialIntegerPacketBinary A B D N ∧
    (binomialIntegerPacketRegisters A B D N).2 ≤
      (binomialIntegerPacketBinary A B D N).2.length*
        binomialRegisterGateCap (binomialIntegerPacketBinary A B D N).2.length := by
  have h := binomial_register_root
    ⌊(1-rationalBinomialComplexSquare (binomialCommonInput A B D))*(N : ℚ)^2⌋₊
  constructor
  · simp only [binomialIntegerPacketRegisters,binomialIntegerPacketBinary,h.1]
  · simpa only [binomialIntegerPacketRegisters,binomialIntegerPacketBinary,
      (binomial_binary_sqrt _).2.1] using h.2

private theorem rational_spec (c : ℚ × ℚ) (N : ℕ) :
    (binomialRationalPacketRegisters c N).1 = binomialRationalPacketTraced c N ∧
    (binomialRationalPacketRegisters c N).2 ≤
      (binomialRationalPacketTraced c N).2.length*binomialRegisterGateCap (binomialRationalPacketTraced c N).2.length :=
  integer_spec _ _ _ _

private theorem program_spec (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    (binomialProgramPacketRegisters t d u η).1 = binomialProgramPacketTraced t d u η ∧
    (binomialProgramPacketRegisters t d u η).2 ≤
      binomialRegisterWorkBound (binomialProgramPacketTraced t d u η).2 := by
  have hU := rational_spec u (binomialScalarPrecisionGrid η)
  have hA := rational_spec (binomialRationalCoupling t d) (binomialScalarPrecisionGrid η)
  have hT := rational_spec (t,0) (binomialScalarPrecisionGrid η)
  constructor
  · simp only [binomialProgramPacketRegisters,binomialProgramPacketTraced,hU.1,hA.1,hT.1]
  · simp only [binomialProgramPacketRegisters,binomialProgramPacketTraced,binomialRegisterWorkBound,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega

/-- Persistent bit registers produce the same complete target and decoded execution trace. -/
theorem binomial_target_registers (d z : ℚ × ℚ) (τ η : ℚ) :
    (binomialTargetPacketRegisters d z τ η).1 = binomialTargetPacketTraced d z τ η ∧
    (binomialTargetPacketRegisters d z τ η).2 ≤
      binomialRegisterWorkBound (binomialTargetPacketTraced d z τ η).2 := by
  let ε := rationalBinomialComplexSlack τ
  let D := binomialComplexUpperTraced d ε
  let Z := binomialComplexUpperTraced z ε
  let β := rationalBinomialScale D.1 Z.1 ε
  let T := binomialSqrtDownTraced (1-|D.1|/β) (rationalBinomialGrid ε)
  let P := binomialProgramPacketTraced T.1 (d.1/β,d.2/β)
    (z.1/(2*β*T.1^2),z.2/(2*β*T.1^2)) η
  have hD := upper_spec d ε
  have hZ := upper_spec z ε
  have hT := sqrt_down_spec (1-|D.1|/β) (rationalBinomialGrid ε)
  have hP := program_spec T.1 (d.1/β,d.2/β) (z.1/(2*β*T.1^2),z.2/(2*β*T.1^2)) η
  dsimp only [ε,D,Z,β,T,P] at hD hZ hT hP
  have he : (binomialTargetPacketRegisters d z τ η).1 = binomialTargetPacketTraced d z τ η := by
    simp only [binomialTargetPacketRegisters,binomialTargetPacketTraced,hD.1,hZ.1,hT.1,hP.1]
  refine ⟨he,?_⟩
  simp only [binomialTargetPacketRegisters,hD.1,hZ.1,hT.1]
  change (binomialComplexUpperRegisters d ε).2+(binomialComplexUpperRegisters z ε).2+
    (binomialSqrtDownRegisters (1-|D.1|/β) (rationalBinomialGrid ε)).2+
    (binomialProgramPacketRegisters T.1 (d.1/β,d.2/β) (z.1/(2*β*T.1^2),z.2/(2*β*T.1^2)) η).2 ≤
      binomialRegisterWorkBound ([D.2,Z.2,T.2]++P.2)
  have hp := hP.2
  simp only [binomialRegisterWorkBound] at hp
  simp only [binomialRegisterWorkBound,List.map_append,List.sum_append,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  dsimp only [ε,D,Z,β,T,P]
  omega

private theorem cap_mono {a b : ℕ} (h : a ≤ b) :
    binomialRegisterGateCap a ≤ binomialRegisterGateCap b := by
  have h1 : 2*a+1 ≤ 2*b+1 := by omega
  have h2 := Nat.mul_self_le_mul_self h1
  unfold binomialRegisterGateCap
  nlinarith

private theorem group_length_le (traces : List (List BinomialSqrtTrial)) (xs : List BinomialSqrtTrial)
    (h : xs ∈ traces) : xs.length ≤ binomialTraceSteps traces := by
  induction traces with
  | nil => simp at h
  | cons ys ts ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [binomialTraceSteps,List.map_cons,List.sum_cons]; omega
    · have hh := ih h
      simp only [binomialTraceSteps,List.map_cons,List.sum_cons] at hh ⊢
      omega

private theorem work_bound (traces : List (List BinomialSqrtTrial)) (S : ℕ)
    (h : ∀ xs ∈ traces, xs.length ≤ S) :
    binomialRegisterWorkBound traces ≤ binomialTraceSteps traces*binomialRegisterGateCap S := by
  induction traces with
  | nil => simp [binomialRegisterWorkBound,binomialTraceSteps]
  | cons xs ts ih =>
    have hx := Nat.mul_le_mul_left xs.length (cap_mono (h xs (by simp)))
    have ht := ih (fun ys hy => h ys (by simp [hy]))
    simp only [binomialRegisterWorkBound,binomialTraceSteps,List.map_cons,List.sum_cons,Nat.add_mul] at *
    omega

/-- The full register-backed producer keeps a cubic arithmetic-gate budget in original input bits. -/
theorem binomial_target_register_work (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    let S := 126+36*binomialTargetInputBits d z τ η
    (binomialTargetPacketRegisters d z τ η).2 ≤ S*(11*(2*S+1)^2+20*(2*S+1)) := by
  let traces := (binomialTargetPacketTraced d z τ η).2
  let S := 126+36*binomialTargetInputBits d z τ η
  have hcount : binomialTraceSteps traces ≤ S := (binomial_target_trace_bounds d z τ η hτ hc).2.1
  have hgroups : ∀ xs ∈ traces, xs.length ≤ S :=
    fun xs hx => (group_length_le traces xs hx).trans hcount
  exact (binomial_target_registers d z τ η).2.trans
    ((work_bound traces S hgroups).trans (Nat.mul_le_mul_right _ hcount))

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The same register-produced record supplies gate resources and the original-query consumer. -/
theorem binomial_register_target_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let r := binomialTargetPacketRegisters d z τ η
    let L := binomialTargetInputBits d z τ η
    let W := 126+36*L
    let p := r.1.1
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ •
      reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    r.2 ≤ W*(11*(2*W+1)^2+20*(2*W+1)) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  refine ⟨binomial_target_register_work d z τ η hτ hc,?_⟩
  rw [(binomial_target_registers d z τ η).1]
  exact binomial_traced_target_resources d z τ η hτ hc hη S A U hU hs

end QuantumAlgorithmResearch.MultivarNorm
