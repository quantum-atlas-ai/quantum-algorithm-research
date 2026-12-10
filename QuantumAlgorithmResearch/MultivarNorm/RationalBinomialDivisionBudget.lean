module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialDivisionProgram
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketInputBounds
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Original-input budgets for all six floor divisions and roots

The operand list is connected to the actual returned division bill before summing bounds.
Ceil grids, other rational arithmetic and machine/representation overhead are not charged here.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

private theorem upper_value (c : ℚ × ℚ) (ε : ℚ) :
    (binomialComplexUpperDivided c ε).1.1 = rationalBinomialComplexUpper c ε := by
  simp only [binomialComplexUpperDivided,binomial_sqrt_down_divided_value]
  rfl

private theorem down_bill (q : ℚ) (N : ℕ) :
    (binomialSqrtDownDivided q N).2.1 = (binomialRatFloorDivided (q*(N : ℚ)^2)).2 := rfl

private theorem upper_bill (c : ℚ × ℚ) (ε : ℚ) :
    (binomialComplexUpperDivided c ε).2.1 =
      (binomialRatFloorDivided (binomialNormFloorInput c (rationalBinomialGrid ε))).2 := rfl

private theorem rational_bill (c : ℚ × ℚ) (M : ℕ) :
    (binomialRationalPacketDivided c M).2.1 =
      (binomialRatFloorDivided (binomialScalarFloorInput c M)).2 := by
  simp only [binomialRationalPacketDivided,binomialIntegerPacketDivided,binomialFloorRootDivided,
    binomial_rational_common,binomialScalarFloorInput]

private theorem program_bill (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    (binomialProgramPacketDivided t d u η).2.1 =
      (binomialRatFloorDivided (binomialScalarFloorInput u (binomialScalarPrecisionGrid η))).2+
      (binomialRatFloorDivided (binomialScalarFloorInput (binomialRationalCoupling t d)
        (binomialScalarPrecisionGrid η))).2+
      (binomialRatFloorDivided (binomialScalarFloorInput (t,0) (binomialScalarPrecisionGrid η))).2 := by
  simp only [binomialProgramPacketDivided,rational_bill]

/-- The operand list accounts for precisely the six charged floors of the actual producer. -/
theorem binomial_target_division_ledger (d z : ℚ × ℚ) (τ η : ℚ) :
    (binomialTargetPacketDivided d z τ η).2.1 =
      ((binomialTargetFloorInputs d z τ η).map (fun p => (binomialRatFloorDivided p).2)).sum := by
  simp only [binomialTargetPacketDivided,binomialTargetFloorInputs,upper_value,
    binomial_sqrt_down_divided_value,upper_bill,down_bill,program_bill,
    rationalBinomialComplexScale,rationalBinomialComplexAmplitude,rationalBinomialAmplitude,
    rationalBinomialComplexInternal,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

private theorem floor_bill_bound (p : ℚ) (K : ℕ) (h : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p).size ≤ K) :
    (binomialRatFloorDivided p).2 ≤ 22*K^2 := by
  have ha : p.num.natAbs.size ≤ K :=
    (Nat.size_le_size (le_max_left p.num.natAbs p.den)).trans h
  have hb : p.den.size ≤ K :=
    (Nat.size_le_size (le_max_right p.num.natAbs p.den)).trans h
  have hh := Nat.mul_le_mul ha (Nat.add_le_add ha hb)
  have hr := (binomial_rat_floor_divided p).2.2
  nlinarith

private theorem floor_bills_bound (ps : List ℚ) (K : ℕ)
    (h : ∀ p ∈ ps, (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p).size ≤ K) :
    (ps.map (fun p => (binomialRatFloorDivided p).2)).sum ≤ ps.length*(22*K^2) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := floor_bill_bound p K (h p (by simp))
    have ht := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- All six actual divisions have a quadratic budget in the original rational inputs. -/
theorem binomial_target_division_input_bound (d z : ℚ × ℚ) (τ η : ℚ) :
    (binomialTargetPacketDivided d z τ η).2.1 ≤
      132*(2141+800*binomialTargetInputBits d z τ η)^2 := by
  let K := 2141+800*binomialTargetInputBits d z τ η
  obtain ⟨hl,hh⟩ := binomial_target_floor_input_bits d z τ η
  rw [binomial_target_division_ledger]
  calc
    _ ≤ (binomialTargetFloorInputs d z τ η).length*(22*K^2) := floor_bills_bound _ K hh
    _ = 132*K^2 := by rw [hl]; ring

/-- The two real bills are added; no division cost is hidden in the old root budget. -/
theorem binomial_target_divided_input_work (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    let L := binomialTargetInputBits d z τ η
    let S := 126+36*L
    let K := 2141+800*L
    let r := binomialTargetPacketDivided d z τ η
    r.2.1+r.2.2 ≤ 132*K^2+S*(11*(2*S+1)^2+20*(2*S+1)) := by
  have hd := binomial_target_division_input_bound d z τ η
  have hr := binomial_target_register_work d z τ η hτ hc
  dsimp only
  rw [(binomial_target_divided d z τ η).2.1]
  exact Nat.add_le_add hd hr

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- This very output satisfies the original oracle contract and the joint division/root budget. -/
theorem binomial_divided_input_target_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let r := binomialTargetPacketDivided d z τ η
    let L := binomialTargetInputBits d z τ η
    let W := 126+36*L
    let K := 2141+800*L
    let p := r.1.1
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ •
      reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    r.2.1+r.2.2 ≤ 132*K^2+W*(11*(2*W+1)^2+20*(2*W+1)) ∧
    r.2.1 ≤ 132*K^2 ∧ r.2.2 ≤ W*(11*(2*W+1)^2+20*(2*W+1)) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  refine ⟨binomial_target_divided_input_work d z τ η hτ hc,
    binomial_target_division_input_bound d z τ η,?_⟩
  exact binomial_divided_target_resources d z τ η hτ hc hη S A U hU hs

end QuantumAlgorithmResearch.MultivarNorm
