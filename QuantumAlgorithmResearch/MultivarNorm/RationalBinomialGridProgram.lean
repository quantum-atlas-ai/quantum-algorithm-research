module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialCeil
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialDivisionBudget
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Two charged ceil grids shared by the complete six-root producer

Grid arithmetic joins the floor/root ledger; rational preprocessing and machine costs stay separate.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

private theorem source_grid (ε : ℚ) :
    (binomialRatGridCeil (4*(1+ε)/ε)).1 = rationalBinomialGrid ε :=
  (binomial_rat_grid_ceil _).1

private theorem precision_grid (η : ℚ) :
    (binomialRatGridCeil (12/η^2)).1 = binomialScalarPrecisionGrid η :=
  (binomial_rat_grid_ceil _).1

private theorem upper_grid (c : ℚ × ℚ) (ε : ℚ) :
    binomialComplexUpperAtGrid c (rationalBinomialGrid ε) = binomialComplexUpperDivided c ε := rfl

private theorem program_grid (t : ℚ) (d u : ℚ × ℚ) (η : ℚ) :
    binomialProgramAtGrid t d u (binomialScalarPrecisionGrid η) =
      binomialProgramPacketDivided t d u η := rfl

private theorem grid_bill_bound (q : ℚ) (J : ℕ) (h : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size ≤ J) :
    (binomialRatGridCeil q).2 ≤ 22*J^2+12*J+5 := by
  have hs := Nat.mul_self_le_mul_self h
  have hg := (binomial_rat_grid_ceil q).2.2
  nlinarith

/-- Actual grid values feed the target; the previous two bills are preserved exactly. -/
theorem binomial_target_gridded (d z : ℚ × ℚ) (τ η : ℚ) :
    let ε := rationalBinomialComplexSlack τ
    let J := 15+4*binomialTargetInputBits d z τ η
    let r := binomialTargetPacketGridded d z τ η
    r.1 = (binomialTargetPacketDivided d z τ η).1 ∧
    r.2.2 = (binomialTargetPacketDivided d z τ η).2 ∧
    r.2.1 = (binomialRatGridCeil (4*(1+ε)/ε)).2+(binomialRatGridCeil (12/η^2)).2 ∧
    r.2.1 ≤ 44*J^2+24*J+10 := by
  refine ⟨?_,?_,rfl,?_⟩
  · simp only [binomialTargetPacketGridded,source_grid,precision_grid,upper_grid,program_grid,
      binomialTargetPacketDivided]
  · simp only [binomialTargetPacketGridded,source_grid,precision_grid,upper_grid,program_grid,
      binomialTargetPacketDivided]
  · let L := binomialTargetInputBits d z τ η
    let J := 15+4*L
    let ε := rationalBinomialComplexSlack τ
    obtain ⟨hN,hM⟩ := binomial_grid_operand_bits d z τ η
    have hM' : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (12/η^2)).size ≤ J := by dsimp [J,L]; omega
    have gn := grid_bill_bound (4*(1+ε)/ε) J hN
    have gm := grid_bill_bound (12/η^2) J hM'
    change (binomialRatGridCeil (4*(1+ε)/ε)).2+(binomialRatGridCeil (12/η^2)).2 ≤
      44*J^2+24*J+10
    omega

/-- Grid, floor-division and root bills add to a cubic bound in the original input size. -/
theorem binomial_target_gridded_work (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    let L := binomialTargetInputBits d z τ η
    let J := 15+4*L
    let K := 2141+800*L
    let S := 126+36*L
    let r := binomialTargetPacketGridded d z τ η
    r.2.1+r.2.2.1+r.2.2.2 ≤
      (44*J^2+24*J+10)+132*K^2+S*(11*(2*S+1)^2+20*(2*S+1)) := by
  have h := binomial_target_gridded d z τ η
  have hd := binomial_target_divided_input_work d z τ η hτ hc
  have hf := congrArg Prod.fst h.2.1
  have hr := congrArg Prod.snd h.2.1
  dsimp only at hf hr ⊢
  rw [hf,hr]
  have hg := h.2.2.2
  omega

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The same grid-generated output carries the combined bill and all original-query quantifiers. -/
theorem binomial_gridded_target_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let r := binomialTargetPacketGridded d z τ η
    let L := binomialTargetInputBits d z τ η
    let J := 15+4*L
    let K := 2141+800*L
    let W := 126+36*L
    let G := 44*J^2+24*J+10
    let R := W*(11*(2*W+1)^2+20*(2*W+1))
    let p := r.1.1
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ •
      reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    r.2.1+r.2.2.1+r.2.2.2 ≤ G+132*K^2+R ∧ r.2.1 ≤ G ∧
    r.2.2.1+r.2.2.2 ≤ 132*K^2+R ∧ r.2.2.1 ≤ 132*K^2 ∧ r.2.2.2 ≤ R ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  have h := binomial_target_gridded d z τ η
  refine ⟨binomial_target_gridded_work d z τ η hτ hc,h.2.2.2,?_⟩
  rw [h.1,h.2.1]
  exact binomial_divided_input_target_resources d z τ η hτ hc hη S A U hU hs

end QuantumAlgorithmResearch.MultivarNorm
