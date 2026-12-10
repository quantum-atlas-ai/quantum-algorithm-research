module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Product
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGridProgram
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSignedData

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Charged signed preprocessing for the shared precision grid

The actual square and quotient feed the grid. The remaining source arithmetic,
list operations, boundary conversions and machine space are still separate.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

private theorem op_cap_mono {a b : ℕ} (h : a ≤ b) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap a ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap b := by
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap
  gcongr

/-- Both rational operations are executed; the canonical ratio preserves the old grid bill. -/
theorem binomial_precision_preprocessed (η : ℚ) :
    let W := 4+2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight η).size
    let r := binomialPrecisionPreprocessed η
    r.1 = binomialScalarPrecisionGrid η ∧
    r.2.2 = (binomialRatGridCeil (12/η^2)).2 ∧ r.2.1 ≤ 2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap W := by
  dsimp only [binomialPrecisionPreprocessed]
  generalize hsqeq : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits η η = sq
  generalize hreq : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits 12 sq.1 = ratio
  have hs := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits η η
  rw [hsqeq] at hs
  have hr := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits 12 sq.1
  rw [hreq] at hr
  have hv : ratio.1 = 12/η^2 := by rw [hr.1,hs.1,pow_two]
  have h12 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (12 : ℚ)).size = 4 := by decide
  have hsq : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight sq.1).size ≤ 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight η).size := by
    simpa only [two_mul] using hs.2.1
  have hsg : sq.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight η).size) :=
    hs.2.2.trans (op_cap_mono (by omega))
  have hrg : ratio.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight η).size) :=
    hr.2.2.trans (op_cap_mono (by rw [h12]; omega))
  refine ⟨?_,?_,?_⟩
  · change (binomialRatGridCeil ratio.1).1 = _
    rw [hv,(binomial_rat_grid_ceil _).1]
    rfl
  · change (binomialRatGridCeil ratio.1).2 = _
    rw [hv]
  · change sq.2+ratio.2 ≤ _
    omega

private theorem precision_input_bound (d z : ℚ × ℚ) (τ η : ℚ) :
    (binomialPrecisionPreprocessed η).2.1 ≤
      2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*binomialTargetInputBits d z τ η) := by
  have hp : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight η).size ≤ binomialRatPayload η := by
    unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight binomialRatPayload
    rcases le_total η.num.natAbs η.den with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hsum : binomialRatPayload η ≤ binomialTargetInputBits d z τ η := by
    unfold binomialTargetInputBits
    omega
  exact (binomial_precision_preprocessed η).2.2.trans
    (Nat.mul_le_mul_left 2 (op_cap_mono (by omega)))

/-- The same precision value feeds all three packets; old bills are preserved exactly. -/
theorem binomial_target_preprocessed (d z : ℚ × ℚ) (τ η : ℚ) :
    let r := binomialTargetPacketPreprocessed d z τ η
    r.1 = (binomialTargetPacketGridded d z τ η).1 ∧
    r.2.2 = (binomialTargetPacketGridded d z τ η).2 ∧
    r.2.1 ≤ 2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*binomialTargetInputBits d z τ η) := by
  have hp := binomial_precision_preprocessed η
  have hm : (binomialRatGridCeil (12/η^2)).1 = binomialScalarPrecisionGrid η :=
    (binomial_rat_grid_ceil _).1
  refine ⟨?_,?_,precision_input_bound d z τ η⟩
  · simp only [binomialTargetPacketPreprocessed,binomialTargetPacketGridded,hp.1,hm]
  · simp only [binomialTargetPacketPreprocessed,binomialTargetPacketGridded,hp.1,hp.2.1,hm]

/-- Precision preprocessing and the previous three actual bills have a joint input-bit bound. -/
theorem binomial_target_preprocessed_work (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    let L := binomialTargetInputBits d z τ η
    let J := 15+4*L
    let K := 2141+800*L
    let S := 126+36*L
    let r := binomialTargetPacketPreprocessed d z τ η
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2 ≤
      2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*L)+(44*J^2+24*J+10)+132*K^2+
        S*(11*(2*S+1)^2+20*(2*S+1)) := by
  have hp := binomial_target_preprocessed d z τ η
  have hg := binomial_target_gridded_work d z τ η hτ hc
  dsimp only
  rw [hp.2.1]
  have h := Nat.add_le_add hp.2.2 hg
  simpa only [Nat.add_assoc] using h

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The actual precision-preprocessed result retains every original oracle quantifier. -/
theorem binomial_preprocessed_target_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let r := binomialTargetPacketPreprocessed d z τ η
    let L := binomialTargetInputBits d z τ η
    let J := 15+4*L
    let K := 2141+800*L
    let W := 126+36*L
    let P := 2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*L)
    let G := 44*J^2+24*J+10
    let R := W*(11*(2*W+1)^2+20*(2*W+1))
    let p := r.1.1
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ •
      reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2 ≤ P+G+132*K^2+R ∧ r.2.1 ≤ P ∧
    r.2.2.1+r.2.2.2.1+r.2.2.2.2 ≤ G+132*K^2+R ∧ r.2.2.1 ≤ G ∧
    r.2.2.2.1+r.2.2.2.2 ≤ 132*K^2+R ∧ r.2.2.2.1 ≤ 132*K^2 ∧ r.2.2.2.2 ≤ R ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  have h := binomial_target_preprocessed d z τ η
  refine ⟨binomial_target_preprocessed_work d z τ η hτ hc,h.2.2,?_⟩
  rw [h.1,h.2.1]
  exact binomial_gridded_target_resources d z τ η hτ hc hη S A U hU hs

end QuantumAlgorithmResearch.MultivarNorm
