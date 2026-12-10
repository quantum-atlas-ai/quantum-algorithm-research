module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Addition
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPrecisionPreprocess
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Product
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialAddData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSignedData

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Charged source slack and source-grid preprocessing

Both the actual slack and actual grid feed the target. The remaining source and
packet arithmetic, representation, list/control and machine costs are separate.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

private theorem add_cap_mono {a b : ℕ} (h : a ≤ b) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap a ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap b := by
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap
  gcongr

private theorem op_cap_mono {a b : ℕ} (h : a ≤ b) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap a ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap b := by
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap
  gcongr

/-- Six actual rational operations supply the original slack and the exact same grid bill. -/
theorem binomial_source_preprocessed (τ : ℚ) :
    let J := 15+4*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight τ).size
    let ε := rationalBinomialComplexSlack τ
    let r := binomialSourcePreprocessed τ
    r.1.1 = ε ∧ r.1.2 = rationalBinomialGrid ε ∧
    r.2.2 = (binomialRatGridCeil (4*(1+ε)/ε)).2 ∧ r.2.1 ≤ binomialSourceOpGateCap J := by
  let J := 15+4*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight τ).size
  dsimp only [binomialSourcePreprocessed]
  generalize ha : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits 1 τ = a
  generalize hb : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits 4 a.1 = b
  generalize he : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits τ b.1 = e
  generalize hc : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddBits 1 e.1 = c
  generalize hd : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatMulBits 4 c.1 = d
  generalize hq : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatDivBits d.1 e.1 = q
  have sa := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits 1 τ
  have sb := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits 4 a.1
  have se := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits τ b.1
  have sc := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_add_bits 1 e.1
  have sd := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_mul_bits 4 c.1
  have sq := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_rat_div_bits d.1 e.1
  rw [ha] at sa
  rw [hb] at sb
  rw [he] at se
  rw [hc] at sc
  rw [hd] at sd
  rw [hq] at sq
  have ve : e.1 = rationalBinomialComplexSlack τ := by
    rw [se.1,sb.1,sa.1]
    rfl
  have vq : q.1 = 4*(1+rationalBinomialComplexSlack τ)/rationalBinomialComplexSlack τ := by
    rw [sq.1,sd.1,sc.1,ve]
  have h1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (1 : ℚ)).size = 1 := by decide
  have h4 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (4 : ℚ)).size = 3 := by decide
  have aw : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight a.1).size ≤ 2+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight τ).size := by
    simpa only [h1] using sa.2.1
  have bw : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight b.1).size ≤ 5+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight τ).size := by
    have h := sb.2.1; rw [h4] at h; omega
  have ew : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight e.1).size ≤ 5+2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight τ).size := by
    have h := se.2.1; omega
  have cw : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.1).size ≤ 7+2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight τ).size := by
    have h := sc.2.1; rw [h1] at h; omega
  have dw : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.1).size ≤ 10+2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight τ).size := by
    have h := sd.2.1; rw [h4] at h; omega
  have ag : a.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap J := sa.2.2.trans (add_cap_mono (by rw [h1]; dsimp [J]; omega))
  have bg : b.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap J := sb.2.2.trans (op_cap_mono (by rw [h4]; dsimp [J]; omega))
  have eg : e.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap J := se.2.2.trans (op_cap_mono (by dsimp [J]; omega))
  have cg : c.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap J := sc.2.2.trans (add_cap_mono (by rw [h1]; dsimp [J]; omega))
  have dg : d.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap J := sd.2.2.trans (op_cap_mono (by rw [h4]; dsimp [J]; omega))
  have qg : q.2 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap J := sq.2.2.trans (op_cap_mono (by dsimp [J]; omega))
  refine ⟨ve,?_,?_,?_⟩
  · rw [vq,(binomial_rat_grid_ceil _).1]
    rfl
  · rw [vq]
  · change a.2+b.2+e.2+c.2+d.2+q.2 ≤ binomialSourceOpGateCap J
    unfold binomialSourceOpGateCap
    omega

private theorem source_input_bound (d z : ℚ × ℚ) (τ η : ℚ) :
    (binomialSourcePreprocessed τ).2.1 ≤
      binomialSourceOpGateCap (15+4*binomialTargetInputBits d z τ η) := by
  have hp : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight τ).size ≤ binomialRatPayload τ := by
    unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight binomialRatPayload
    rcases le_total τ.num.natAbs τ.den with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have hl : binomialRatPayload τ ≤ binomialTargetInputBits d z τ η := by
    unfold binomialTargetInputBits
    omega
  have hw : 15+4*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight τ).size ≤ 15+4*binomialTargetInputBits d z τ η := by omega
  refine (binomial_source_preprocessed τ).2.2.2.trans ?_
  unfold binomialSourceOpGateCap
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (add_cap_mono hw))
    (Nat.mul_le_mul_left 4 (op_cap_mono hw))

/-- Both actual source values enter the target; all four old bill components are unchanged. -/
theorem binomial_target_source_preprocessed (d z : ℚ × ℚ) (τ η : ℚ) :
    let r := binomialTargetPacketSourcePreprocessed d z τ η
    r.1 = (binomialTargetPacketPreprocessed d z τ η).1 ∧
    r.2.2 = (binomialTargetPacketPreprocessed d z τ η).2 ∧
    r.2.1 ≤ binomialSourceOpGateCap (15+4*binomialTargetInputBits d z τ η) := by
  have h := binomial_source_preprocessed τ
  have hn := (binomial_rat_grid_ceil (4*(1+rationalBinomialComplexSlack τ)/rationalBinomialComplexSlack τ)).1
  change (binomialRatGridCeil _).1 = rationalBinomialGrid (rationalBinomialComplexSlack τ) at hn
  refine ⟨?_,?_,source_input_bound d z τ η⟩
  · simp only [binomialTargetPacketSourcePreprocessed,binomialTargetPacketPreprocessed,h.1,h.2.1,hn]
  · simp only [binomialTargetPacketSourcePreprocessed,binomialTargetPacketPreprocessed,h.1,h.2.1,h.2.2.1,hn]

/-- Source and precision preprocessing plus grids, floors and roots share one original-input budget. -/
theorem binomial_target_source_preprocessed_work (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    let L := binomialTargetInputBits d z τ η
    let J := 15+4*L
    let K := 2141+800*L
    let S := 126+36*L
    let r := binomialTargetPacketSourcePreprocessed d z τ η
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2 ≤
      binomialSourceOpGateCap J+2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*L)+
        (44*J^2+24*J+10)+132*K^2+S*(11*(2*S+1)^2+20*(2*S+1)) := by
  have hs := binomial_target_source_preprocessed d z τ η
  have hp := binomial_target_preprocessed_work d z τ η hτ hc
  dsimp only
  rw [hs.2.1]
  have h := Nat.add_le_add hs.2.2 hp
  simpa only [Nat.add_assoc] using h

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The very source-preprocessed record satisfies the original oracle model and joint cost bound. -/
theorem binomial_source_preprocessed_target_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let r := binomialTargetPacketSourcePreprocessed d z τ η
    let L := binomialTargetInputBits d z τ η
    let J := 15+4*L
    let K := 2141+800*L
    let W := 126+36*L
    let p := r.1.1
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ •
      reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2 ≤
      binomialSourceOpGateCap J+2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*L)+(44*J^2+24*J+10)+
        132*K^2+W*(11*(2*W+1)^2+20*(2*W+1)) ∧ r.2.1 ≤ binomialSourceOpGateCap J ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  have h := binomial_target_source_preprocessed d z τ η
  refine ⟨binomial_target_source_preprocessed_work d z τ η hτ hc,h.2.2,?_⟩
  rw [h.1]
  obtain ⟨_,_,_,_,_,_,_,hr⟩ := binomial_preprocessed_target_resources d z τ η hτ hc hη S A U hU hs
  exact hr

end QuantumAlgorithmResearch.MultivarNorm
