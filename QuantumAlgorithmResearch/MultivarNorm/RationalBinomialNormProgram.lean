module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialNormArithmetic
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialSourcePreprocess
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Two actually computed norm enclosures in the complete target

Their rational arithmetic is charged in addition to every previous component.
Scale/amplitude/internal and scalar-packet outer arithmetic remain separate.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

private theorem norm_cap_mono {a b : ℕ} (h : a ≤ b) :
    binomialNormOpGateCap a ≤ binomialNormOpGateCap b := by
  unfold binomialNormOpGateCap Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap
  gcongr

private theorem width_payload (q : ℚ) : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size ≤ binomialRatPayload q := by
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight binomialRatPayload
  rcases le_total q.num.natAbs q.den with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private theorem norm_input_bound (c : ℚ × ℚ) (N L : ℕ)
    (h1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.1).size ≤ L) (h2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight c.2).size ≤ L)
    (hN : N.size ≤ 16+4*L) :
    (binomialComplexUpperComputed c N).2.1 ≤ binomialNormOpGateCap (108+36*L) :=
  (binomial_complex_upper_computed c N).2.2.2.trans (norm_cap_mono (by omega))

/-- Actual norm outputs feed the target; every previous cost field is preserved exactly. -/
theorem binomial_target_norm_computed (d z : ℚ × ℚ) (τ η : ℚ) :
    let r := binomialTargetPacketNormComputed d z τ η
    r.1 = (binomialTargetPacketSourcePreprocessed d z τ η).1 ∧
    r.2.2 = (binomialTargetPacketSourcePreprocessed d z τ η).2 ∧
    r.2.1 ≤ 2*binomialNormOpGateCap (108+36*binomialTargetInputBits d z τ η) := by
  let L := binomialTargetInputBits d z τ η
  let N := (binomialSourcePreprocessed τ).1.2
  have hn : N.size ≤ 16+4*L := by
    dsimp [N]
    rw [(binomial_source_preprocessed τ).2.1]
    exact (binomial_source_height_bits d z τ η).2.1
  have hd1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.1).size ≤ L :=
    (width_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hd2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.2).size ≤ L :=
    (width_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hz1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.1).size ≤ L :=
    (width_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hz2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.2).size ≤ L :=
    (width_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hD := binomial_complex_upper_computed d N
  have hZ := binomial_complex_upper_computed z N
  have dg := norm_input_bound d N L hd1 hd2 hn
  have zg := norm_input_bound z N L hz1 hz2 hn
  dsimp only [N] at hD hZ dg zg
  dsimp only [binomialTargetPacketNormComputed,binomialTargetPacketSourcePreprocessed]
  generalize hC : binomialSourcePreprocessed τ = C at hD hZ dg zg ⊢
  generalize hM : binomialPrecisionPreprocessed η = M
  generalize hDeq : binomialComplexUpperComputed d C.1.2 = D at hD dg ⊢
  generalize hZeq : binomialComplexUpperComputed z C.1.2 = Z at hZ zg ⊢
  refine ⟨?_,?_,?_⟩
  · simp only [hD.1,hZ.1]
  · simp only [hD.1,hZ.1,hD.2.1,hZ.2.1]
  · dsimp only [L] at dg zg
    omega

/-- The new norm bill and all five older bills share a bound in the original rational input size. -/
theorem binomial_target_norm_computed_work (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    let L := binomialTargetInputBits d z τ η
    let J := 15+4*L
    let K := 2141+800*L
    let S := 126+36*L
    let r := binomialTargetPacketNormComputed d z τ η
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+r.2.2.2.2.2.2 ≤
      2*binomialNormOpGateCap (108+36*L)+binomialSourceOpGateCap J+
        2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*L)+(44*J^2+24*J+10)+132*K^2+
          S*(11*(2*S+1)^2+20*(2*S+1)) := by
  have hn := binomial_target_norm_computed d z τ η
  have hs := binomial_target_source_preprocessed_work d z τ η hτ hc
  dsimp only
  rw [hn.2.1]
  have h := Nat.add_le_add hn.2.2 hs
  simpa only [Nat.add_assoc] using h

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The actual norm-computed record supplies the same original-query semantics and joint budget. -/
theorem binomial_norm_computed_target_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let r := binomialTargetPacketNormComputed d z τ η
    let L := binomialTargetInputBits d z τ η
    let J := 15+4*L
    let K := 2141+800*L
    let W := 126+36*L
    let p := r.1.1
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ •
      reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+r.2.2.2.2.2.2 ≤
      2*binomialNormOpGateCap (108+36*L)+binomialSourceOpGateCap J+
        2*Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap (4+2*L)+(44*J^2+24*J+10)+132*K^2+
          W*(11*(2*W+1)^2+20*(2*W+1)) ∧ r.2.1 ≤ 2*binomialNormOpGateCap (108+36*L) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ W ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  have h := binomial_target_norm_computed d z τ η
  refine ⟨binomial_target_norm_computed_work d z τ η hτ hc,h.2.2,?_⟩
  rw [h.1]
  obtain ⟨_,_,hr⟩ := binomial_source_preprocessed_target_resources d z τ η hτ hc hη S A U hU hs
  exact hr

end QuantumAlgorithmResearch.MultivarNorm
