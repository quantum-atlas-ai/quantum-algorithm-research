module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialScalarArithmetic
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialParameterProgram
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding

/-! # Three fully computed scalar packets and scanned grade flags

This closes packet-interior arithmetic, not representation or machine execution costs.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

/-- Both flags come from scans of canonical numerator bits and the actual OR/AND outputs. -/
theorem binomial_grades_computed (t : ℚ) (u : ℚ × ℚ) :
    (binomialGradesComputed t u).1 = (binomialGradeEnabled t u 0,binomialGradeEnabled t u 1) ∧
    (binomialGradesComputed t u).2 ≤
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight t).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight u.1).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight u.2).size+2 := by
  have ht := binomial_bit_any t.num.natAbs.bits
  have h1 := binomial_bit_any u.1.num.natAbs.bits
  have h2 := binomial_bit_any u.2.num.natAbs.bits
  simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits,Nat.size_eq_bits_len] at ht h1 h2
  have te : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny t.num.natAbs.bits).1 = decide (t ≠ 0) := by
    apply Bool.eq_iff_iff.mpr; simpa using ht.1
  have u1e : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny u.1.num.natAbs.bits).1 = decide (u.1 ≠ 0) := by
    apply Bool.eq_iff_iff.mpr; simpa using h1.1
  have u2e : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny u.2.num.natAbs.bits).1 = decide (u.2 ≠ 0) := by
    apply Bool.eq_iff_iff.mpr; simpa using h2.1
  constructor
  · simp only [binomialGradesComputed,te,u1e,u2e,binomialGradeEnabled]
    simp
  · change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny t.num.natAbs.bits).2+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny u.1.num.natAbs.bits).2+
      (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny u.2.num.natAbs.bits).2+2 ≤ _
    rw [ht.2,h1.2,h2.2]
    have a := Nat.size_le_size (le_max_left t.num.natAbs t.den)
    have b := Nat.size_le_size (le_max_left u.1.num.natAbs u.1.den)
    have c := Nat.size_le_size (le_max_left u.2.num.natAbs u.2.den)
    unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight
    omega

private theorem scalar_cap_mono {a b : ℕ} (h : a ≤ b) :
    binomialScalarOpGateCap a ≤ binomialScalarOpGateCap b := by
  unfold binomialScalarOpGateCap Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatAddGateCap Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatOpGateCap
  gcongr

/-- Actual packet arithmetic and both computed flags form the original complete program. -/
theorem binomial_program_computed (p : BinomialParameterValues) (M : ℕ) :
    let r := binomialProgramComputed p M
    r.1 = (binomialProgramFromParameters p M).1 ∧
    r.2.2 = (binomialProgramFromParameters p M).2 ∧
    r.2.1 ≤ binomialProgramOpGateCap p.heightBits M.size := by
  have ht : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.amplitude).size ≤ p.heightBits := by
    dsimp [BinomialParameterValues.heightBits]; omega
  have hu1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.internal.1).size ≤ p.heightBits := by
    dsimp [BinomialParameterValues.heightBits]; omega
  have hu2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.internal.2).size ≤ p.heightBits := by
    dsimp [BinomialParameterValues.heightBits]; omega
  have hc1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.coupling.1).size ≤ p.heightBits := by
    dsimp [BinomialParameterValues.heightBits]; omega
  have hc2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.coupling.2).size ≤ p.heightBits := by
    dsimp [BinomialParameterValues.heightBits]; omega
  have hz : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (0 : ℚ)).size = 1 := by decide
  have hU := binomial_scalar_packet_computed p.internal M
  have hA := binomial_scalar_packet_computed p.coupling M
  have hT := binomial_scalar_packet_computed (p.amplitude,0) M
  have hg := binomial_grades_computed p.amplitude p.internal
  let W := 64+48*(2*p.heightBits+M.size+1)
  have ug := hU.2.2.trans (scalar_cap_mono (show _ ≤ W by dsimp [W]; omega))
  have ag := hA.2.2.trans (scalar_cap_mono (show _ ≤ W by dsimp [W]; omega))
  have tg := hT.2.2.trans (scalar_cap_mono (show _ ≤ W by dsimp only; rw [hz]; dsimp [W]; omega))
  have gg : (binomialGradesComputed p.amplitude p.internal).2 ≤ 3*p.heightBits+2 := by
    have h := hg.2; omega
  refine ⟨?_,?_,?_⟩
  · simp only [binomialProgramComputed,binomialProgramFromParameters,hU.1,hA.1,hT.1,hg.1]
  · simp only [binomialProgramComputed,binomialProgramFromParameters,hU.2.1,hA.2.1,hT.2.1]
  · change (binomialScalarPacketComputed p.internal M).2.1+
      (binomialScalarPacketComputed p.coupling M).2.1+
      (binomialScalarPacketComputed (p.amplitude,0) M).2.1+
      (binomialGradesComputed p.amplitude p.internal).2 ≤ 3*binomialScalarOpGateCap W+3*p.heightBits+2
    omega

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm

private theorem width_payload (q : ℚ) : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size ≤ binomialRatPayload q := by
  unfold Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight binomialRatPayload
  rcases le_total q.num.natAbs q.den with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private theorem program_cap_mono {h h' n n' : ℕ} (hh : h ≤ h') (hn : n ≤ n') :
    binomialProgramOpGateCap h n ≤ binomialProgramOpGateCap h' n' := by
  unfold binomialProgramOpGateCap
  have hs := scalar_cap_mono (show 64+48*(2*h+n+1) ≤ 64+48*(2*h'+n'+1) by omega)
  omega

/-- All scalar interiors and flags feed the original target; the seven old bills remain intact. -/
theorem binomial_target_arithmetic (d z : ℚ × ℚ) (τ η : ℚ) :
    let r := binomialTargetPacketArithmetic d z τ η
    r.1 = (binomialTargetPacketParametersComputed d z τ η).1 ∧
    r.2.2 = (binomialTargetPacketParametersComputed d z τ η).2 ∧
    r.2.1 ≤ binomialProgramOpGateCap (1454+492*binomialTargetInputBits d z τ η)
      (5+2*binomialTargetInputBits d z τ η) := by
  let L := binomialTargetInputBits d z τ η
  let C := binomialSourcePreprocessed τ
  let M := binomialPrecisionPreprocessed η
  let D := binomialComplexUpperComputed d C.1.2
  let Z := binomialComplexUpperComputed z C.1.2
  let V := binomialParametersComputed d z D.1.1 Z.1.1 C.1.1 C.1.2
  have hd1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.1).size ≤ L :=
    (width_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hd2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight d.2).size ≤ L :=
    (width_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hz1 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.1).size ≤ L :=
    (width_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hz2 : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight z.2).size ≤ L :=
    (width_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hη : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight η).size ≤ L :=
    (width_payload _).trans (by dsimp [L,binomialTargetInputBits]; omega)
  have hC := binomial_source_preprocessed τ
  have hs := binomial_source_height_bits d z τ η
  have hn : C.1.2.size ≤ 16+4*L := by
    dsimp only [C]; rw [hC.2.1]; exact hs.2.1
  have he : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight C.1.1).size ≤ 5+2*L := by
    dsimp only [C]; rw [hC.1]; exact hs.1
  have hm : M.1.size ≤ 5+2*L := by
    dsimp only [M]; rw [(binomial_precision_preprocessed η).1]
    exact (binomial_precision_grid_height_bits η).trans (by omega)
  have hD := binomial_complex_upper_computed d C.1.2
  have hZ := binomial_complex_upper_computed z C.1.2
  have dw : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight D.1.1).size ≤ 108+36*L := by
    have h := hD.2.2.1; change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight D.1.1).size ≤ _ at h; omega
  have zw : (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight Z.1.1).size ≤ 108+36*L := by
    have h := hZ.2.2.1; change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight Z.1.1).size ≤ _ at h; omega
  have hv := binomial_parameters_computed d z D.1.1 Z.1.1 C.1.1 C.1.2
  have vw : V.1.1.heightBits ≤ 1454+492*L := by
    have h := hv.2.2.1; change V.1.1.heightBits ≤ _ at h; omega
  have hp := binomial_program_computed V.1.1 M.1
  have pg := hp.2.2.trans (program_cap_mono vw hm)
  dsimp only [V,D,Z,C,M] at hp pg
  dsimp only [binomialTargetPacketArithmetic,binomialTargetPacketParametersComputed]
  generalize hCe : binomialSourcePreprocessed τ = source at hp pg ⊢
  generalize hMe : binomialPrecisionPreprocessed η = precision at hp pg ⊢
  generalize hDe : binomialComplexUpperComputed d source.1.2 = upperD at hp pg ⊢
  generalize hZe : binomialComplexUpperComputed z source.1.2 = upperZ at hp pg ⊢
  generalize hVe : binomialParametersComputed d z upperD.1.1 upperZ.1.1 source.1.1 source.1.2 = v at hp pg ⊢
  refine ⟨?_,?_,pg⟩
  · simp only [hp.1]
  · simp only [hp.2.1]

/-- Joint arithmetic budget after closing all scalar interiors and grade decisions. -/
theorem binomial_target_packet_arithmetic_work (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) :
    let r := binomialTargetPacketArithmetic d z τ η
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+
      r.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2.2 ≤
        binomialArithmeticTotalGateCap (binomialTargetInputBits d z τ η) := by
  have h := binomial_target_arithmetic d z τ η
  have old := binomial_target_parameters_work d z τ η hτ hc
  dsimp only
  rw [h.2.1]
  simpa only [binomialArithmeticTotalGateCap,Nat.add_assoc] using Nat.add_le_add h.2.2 old

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- The same fully arithmetic record satisfies the original oracle model and accuracy promise. -/
theorem binomial_packet_arithmetic_target_resources (d z : ℚ × ℚ) (τ η : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d+rationalBinomialComplexSize z) (hη : 0 < η)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let r := binomialTargetPacketArithmetic d z τ η
    let L := binomialTargetInputBits d z τ η
    let p := r.1.1
    let cs := binomialPacketWord (S := S) p.program
    let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
    let Q := (p.beta : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    r.2.1+r.2.2.1+r.2.2.2.1+r.2.2.2.2.1+r.2.2.2.2.2.1+
      r.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2.1+r.2.2.2.2.2.2.2.2 ≤ binomialArithmeticTotalGateCap L ∧
    r.2.1 ≤ binomialProgramOpGateCap (1454+492*L) (5+2*L) ∧
    p.bits ≤ 20000+7200*L ∧ r.1.2.length = 6 ∧ binomialTraceSteps r.1.2 ≤ 126+36*L ∧
    0 < p.beta ∧ B ≤ (p.beta : ℝ) ∧ (p.beta : ℝ) ≤ (1+(τ : ℝ))*B ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
    BlockEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal 1 (20*(η : ℝ)) := by
  have h := binomial_target_arithmetic d z τ η
  refine ⟨binomial_target_packet_arithmetic_work d z τ η hτ hc,h.2.2,?_⟩
  rw [h.1]
  obtain ⟨_,_,rest⟩ := binomial_parameters_target_resources d z τ η hτ hc hη S A U hU hs
  exact rest

end QuantumAlgorithmResearch.MultivarNorm
