import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellFirstIndex
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellParameterResourceMonotonicity
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! First-crossing Pell denominator and precision from the actual threshold.
The original index is physically searched and then feeds the actual parameter
machine. This preserves the original linear denominator bound at crossing.
Computing the rational accuracy threshold itself remains outside this ABI.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchParameters

def sizeBudget (H c T : ℕ) : ℕ := (1 + T) ^ 10 + PaidPellGridParameters.sizeBudget H c T + 1

theorem raw_parameters :
    ∃ (q H c coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))),
      0 < H ∧ 0 < c ∧ 0 < coef ∧ ∀ T : ℕ,
        Runs M (natBits T)
          (natBits (PellGateParameters.denominator (PellGateParameters.firstIndex T)) ++
            natBits (PellGridTable.tablePrecision (PellGateParameters.firstIndex T)))
          (coef * sizeBudget H c T) (coef * sizeBudget H c T) := by
  obtain ⟨qF, cF, F, hcF, hF⟩ := PaidPellFirstIndex.raw_firstIndex_polynomial
  obtain ⟨qP, H, c, cP, P, hH, hc, hcP, hP⟩ := PaidPellGridParameters.raw_parameters
  let coef := cF + cP + 1
  refine ⟨(qF + 1) + qP, H, c, coef, @composeMachine qF qP F P, hH, hc,
    by dsimp [coef]; omega, ?_⟩
  intro T
  let A := sizeBudget H c T
  have hf : (1 + T) ^ 10 ≤ A := by dsimp [A, sizeBudget]; omega
  have hp : PaidPellGridParameters.sizeBudget H c (PellGateParameters.firstIndex T) ≤ A :=
    (PellParameterResourceMonotonicity.sizeBudget_mono H c (PellGateParameters.firstIndex_le T)).trans
      (by dsimp [A, sizeBudget]; omega)
  have hrF := runs_mono (hF T) (Nat.mul_le_mul_left cF hf) (Nat.mul_le_mul_left cF hf)
  have hrP := runs_mono (hP (PellGateParameters.firstIndex T))
    (Nat.mul_le_mul_left cP hp) (Nat.mul_le_mul_left cP hp)
  have hpos : 1 ≤ A := by dsimp [A, sizeBudget]; omega
  have ht : cF * A + cP * A + 1 ≤ coef * A := by dsimp [coef]; nlinarith only [hpos]
  exact compose_runs F P (natBits T) (natBits (PellGateParameters.firstIndex T)) _
    _ _ _ _ _ _ hrF hrP ht (by change cF * A ≤ coef * A; omega) (by change cP * A ≤ coef * A; omega)

theorem selected_denominator_bounds (T : ℕ) (hT : 0 < T) :
    T ≤ PellGateParameters.denominator (PellGateParameters.firstIndex T) ∧
    PellGateParameters.denominator (PellGateParameters.firstIndex T) < 3 * T :=
  PellGateParameters.firstIndex_size T hT

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchParameters
