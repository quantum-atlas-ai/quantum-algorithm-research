import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellParameters
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecision
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGridTable
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Original denominator and certified precision from the actual runtime index.
The Pell denominator machine feeds its real output to the precision machine;
both the original q word and its computed precision are returned physically.
Selecting the index from a graph/accuracy threshold remains outside this ABI.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellGridParameters

def sizeBudget (H c k : ℕ) : ℕ :=
  PaidPellParameters.sizeBudget H k + PaidPellPrecision.sizeBudget c (PellRuntimeData.width k) + 1

theorem raw_parameters :
    ∃ (q H c coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))),
      0 < H ∧ 0 < c ∧ 0 < coef ∧ ∀ k : ℕ,
        Runs M (natBits k)
          (natBits (PellGateParameters.denominator k) ++ natBits (PellGridTable.tablePrecision k))
          (coef * sizeBudget H c k) (coef * sizeBudget H c k) := by
  obtain ⟨qP, H, cP, P, hH, hcP, hP⟩ := PaidPellParameters.raw_denominator
  obtain ⟨qS, c, cS, S, hc, hcS, hS⟩ := PaidPellPrecision.raw_parameters
  let coef := cP + cS + 1
  refine ⟨(qP + 1) + qS, H, c, coef, @composeMachine qP qS P S, hH, hc,
    by dsimp [coef]; omega, ?_⟩
  intro k
  let T := sizeBudget H c k
  have hq : (natBits (PellGateParameters.denominator k)).length ≤ PellRuntimeData.width k := by
    have h := PellRuntimeData.encode_pair_length k
    simp only [PellRuntimeData.encode, List.length_append] at h
    change (natBits (PellGateParameters.pair k).2).length ≤ _
    exact (Nat.le_add_left _ _).trans h
  have hp : PaidPellParameters.sizeBudget H k ≤ T := by dsimp [T, sizeBudget]; omega
  have hs : PaidPellPrecision.sizeBudget c (natBits (PellGateParameters.denominator k)).length ≤ T := by
    have h := PaidPellPrecision.sizeBudget_mono c hq
    exact h.trans (by dsimp [T, sizeBudget]; omega)
  have hpos : 1 ≤ T := by dsimp [T, sizeBudget]; omega
  have hrP := runs_mono (hP k) (Nat.mul_le_mul_left cP hp) (Nat.mul_le_mul_left cP hp)
  have hrS := runs_mono (hS (PellGateParameters.denominator k) (PellGateParameters.positive_and_range k).1)
    (Nat.mul_le_mul_left cS hs) (Nat.mul_le_mul_left cS hs)
  have ht : cP * T + cS * T + 1 ≤ coef * T := by dsimp only [coef]; nlinarith only [hpos]
  exact compose_runs P S (natBits k) (natBits (PellGateParameters.denominator k))
    (natBits (PellGateParameters.denominator k) ++ natBits (PellGridTable.tablePrecision k))
    _ _ _ _ _ _ hrP hrS ht (by change cP * T ≤ coef * T; omega)
    (by change cS * T ≤ coef * T; omega)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellGridParameters
