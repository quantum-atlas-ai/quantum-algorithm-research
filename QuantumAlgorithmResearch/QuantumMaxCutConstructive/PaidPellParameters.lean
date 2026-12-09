import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellStep
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPairSecond
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedSuffix
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! The original Pell pair and denominator from the sole runtime index.
The fixed seed and its framing are physically appended, the actual body runs
under the binary counter, and the denominator is physically projected.
This does not yet select the index from an approximation threshold.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellParameters

def sizeBudget (H k : ℕ) : ℕ :=
  (PellRuntimeData.sizeBase H k) ^ 2 + (1 + PellRuntimeData.width k) ^ 4 + 1

theorem raw_pair :
    ∃ (q H coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < H ∧ 0 < coef ∧
      ∀ k : ℕ, Runs M (natBits k) (PellRuntimeData.encode (PellGateParameters.pair k))
        (coef * (PellRuntimeData.sizeBase H k) ^ 2)
        (coef * (PellRuntimeData.sizeBase H k) ^ 2) := by
  obtain ⟨qB, H, B, hH, hB⟩ := PaidPellStep.raw_step
  have hb : ∀ x : ℕ × ℕ, Runs B (PellRuntimeData.encode x) (PellRuntimeData.encode (PellRuntimeData.step x))
      (PellRuntimeData.bodyCost H x) (PellRuntimeData.bodyCost H x) := fun x => hB x.1 x.2
  obtain ⟨qL, L, C, hC, hL⟩ := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.uniform_iterates B PellRuntimeData.encode
    PellRuntimeData.step (PellRuntimeData.bodyCost H) (PellRuntimeData.bodyCost H) hb
  obtain ⟨qF, cF, F, hcF, hF⟩ := PaidFixedSuffix.raw_append (framed (PellRuntimeData.encode PellRuntimeData.seed))
  let coef := cF + C + 1
  refine ⟨(qF + 1) + qL, H, coef, @composeMachine qF qL F L, hH, by dsimp [coef]; omega, ?_⟩
  intro k
  let T := (PellRuntimeData.sizeBase H k) ^ 2
  have hi : 1 + (natBits k).length ≤ PellRuntimeData.sizeBase H k := by
    have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le k
    simp only [natBits_length]
    dsimp only [PellRuntimeData.sizeBase, PellRuntimeData.width]
    omega
  have hpos : 1 ≤ T := Nat.one_le_pow 2 _ (by
    dsimp only [PellRuntimeData.sizeBase, PellRuntimeData.width]; omega)
  have hs := Nat.mul_le_mul_left cF (Nat.pow_le_pow_left hi 2)
  have hf := runs_mono (hF (natBits k)) hs hs
  have hl := hL k PellRuntimeData.seed
  rw [PellRuntimeData.iterate_eq_pair] at hl
  have hcost := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (PellRuntimeData.budgetBase_bound H k) 2)
  have hr := runs_mono hl hcost hcost
  have ht : cF * T + C * T + 1 ≤ coef * T := by dsimp only [coef]; nlinarith only [hpos]
  exact compose_runs F L (natBits k) (natBits k ++ framed (PellRuntimeData.encode PellRuntimeData.seed))
    (PellRuntimeData.encode (PellGateParameters.pair k)) _ _ _ _ _ _ hf hr ht
    (by change cF * T ≤ coef * T; omega) (by change C * T ≤ coef * T; omega)

/-- A fixed actual machine receives only the original index. No Pell pair,
denominator, initialized tape or step execution is supplied. -/
theorem raw_denominator :
    ∃ (q H coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < H ∧ 0 < coef ∧
      ∀ k : ℕ, Runs M (natBits k) (natBits (PellGateParameters.denominator k))
        (coef * sizeBudget H k) (coef * sizeBudget H k) := by
  obtain ⟨qP, H, cP, P, hH, hcP, hP⟩ := raw_pair
  obtain ⟨qS, cS, S, hcS, hS⟩ := PaidNaturalPairSecond.raw_second
  let coef := cP + cS + 1
  refine ⟨(qP + 1) + qS, H, coef, @composeMachine qP qS P S, hH,
    by dsimp [coef]; omega, ?_⟩
  intro k
  let T := sizeBudget H k
  have hp : (PellRuntimeData.sizeBase H k) ^ 2 ≤ T := by dsimp [T, sizeBudget]; omega
  have hs : (1 + (PellRuntimeData.encode (PellGateParameters.pair k)).length) ^ 4 ≤ T := by
    have h := Nat.pow_le_pow_left (Nat.add_le_add_left (PellRuntimeData.encode_pair_length k) 1) 4
    exact h.trans (by dsimp [T, sizeBudget, PellRuntimeData.width]; omega)
  have hpos : 1 ≤ T := by dsimp [T, sizeBudget]; omega
  have hrP := runs_mono (hP k) (Nat.mul_le_mul_left cP hp) (Nat.mul_le_mul_left cP hp)
  have hrS := runs_mono (hS (PellGateParameters.pair k).1 (PellGateParameters.pair k).2)
    (Nat.mul_le_mul_left cS hs) (Nat.mul_le_mul_left cS hs)
  have ht : cP * T + cS * T + 1 ≤ coef * T := by dsimp only [coef]; nlinarith only [hpos]
  exact compose_runs P S (natBits k) (PellRuntimeData.encode (PellGateParameters.pair k))
    (natBits (PellGateParameters.denominator k)) _ _ _ _ _ _ hrP hrS ht
    (by change cP * T ≤ coef * T; omega) (by change cS * T ≤ coef * T; omega)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellParameters
