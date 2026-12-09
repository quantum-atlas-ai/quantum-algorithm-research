import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchStep
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellSearchIndexProjection
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! Actual first-crossing Pell index from the original threshold word.
The runtime threshold initializes both counter and state through real tape
copying and framing. The comparison/branch body stutters after crossing.
All costs are polynomial in numerical threshold, not its input bit length.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellFirstIndex

def stateBudget (H T : ℕ) : ℕ :=
  (PellSearchData.sizeBase H T) ^ 2 + (2 * T + 2) ^ 6 + 1
def sizeBudget (H T : ℕ) : ℕ := stateBudget H T + (1 + PellSearchData.width T) ^ 4 + 1
def polynomialCoefficient (H : ℕ) : ℕ := (1000000 * (H + 1)) ^ 2 + 28627

theorem sizeBudget_polynomial (H T : ℕ) :
    sizeBudget H T ≤ polynomialCoefficient H * (1 + T) ^ 10 := by
  let u := 1 + T
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hbase := Nat.pow_le_pow_left (PellSearchData.sizeBase_polynomial H T) 2
  have hbase' : (PellSearchData.sizeBase H T) ^ 2 ≤
      (1000000 * (H + 1)) ^ 2 * u ^ 10 := by
    convert hbase using 1
    dsimp [u]
    ring
  have h6 : u ^ 6 ≤ u ^ 10 := Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ 10)
  have h4 : u ^ 4 ≤ u ^ 10 := Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 10)
  have h1 : 1 ≤ u ^ 10 := Nat.one_le_pow 10 _ hu
  have hp : (2 * T + 2) ^ 6 ≤ 64 * u ^ 10 := by
    calc
      _ = 64 * u ^ 6 := by dsimp [u]; ring
      _ ≤ _ := Nat.mul_le_mul_left 64 h6
  have hw : 1 + PellSearchData.width T ≤ 13 * u := by dsimp [PellSearchData.width, u]; omega
  have hwp := Nat.pow_le_pow_left hw 4
  have hw' : (1 + PellSearchData.width T) ^ 4 ≤ 28561 * u ^ 10 := by
    calc
      _ ≤ (13 * u) ^ 4 := hwp
      _ = 28561 * u ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 28561 h4
  dsimp only [sizeBudget, stateBudget, polynomialCoefficient]
  change _ ≤ ((1000000 * (H + 1)) ^ 2 + 28627) * u ^ 10
  nlinarith only [hbase', hp, hw', h1]

theorem raw_state :
    ∃ (q H coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < H ∧ 0 < coef ∧
      ∀ T : ℕ, Runs M (natBits T)
        (PellSearchData.encode (PellSearchData.stateAt T (PellGateParameters.firstIndex T)))
        (coef * stateBudget H T) (coef * stateBudget H T) := by
  obtain ⟨qB, H, B, hH, hB⟩ := PaidPellSearchStep.raw_step
  obtain ⟨qL, L, C, hC, hL⟩ := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.uniform_iterates B PellSearchData.encode
    PellSearchData.step (PellSearchData.bodyCost H) (PellSearchData.bodyCost H) hB
  obtain ⟨qF, cF, F, hcF, hF⟩ := PaidPellSearchInput.raw_prepare
  let coef := cF + C + 1
  refine ⟨(qF + 1) + qL, H, coef, @composeMachine qF qL F L, hH,
    by dsimp [coef]; omega, ?_⟩
  intro T
  let A := stateBudget H T
  have hi : 1 + (natBits T).length ≤ 2 * T + 2 := by
    have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le T
    simp only [natBits_length]
    omega
  have h36 : (2 * T + 2) ^ 3 ≤ (2 * T + 2) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6)
  have hp : (1 + (natBits T).length) ^ 3 ≤ A :=
    (Nat.pow_le_pow_left hi 3).trans (h36.trans (by dsimp [A, stateBudget]; omega))
  have hf := runs_mono (hF T) (Nat.mul_le_mul_left cF hp) (Nat.mul_le_mul_left cF hp)
  have hl := hL T (PellSearchData.seed T)
  rw [PellSearchData.iterate_seed] at hl
  have hb := Nat.pow_le_pow_left (PellSearchData.budgetBase_bound H T) 2
  have hb' : _ ≤ A := hb.trans (by dsimp [A, stateBudget]; omega)
  have hr := runs_mono hl (Nat.mul_le_mul_left C hb') (Nat.mul_le_mul_left C hb')
  have hpos : 1 ≤ A := by dsimp [A, stateBudget]; omega
  have ht : cF * A + C * A + 1 ≤ coef * A := by dsimp [coef]; nlinarith only [hpos]
  exact compose_runs F L (natBits T) (natBits T ++ framed (PellSearchData.encode (PellSearchData.seed T)))
    (PellSearchData.encode (PellSearchData.stateAt T (PellGateParameters.firstIndex T)))
    _ _ _ _ _ _ hf hr ht (by change cF * A ≤ coef * A; omega) (by change C * A ≤ coef * A; omega)

theorem raw_firstIndex :
    ∃ (q H coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < H ∧ 0 < coef ∧
      ∀ T : ℕ, Runs M (natBits T) (natBits (PellGateParameters.firstIndex T))
        (coef * sizeBudget H T) (coef * sizeBudget H T) := by
  obtain ⟨qS, H, cS, S, hH, hcS, hS⟩ := raw_state
  obtain ⟨qP, cP, P, hcP, hP⟩ := PaidPellSearchIndexProjection.raw_index
  let coef := cS + cP + 1
  refine ⟨(qS + 1) + qP, H, coef, @composeMachine qS qP S P, hH,
    by dsimp [coef]; omega, ?_⟩
  intro T
  let A := sizeBudget H T
  have hs : stateBudget H T ≤ A := by dsimp [A, sizeBudget]; omega
  have hlen : (PellSearchData.encode (PellSearchData.stateAt T (PellGateParameters.firstIndex T))).length ≤
      PellSearchData.width T := by
    have h := PellSearchData.trajectory_length_bound (T := T) (n := T) le_rfl
    simpa only [PellSearchData.iterate_seed] using h
  have hp : (1 + (PellSearchData.encode (PellSearchData.stateAt T (PellGateParameters.firstIndex T))).length) ^ 4 ≤ A :=
    (Nat.pow_le_pow_left (Nat.add_le_add_left hlen 1) 4).trans (by dsimp [A, sizeBudget]; omega)
  have hrS := runs_mono (hS T) (Nat.mul_le_mul_left cS hs) (Nat.mul_le_mul_left cS hs)
  have hrP := runs_mono (hP (PellSearchData.stateAt T (PellGateParameters.firstIndex T)))
    (Nat.mul_le_mul_left cP hp) (Nat.mul_le_mul_left cP hp)
  have hpos : 1 ≤ A := by dsimp [A, sizeBudget]; omega
  have ht : cS * A + cP * A + 1 ≤ coef * A := by dsimp [coef]; nlinarith only [hpos]
  exact compose_runs S P (natBits T)
    (PellSearchData.encode (PellSearchData.stateAt T (PellGateParameters.firstIndex T)))
    (natBits (PellGateParameters.firstIndex T)) _ _ _ _ _ _ hrS hrP ht
    (by change cS * A ≤ coef * A; omega) (by change cP * A ≤ coef * A; omega)

/-- The original exact first-crossing rule, with one fixed numerical tenth
power allowance and no supplied comparison, seed, index or execution. -/
theorem raw_firstIndex_polynomial :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ T : ℕ, Runs M (natBits T) (natBits (PellGateParameters.firstIndex T))
        (coef * (1 + T) ^ 10) (coef * (1 + T) ^ 10) := by
  obtain ⟨q, H, c, M, hH, hc, hM⟩ := raw_firstIndex
  refine ⟨q, c * polynomialCoefficient H, M, Nat.mul_pos hc (by unfold polynomialCoefficient; omega), ?_⟩
  intro T
  have h := Nat.mul_le_mul_left c (sizeBudget_polynomial H T)
  rw [← Nat.mul_assoc] at h
  exact runs_mono (hM T) h h

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellFirstIndex
