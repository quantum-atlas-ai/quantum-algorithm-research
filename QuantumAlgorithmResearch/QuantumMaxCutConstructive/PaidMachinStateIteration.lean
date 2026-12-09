import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateResources
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MachinStateSize
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFixedSuffix
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! Runtime iteration of the actual complete Machin State body.

The fixed initial State is physically appended to the supplied binary count.
Only the count remains an input of the resulting machine. Polynomial count
bounds retain the original unreduced accumulator and both growing counters.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateIteration

def bodyFee (base coef : ℕ) (s : RedundantMachinRecurrence.State) : ℕ :=
  coef * PaidMachinStateResources.sizeBudget base (PaidMachinStateStep.encode s).length
def budgetBase (base : ℕ) (hb : 0 < base) (coef n : ℕ) (s : RedundantMachinRecurrence.State) : ℕ :=
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase PaidMachinStateStep.encode (RedundantMachinRecurrence.advance base hb) (bodyFee base coef) n s
def initialBudget (base : ℕ) (hb : 0 < base) (coef n : ℕ) : ℕ :=
  budgetBase base hb coef n (RedundantMachinRecurrence.initial base hb)

theorem raw_iterates (base : ℕ) (hb : 0 < base) :
    ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
      ∀ n (s : RedundantMachinRecurrence.State),
        Runs N (natBits n ++ framed (PaidMachinStateStep.encode s))
          (PaidMachinStateStep.encode ((RedundantMachinRecurrence.advance base hb)^[n] s))
          (C * (budgetBase base hb coef n s) ^ 2)
          (C * (budgetBase base hb coef n s) ^ 2) := by
  obtain ⟨q, coef, M, hc, hM⟩ := PaidMachinStateResources.raw_step base hb
  obtain ⟨r, N, C, hC, hN⟩ := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.uniform_iterates M PaidMachinStateStep.encode
    (RedundantMachinRecurrence.advance base hb) (bodyFee base coef) (bodyFee base coef) hM
  exact ⟨r, coef, C, N, hc, hC, hN⟩

def polynomialBudget (base coef b n : ℕ) : ℕ :=
  let W := MachinStateSize.lengthBound b n
  1 + (2 * n + 2 + 3 * W) + n + W +
    n * (coef * PaidMachinStateResources.sizeBudget base W) + n * W

theorem initial_budget_bound (base : ℕ) (hb : 0 < base) {b : ℕ}
    (hbase : base ≤ 2 ^ b) (coef n : ℕ) :
    initialBudget base hb coef n ≤ polynomialBudget base coef b n := by
  let W := MachinStateSize.lengthBound b n
  have hfinal : (PaidMachinStateStep.encode ((RedundantMachinRecurrence.advance base hb)^[n] (RedundantMachinRecurrence.initial base hb))).length ≤ W :=
    MachinStateSize.run_length_bound hb hbase n
  have hinit : (PaidMachinStateStep.encode (RedundantMachinRecurrence.initial base hb)).length ≤ W :=
    MachinStateSize.run_trajectory_length_bound hb hbase (j := 0) (L := n) (by omega)
  have hinput : (natBits n ++ framed (PaidMachinStateStep.encode (RedundantMachinRecurrence.initial base hb))).length ≤ 2 * n + 2 + 3 * W := by
    have hn := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le n
    have hf := MachinStateSize.framed_length_bound (PaidMachinStateStep.encode (RedundantMachinRecurrence.initial base hb))
    simp only [List.length_append, natBits_length]
    omega
  have htime := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le (RedundantMachinRecurrence.advance base hb) (bodyFee base coef)
    n (RedundantMachinRecurrence.initial base hb) (coef * PaidMachinStateResources.sizeBudget base W)
    (by
      intro j hj
      have hw := MachinStateSize.run_trajectory_length_bound hb hbase (j := j) (L := n) (Nat.le_of_lt hj)
      change (PaidMachinStateStep.encode ((RedundantMachinRecurrence.advance base hb)^[j] (RedundantMachinRecurrence.initial base hb))).length ≤ W at hw
      exact Nat.mul_le_mul_left coef (PaidMachinStateResources.sizeBudget_mono base hw))
  have hwidth := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le (RedundantMachinRecurrence.advance base hb)
    (fun s => (PaidMachinStateStep.encode s).length) n (RedundantMachinRecurrence.initial base hb) W
    (by
      intro j hj
      exact MachinStateSize.run_trajectory_length_bound hb hbase (j := j) (L := n) (Nat.le_of_lt hj))
  unfold initialBudget budgetBase Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase polynomialBudget
  change _ ≤ 1 + (2 * n + 2 + 3 * W) + n + W +
    n * (coef * PaidMachinStateResources.sizeBudget base W) + n * W
  omega

/-- The initial framed state is produced by a real fixed-suffix program. The
sole runtime input of this machine is literally natBits n. -/
theorem raw_counted_states (base : ℕ) (hb : 0 < base) :
    ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
      ∀ n : ℕ, Runs N (natBits n) (PaidMachinStateStep.encode (RedundantMachinRecurrence.expected base n hb))
        (C * (initialBudget base hb coef n) ^ 2)
        (C * (initialBudget base hb coef n) ^ 2) := by
  obtain ⟨rL, coef, CL, L, hc, hCL, hL⟩ := raw_iterates base hb
  obtain ⟨rP, CP, P, hCP, hP⟩ := PaidFixedSuffix.raw_append
    (framed (PaidMachinStateStep.encode (RedundantMachinRecurrence.initial base hb)))
  let C := CP + CL + 1
  refine ⟨(rP + 1) + rL, coef, C, @composeMachine rP rL P L, hc, by dsimp [C]; omega, ?_⟩
  intro n
  let B := initialBudget base hb coef n
  have hi : 1 + (natBits n).length ≤ B := by
    unfold B initialBudget budgetBase Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase
    simp only [List.length_append]
    omega
  have hi2 := Nat.pow_le_pow_left hi 2
  have hB : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (by omega)
  have hP' := hP (natBits n)
  have hL' := hL n (RedundantMachinRecurrence.initial base hb)
  have he : PaidMachinStateStep.encode ((RedundantMachinRecurrence.advance base hb)^[n] (RedundantMachinRecurrence.initial base hb)) =
      PaidMachinStateStep.encode (RedundantMachinRecurrence.expected base n hb) :=
    congrArg PaidMachinStateStep.encode (RedundantMachinRecurrence.run_eq_expected base n hb)
  rw [he] at hL'
  have htime : CP * (1 + (natBits n).length) ^ 2 + CL * B ^ 2 + 1 ≤ C * B ^ 2 := by
    have hp := Nat.mul_le_mul_left CP hi2
    dsimp only [C]
    nlinarith only [hp, hB]
  exact compose_runs P L (natBits n)
    (natBits n ++ framed (PaidMachinStateStep.encode (RedundantMachinRecurrence.initial base hb)))
    (PaidMachinStateStep.encode (RedundantMachinRecurrence.expected base n hb))
    _ _ _ _ _ _ hP' hL' htime
    (by change CP * (1 + (natBits n).length) ^ 2 ≤ C * B ^ 2; omega)
    (by change CL * B ^ 2 ≤ C * B ^ 2; omega)

theorem bounded_counted_states (base : ℕ) (hb : 0 < base) :
    ∃ (r coef C : ℕ) (N : TM0.Machine Symbol (Fin (r + 1))), 0 < coef ∧ 0 < C ∧
      ∀ b n : ℕ, base ≤ 2 ^ b →
        Runs N (natBits n) (PaidMachinStateStep.encode (RedundantMachinRecurrence.expected base n hb))
          (C * (polynomialBudget base coef b n) ^ 2)
          (C * (polynomialBudget base coef b n) ^ 2) := by
  obtain ⟨r, coef, C, N, hc, hC, hN⟩ := raw_counted_states base hb
  refine ⟨r, coef, C, N, hc, hC, ?_⟩
  intro b n hvb
  have h := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (initial_budget_bound base hb hvb coef n) 2)
  exact runs_mono (hN n) h h

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateIteration
