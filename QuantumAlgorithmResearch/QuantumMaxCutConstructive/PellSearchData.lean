import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellRuntimeData
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter

/-! Four original natural fields for the threshold-stopping Pell search.
The transition stutters after crossing; its finite iteration is exactly the
original fuelled search, including threshold zero. Resource bounds are in the
numerical threshold, not its binary input length. These data do not themselves
produce an initialized tape or a machine execution. -/
set_option autoImplicit false

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSearchData

structure State where
  threshold : ℕ
  index : ℕ
  first : ℕ
  second : ℕ
  deriving DecidableEq

def encode (x : State) : Bits :=
  natBits x.threshold ++ (natBits x.index ++ (natBits x.first ++ natBits x.second))
def step (x : State) : State :=
  if x.threshold ≤ x.second then x
  else ⟨x.threshold, x.index + 1, x.first + 2 * x.second, x.first + x.second⟩
def stateAt (T k : ℕ) : State :=
  ⟨T, k, (PellGateParameters.pair k).1, (PellGateParameters.pair k).2⟩
def seed (T : ℕ) : State := stateAt T 0

theorem step_of_crossed (x : State) (h : x.threshold ≤ x.second) : step x = x :=
  if_pos h
theorem step_of_lt (x : State) (h : x.second < x.threshold) :
    step x = ⟨x.threshold, x.index + 1, x.first + 2 * x.second, x.first + x.second⟩ :=
  if_neg (by omega)

theorem step_stateAt (T k : ℕ) : step (stateAt T k) =
    if T ≤ PellGateParameters.denominator k then stateAt T k else stateAt T (k + 1) := by
  unfold step stateAt PellGateParameters.denominator
  split_ifs <;> rfl

theorem search_stutter (T k n : ℕ) (h : T ≤ PellGateParameters.denominator k) :
    PellGateParameters.search T n k = k := by
  cases n with
  | zero => rfl
  | succ n => simp only [PellGateParameters.search, if_pos h]

theorem iterate_stateAt (T n k : ℕ) :
    (step^[n]) (stateAt T k) = stateAt T (PellGateParameters.search T n k) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, step_stateAt]
    by_cases h : T ≤ PellGateParameters.denominator k
    · rw [if_pos h, ih, search_stutter T k n h]
      simp only [PellGateParameters.search, if_pos h]
    · rw [if_neg h, ih]
      simp only [PellGateParameters.search, if_neg h]

theorem iterate_seed (T : ℕ) :
    (step^[T]) (seed T) = stateAt T (PellGateParameters.firstIndex T) :=
  iterate_stateAt T T 0

theorem final_index (T : ℕ) : ((step^[T]) (seed T)).index = PellGateParameters.firstIndex T := by
  rw [iterate_seed]; rfl
theorem final_denominator (T : ℕ) :
    ((step^[T]) (seed T)).second = PellGateParameters.denominator (PellGateParameters.firstIndex T) := by
  rw [iterate_seed]; rfl
theorem zero_index : ((step^[0]) (seed 0)).index = 0 := rfl
theorem final_size (T : ℕ) (hT : 0 < T) :
    T ≤ ((step^[T]) (seed T)).second ∧ ((step^[T]) (seed T)).second < 3 * T := by
  rw [final_denominator]
  exact PellGateParameters.firstIndex_size T hT

def width (T : ℕ) : ℕ := 12 * T + 8
def bodyCost (H : ℕ) (x : State) : ℕ := H * (1 + (encode x).length) ^ 4
def sizeBase (H T : ℕ) : ℕ :=
  let W := width T
  1 + (8 * T + 26) + T + W + T * (H * (1 + W) ^ 4) + T * W

theorem stateAt_length_bound (T k : ℕ) : (encode (stateAt T k)).length ≤ 2 * T + 10 * k + 8 := by
  have hT := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le T
  have hk := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le k
  have hp := PellRuntimeData.encode_pair_length k
  simp only [PellRuntimeData.encode, List.length_append] at hp
  simp only [encode, stateAt, List.length_append, natBits_length] at hp ⊢
  omega

theorem trajectory_length_bound {n T : ℕ} (hn : n ≤ T) :
    (encode ((step^[n]) (seed T))).length ≤ width T := by
  rw [show seed T = stateAt T 0 from rfl, iterate_stateAt]
  have hk := (PellGateParameters.search_bounds T n 0).2
  have he := stateAt_length_bound T (PellGateParameters.search T n 0)
  unfold width
  omega

theorem input_length_bound (T : ℕ) :
    (natBits T ++ framed (encode (seed T))).length ≤ 8 * T + 26 := by
  have hT := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le T
  have hs : (encode (seed T)).length ≤ 2 * T + 8 := by
    simpa only [seed, Nat.mul_zero, Nat.add_zero] using stateAt_length_bound T 0
  have hf := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le (encode (seed T)).length
  simp only [List.length_append, framed, natBits_length] at ⊢
  omega

theorem budgetBase_bound (H T : ℕ) :
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase encode step (bodyCost H) T (seed T) ≤ sizeBase H T := by
  have hi := input_length_bound T
  have ho := trajectory_length_bound (T := T) (n := T) le_rfl
  have ht := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le step (bodyCost H) T (seed T)
    (H * (1 + width T) ^ 4) (by
      intro j hj
      exact Nat.mul_le_mul_left H (Nat.pow_le_pow_left
        (Nat.add_le_add_left (trajectory_length_bound (Nat.le_of_lt hj)) 1) 4))
  have hw := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.trajectorySum_le step (fun x => (encode x).length) T (seed T)
    (width T) (by intro j hj; exact trajectory_length_bound (Nat.le_of_lt hj))
  dsimp only [Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase, sizeBase]
  omega

theorem sizeBase_polynomial (H T : ℕ) :
    sizeBase H T ≤ (1000000 * (H + 1)) * (1 + T) ^ 5 := by
  let u := 1 + T
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hT : T ≤ u := by dsimp [u]; omega
  have hW : width T ≤ 12 * u := by dsimp [width, u]; omega
  have hI : 8 * T + 26 ≤ 26 * u := by dsimp [u]; omega
  have hWP : 1 + width T ≤ 13 * u := by omega
  have hbody : T * (H * (1 + width T) ^ 4) ≤ u * (H * (13 * u) ^ 4) := by gcongr
  have hwidth : T * width T ≤ u * (12 * u) := Nat.mul_le_mul hT hW
  have hsum : sizeBase H T ≤ 1 + 26 * u + u + 12 * u +
      u * (H * (13 * u) ^ 4) + u * (12 * u) := by
    dsimp only [sizeBase]
    omega
  have h1 : u ≤ u ^ 5 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < u) (by decide : 1 ≤ 5)
  have h2 : u ^ 2 ≤ u ^ 5 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5)
  have he : u * (H * (13 * u) ^ 4) = 28561 * H * u ^ 5 := by ring
  rw [he] at hsum
  change sizeBase H T ≤ (1000000 * (H + 1)) * u ^ 5
  nlinarith only [hsum, h1, h2, hu, Nat.zero_le (H * u ^ 5), Nat.zero_le (u ^ 5)]

/-- The canonical loop's squared base is bounded by a fixed tenth power in
the numerical threshold. No logarithmic-threshold bound is claimed. -/
theorem squared_budget_bound (H T : ℕ) :
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase encode step (bodyCost H) T (seed T)) ^ 2 ≤
      (1000000 * (H + 1)) ^ 2 * (1 + T) ^ 10 := by
  have h := Nat.pow_le_pow_left ((budgetBase_bound H T).trans (sizeBase_polynomial H T)) 2
  convert h using 1
  ring

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSearchData
