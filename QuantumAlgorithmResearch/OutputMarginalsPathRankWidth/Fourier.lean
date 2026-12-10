import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The finite Walsh expansion used in N22, equations (1) and (2). -/

namespace QuantumAlgorithmResearch.OutputMarginalsPathRankWidth

open scoped BigOperators ComplexConjugate

abbrev Bit := ZMod 2
abbrev Bits (V : Type*) := V → Bit

/-- The nontrivial additive character of a single binary coordinate. -/
def bitSign (K : Type*) [Ring K] (x : Bit) : K :=
  if x = 0 then 1 else -1

/-- Every bit cancels itself. -/
@[simp] theorem bit_add_self (x : Bit) : x + x = 0 := by
  fin_cases x <;> decide

/-- Binary values are zero or one. -/
theorem bit_zero_or_one (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The binary character turns addition into multiplication. -/
theorem bitSign_add (K : Type*) [Ring K] (x y : Bit) :
    bitSign K (x + y) = bitSign K x * bitSign K y := by
  rcases bit_zero_or_one x with rfl | rfl <;> rcases bit_zero_or_one y with rfl | rfl <;>
    simp [bitSign]

/-- Character of a binary sum is the product of its characters. -/
theorem bitSign_sum {V K : Type*} [CommRing K] (s : Finset V) (d : V → Bit) :
    bitSign K (∑ i ∈ s, d i) = ∏ i ∈ s, bitSign K (d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [bitSign]
  | insert i s hi ih => simp [hi, ih, bitSign_add]

/-- The binary character on a vector, with output label `y`. -/
def walsh {R : Type*} [Fintype R] (K : Type*) [CommRing K] (y t : Bits R) : K :=
  ∏ i, bitSign K (y i * t i)

/-- Multiplication of Walsh characters adds their argument vectors. -/
theorem walsh_add {R K : Type*} [Fintype R] [CommRing K] (y t s : Bits R) :
    walsh K y (t + s) = walsh K y t * walsh K y s := by
  simp only [walsh, ← Finset.prod_mul_distrib, Pi.add_apply, mul_add, bitSign_add]

/-- Summing the Walsh character over a whole set of output bits implements its kernel constraint. -/
theorem sum_walsh {R K : Type*} [Fintype R] [DecidableEq R] [CommRing K] (t : Bits R) :
    (∑ y : Bits R, walsh K y t) = if t = 0 then (2 : K) ^ Fintype.card R else 0 := by
  classical
  unfold walsh
  rw [← Fintype.prod_sum (fun (i : R) (b : Bit) => bitSign K (b * t i))]
  have h (i : R) : (∑ b : Bit, bitSign K (b * t i)) = if t i = 0 then 2 else 0 := by
    change (∑ b : Fin 2, bitSign K ((show Bit from b) * t i)) = _
    rw [Fin.sum_univ_two]
    have h0 : (0 : Fin 2) = (0 : Bit) := rfl
    have h1 : (1 : Fin 2) = (1 : Bit) := rfl
    rcases bit_zero_or_one (t i) with hi | hi
    · simpa [bitSign, hi, h0, h1] using (one_add_one_eq_two : (1 : K) + 1 = 2)
    · simp [bitSign, hi, h0, h1]
  simp only [h]
  split_ifs with ht
  · simp [ht]
  · obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra! hn
      exact ht (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Unnormalized sum over the two path copies, indexed by binary difference. -/
def correlationSum {V K : Type*} [Fintype V] [DecidableEq V] [CommRing K]
    (phase inversePhase : Bits V → K) (d : Bits V) : K :=
  ∑ x, phase x * inversePhase (x + d)

/-- Expansion of prefix marginal probabilities by binary character orthogonality. -/
theorem marginal_fourier {V O U K : Type*} [Fintype V] [Fintype O] [Fintype U]
    [DecidableEq V] [DecidableEq U]
    [CommRing K] (obs : Bits V →+ Bits O) (unobs : Bits V →+ Bits U)
    (phase inversePhase : Bits V → K) (v : Bits O) :
    (∑ y : Bits U,
      (∑ x, phase x * walsh K v (obs x) * walsh K y (unobs x)) *
      (∑ x, inversePhase x * walsh K v (obs x) * walsh K y (unobs x))) =
    (2 : K) ^ Fintype.card U *
      ∑ d, if unobs d = 0 then walsh K v (obs d) * correlationSum phase inversePhase d
        else 0 := by
  classical
  conv_lhs =>
    enter [2, y]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  have combine (x z : Bits V) (y : Bits U) :
      (phase x * walsh K v (obs x) * walsh K y (unobs x)) *
        (inversePhase z * walsh K v (obs z) * walsh K y (unobs z)) =
      (walsh K v (obs (x + z)) * (phase x * inversePhase z)) *
        walsh K y (unobs (x + z)) := by
    rw [map_add, map_add, walsh_add, walsh_add]
    ring
  simp only [combine, ← Finset.mul_sum, sum_walsh]
  have translate (x : Bits V) : Function.Bijective (fun d : Bits V => x + d) :=
    (Equiv.addLeft x).bijective
  have cancel (x d : Bits V) : x + (x + d) = d := by
    ext i
    simp [← add_assoc]
  conv_lhs =>
    enter [2, x]
    rw [← Fintype.sum_bijective (fun d : Bits V => x + d) (translate x) _ _ (fun _ => rfl)]
    simp only [cancel]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, correlationSum]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs <;> simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

/-- Walsh factors are real, so conjugation only acts on the phase in the second copy. -/
theorem conj_walsh {R : Type*} [Fintype R] (y t : Bits R) :
    conj (walsh ℂ y t) = walsh ℂ y t := by
  simp only [walsh, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  unfold bitSign
  split <;> simp

/-- Born prefix marginal for a shared path amplitude with common normalization. -/
def prefixProbability {V O U : Type*} [Fintype V] [Fintype O] [Fintype U]
    [DecidableEq V] [DecidableEq U]
    (obs : Bits V →+ Bits O) (unobs : Bits V →+ Bits U)
    (phase : Bits V → ℂ) (κ : ℂ) (v : Bits O) : ℂ :=
  ∑ y : Bits U, κ * (∑ x, phase x * walsh ℂ v (obs x) * walsh ℂ y (unobs x)) *
    conj (κ * (∑ x, phase x * walsh ℂ v (obs x) * walsh ℂ y (unobs x)))

/-- The shared path probability equals the scaled sum of correlations on the suffix kernel. -/
theorem prefixProbability_fourier {V O U : Type*} [Fintype V] [Fintype O] [Fintype U]
    [DecidableEq V] [DecidableEq U]
    (obs : Bits V →+ Bits O) (unobs : Bits V →+ Bits U)
    (phase : Bits V → ℂ) (κ : ℂ) (v : Bits O) :
    prefixProbability obs unobs phase κ v =
      (κ * conj κ * (2 : ℂ) ^ Fintype.card U) *
        ∑ d, if unobs d = 0 then walsh ℂ v (obs d) * correlationSum phase (conj ∘ phase) d
          else 0 := by
  unfold prefixProbability
  simp only [map_mul, map_sum, conj_walsh]
  conv_lhs =>
    enter [2, y]
    rw [mul_mul_mul_comm]
  rw [← Finset.mul_sum, marginal_fourier, ← mul_assoc]
  rfl

end QuantumAlgorithmResearch.OutputMarginalsPathRankWidth
