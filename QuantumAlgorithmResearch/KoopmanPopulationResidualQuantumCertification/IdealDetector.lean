module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.ProjectedModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

The ideal clock and walk preserve total mass on the actual physical
register. The measurement probability follows without a supplied norm
bound or a synthesis-error premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.IdealDetector

open scoped BigOperators
open PhaseEstimation InverseFourier LCUWalk PhysicalDetector ProjectedModes

noncomputable section

private theorem twiddle_norm (d : ℕ) (b : Bool) (k : ℕ) (r : Bits k) :
    Complex.normSq (twiddle d b k r) = 1 := by
  rw [twiddle_eq]
  rw [Complex.normSq_eq_norm_sq, phasor_norm, one_pow]

private theorem hadamard_pair (u v z : ℂ) (hz : Complex.normSq z = 1) :
    (∑ b : Bool, Complex.normSq ((u + sign b*z*v)*(↑((1 : ℝ)/Real.sqrt 2) : ℂ))) =
      Complex.normSq u + Complex.normSq v := by
  have hc : Complex.normSq (↑((1 : ℝ)/Real.sqrt 2) : ℂ) = 1/2 := by
    rw [Complex.normSq_ofReal, ← pow_two, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hv : Complex.normSq (z*v) = Complex.normSq v := by rw [map_mul, hz, one_mul]
  rw [Fintype.sum_bool]
  simp only [map_mul _ _ (↑((1 : ℝ)/Real.sqrt 2) : ℂ), hc, sign, Bool.false_eq_true,
    ite_false, ite_true, one_mul, neg_mul]
  rw [← hv]
  generalize z*v = w
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]
  ring

/-- The inverse Fourier word preserves mass on every clock input. -/
theorem inverse_norm (k : ℕ) (f : Bits k → ℂ) :
    (∑ r, Complex.normSq (inverse k f r)) = ∑ r, Complex.normSq (f r) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (∑ r : Bool × Bits k, Complex.normSq (inverse (k+1) f r)) =
      ∑ r : Bool × Bits k, Complex.normSq (f r)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Fintype.sum_bool]
    have h (r : Bits k) : (∑ b : Bool, Complex.normSq (inverse (k+1) f (b,r))) =
        Complex.normSq (inverse k (fun a => f (false,a)) r) +
        Complex.normSq (inverse k (fun a => f (true,a)) r) :=
      hadamard_pair _ _ _ (twiddle_norm (k+1) true k r)
    simp_rw [h, Finset.sum_add_distrib, ih]
    exact add_comm _ _

private def mass {b : ℕ} {S : Type*} [Fintype S] (f : ClockCircuit.State b S) : ℝ :=
  ∑ r, ∑ j : Fin 8, ∑ s, Complex.normSq (f r j s)

private theorem packed_mass {b : ℕ} {S : Type*} [Fintype S] (f : ClockCircuit.State b S) :
    ‖pack f‖^2 = mass f := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [mass, ← Complex.normSq_eq_norm_sq, Fintype.sum_prod_type]
  rfl

private theorem clock_word {b : ℕ} {V A : Type*} [Fintype A]
    (p : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ)
    (l : List Gate) (f : ClockCircuit.State b (Seed V A)) (r : Bits b) (j : Fin 8) (s : Seed V A) :
    ((l.map ClockCircuit.Instruction.clock).foldl (ClockCircuit.step p x y α) f) r j s =
      execute l (fun t => f t j s) r := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih =>
    exact ih (ClockCircuit.liftGate g f)

private theorem inverse_word_mass {b : ℕ} {V A : Type*} [Fintype V] [Fintype A]
    (p : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ)
    (f : ClockCircuit.State b (Seed V A)) :
    mass (((tape b).map ClockCircuit.Instruction.clock).foldl (ClockCircuit.step p x y α) f) =
      mass f := by
  simp only [mass, clock_word, execute_tape]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => inverse_norm b (fun t => f t j s)

private theorem control_mass {b : ℕ} {V A : Type*} [Fintype V] [Fintype A]
    (p : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ) (hs : |x|+|y| ≤ 3)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1)
    (i : ℕ) (f : ClockCircuit.State b (Seed V A)) :
    mass (ClockCircuit.control i p x y α f) = mass f := by
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← joint_norm, ← joint_norm]
  by_cases h : readBit b r i = true
  · rw [ClockCircuit.control, ite_eq_left h, ← walk_eq p x y α hs hα,
      DoubleReflection.walk_norm _ _ (outputProject_symmetric p x y hs)
        (outputProject_idempotent p x y hs)]
  · rw [ClockCircuit.control, ite_eq_right h]

private theorem controls_mass {b : ℕ} {V A : Type*} [Fintype V] [Fintype A]
    (p : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ) (hs : |x|+|y| ≤ 3)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1)
    (l : List ℕ) (f : ClockCircuit.State b (Seed V A)) :
    mass ((l.map ClockCircuit.Instruction.reflection).foldl (ClockCircuit.step p x y α) f) =
      mass f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    change mass ((l.map ClockCircuit.Instruction.reflection).foldl (ClockCircuit.step p x y α)
      (ClockCircuit.control i p x y α f)) = _
    rw [ih, control_mass _ _ _ _ hs hα]

private theorem clock_scalar {b : ℕ} (l : List Gate) (f : Bits b → ℂ) (c : ℂ) (r : Bits b) :
    execute l (fun z => f z*c) r = execute l f r*c := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih =>
    have hg : g.apply (fun z => f z*c) = fun z => g.apply f z*c := by
      funext z
      cases g <;> simp only [Gate.apply] <;> ring
    change execute l (g.apply (fun z => f z*c)) r = execute l (g.apply f) r*c
    rw [hg, ih]

private theorem preparation_mass {b : ℕ} {V A : Type*} [Fintype V] [Nonempty V] [Fintype A]
    (p : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    mass (((FourierOutcome.preparation b).map ClockCircuit.Instruction.clock).foldl
      (ClockCircuit.step p x y α) (ClockCircuit.start (b := b) α)) = 1 := by
  have hic (r : Bits b) (j : Fin 8) (s : Seed V A) :
      (((FourierOutcome.preparation b).map ClockCircuit.Instruction.clock).foldl
        (ClockCircuit.step p x y α) (ClockCircuit.start α)) r j s =
        (↑((1 : ℝ)/Real.sqrt 2) : ℂ)^b * zeroSeed (embedding α (uniform : V → ℂ)) j s := by
    rw [clock_word]
    change execute (FourierOutcome.preparation b) (fun t => FourierOutcome.zeroAmplitude b t *
      zeroSeed (embedding α (uniform : V → ℂ)) j s) r = _
    rw [clock_scalar, FourierOutcome.zero_execution]
  have hnorm : (∑ j : Fin 8, ∑ s : Seed V A,
      Complex.normSq (zeroSeed (embedding α (uniform : V → ℂ)) j s)) = 1 := by
    simp only [zeroSeed, coordinate, ite_mul, zero_mul, one_mul, apply_ite Complex.normSq]
    simp [embedding_isometry α hα]
    exact uniform_unit (V := V)
  have hc : Complex.normSq (↑((1 : ℝ) / Real.sqrt 2) : ℂ) = 1/2 := by
    rw [Complex.normSq_ofReal, ← pow_two, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  simp only [mass, hic, map_mul, map_pow, hc, ← Finset.mul_sum, hnorm, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : Fintype.card (Bits b) = 2^b := by
    rw [Fintype.card_congr (inputIndex b), Fintype.card_fin]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  norm_num

/-- The expanded clock on the physically projected LCU has unit mass. -/
theorem run_unit {b : ℕ} {V A : Type*} [Fintype V] [Nonempty V] [Fintype A]
    (p : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ) (hs : |x|+|y| ≤ 3)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    ‖pack (ClockCircuit.run (b := b) p x y α)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, packed_mass, ClockCircuit.run, ClockCircuit.program, List.foldl_append,
    List.foldl_append, inverse_word_mass, controls_mass _ _ _ _ hs hα, preparation_mass _ _ _ _ hα]

/-- The physical clock event has its exact normalized Born probability
    with the singular distribution derived from the original LCU. -/
theorem projected_chance {b : ℕ} {V A : Type*} [Fintype V] [Nonempty V] [Fintype A]
    (p : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ) (hs : |x|+|y| ≤ 3)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) (τ : ℝ) :
    let m := modes p x y α hs hα
    Synthesis.chance (event b τ) (pack (ClockCircuit.run (b := b) p x y α)) =
      lowProbability (singularMass (coefficientInput.trans (coefficients m.basis))) (fun i =>
        acceptance τ (publicEstimate (2^b)) (fun r =>
          probability (2^b) (singularTurn (4 * Real.sqrt (m.eigenvalue i)) -
            (r.val : ℝ) / ((2^b : ℕ) : ℝ)))) :=
  ideal_chance p x y α τ _ _ (modeFrame p x y α hs hα) (mode_norm p x y α hs hα)
    (run_unit p x y α hs hα).le

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.IdealDetector
