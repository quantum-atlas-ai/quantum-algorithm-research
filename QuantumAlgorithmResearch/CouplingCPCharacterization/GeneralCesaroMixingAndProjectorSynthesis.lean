import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
set_option backward.isDefEq.respectTransparency false
/-!
# Stationary projector superoperator, Cesàro time-averaged quantum lift, and von Neumann ergodic telescoping synthesis

This module develops the stationary projection superoperator and the $t$-step Cesàro
ergodic average for general Markov couplings `S : CouplingSource Ω` and their Doeblin
refresh perturbations `refreshSource S π α hα0 hα1`:
1. **Rank-1 stationary projection superoperator (`stationaryProjector`)**:
   - Defines `stationaryProjector π A = (Matrix.trace A) • sourceTarget π`.
   - Proves linearity (`stationaryProjector_add`, `stationaryProjector_sub`,
     `stationaryProjector_smul`), fixed-point identity on `sourceTarget π`, `diagonalTarget π`,
     and unit-phase projectors `phaseProjector π z`, trace preservation
     (`stationaryProjector_trace`), idempotence (`stationaryProjector_idempotent`),
     dagger equivariance (`stationaryProjector_conjTranspose`), and Hermiticity preservation
     (`stationaryProjector_isHermitian`).
   - Proves absorption / commutation with `weightedLift S π` and all its iterates
     (`weightedLift_stationaryProjector`, `stationaryProjector_weightedLift`,
     `weightedLift_iter_stationaryProjector`, `stationaryProjector_weightedLift_iter`),
     and identifies `weightedLift` of `coalescingSource` with `stationaryProjector`
     (`weightedLift_coalescingSource_eq_stationaryProjector`).
2. **Cesàro time-averaged quantum lift (`cesaroLift`) & von Neumann telescoping identity**:
   - Defines the $(t+1)$-point Cesàro average
     `cesaroLift S π t A = ((t + 1 : ℝ)⁻¹ : ℂ) • ∑ s ∈ Finset.range (t + 1), (weightedLift S π)^[s] A`.
   - Proves base evaluation at $t = 0$ (`cesaroLift_zero`), fixed-point preservation on
     `sourceTarget π` and `stationaryProjector π A`, left/right commutation with
     `stationaryProjector π` and `weightedLift S π`, trace preservation (`cesaroLift_trace`),
     and Hermiticity preservation (`cesaroLift_isHermitian`).
   - Proves the exact von Neumann ergodic telescoping identity
     `cesaroLift_sub_weightedLift_cesaroLift : cesaroLift S π t A - weightedLift S π (cesaroLift S π t A) = ((t + 1 : ℝ)⁻¹ : ℂ) • (A - (weightedLift S π)^[t + 1] A)`.
   - Proves exact closed-form evaluations for `cesaroLift` on `coalescingSource`
     (`cesaroLift_coalescingSource`) and on `S`-fixed pure phase deviations under
     `refreshSource` (`cesaroLift_refreshSource_phaseDeviation`), and packages all results
     into `general_cesaro_mixing_and_projector_master_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Alias `RandomMappingSource` for `CouplingSource` in `QuantumAlgorithmResearch.CouplingCPCharacterization.General`. -/
abbrev RandomMappingSource (Ω : Type*) [Fintype Ω] [DecidableEq Ω] := CouplingSource Ω

/-! ## 1. Rank-1 stationary projection superoperator (`stationaryProjector`) -/

/-- Rank-1 stationary projection superoperator `Π_π(A) = tr(A) • |√π⟩⟨√π|`. -/
noncomputable def stationaryProjector {S : CouplingSource Ω} (π : StationaryLaw S)
    (A : Matrix Ω Ω ℂ) : Matrix Ω Ω ℂ :=
  Matrix.trace A • sourceTarget π

/-- `stationaryProjector π` maps `0` to `0`. -/
@[simp] theorem stationaryProjector_zero {S : CouplingSource Ω} (π : StationaryLaw S) :
    stationaryProjector π (0 : Matrix Ω Ω ℂ) = 0 := by
  simp [stationaryProjector]

/-- `stationaryProjector π` is additive. -/
theorem stationaryProjector_add {S : CouplingSource Ω} (π : StationaryLaw S)
    (A B : Matrix Ω Ω ℂ) :
    stationaryProjector π (A + B) =
      stationaryProjector π A + stationaryProjector π B := by
  dsimp [stationaryProjector]
  rw [Matrix.trace_add, add_smul]

/-- `stationaryProjector π` is complex-linear under scalar multiplication. -/
theorem stationaryProjector_smul {S : CouplingSource Ω} (π : StationaryLaw S)
    (c : ℂ) (A : Matrix Ω Ω ℂ) :
    stationaryProjector π (c • A) = c • stationaryProjector π A := by
  dsimp [stationaryProjector]
  rw [Matrix.trace_smul, smul_eq_mul, mul_smul]

/-- `stationaryProjector π` preserves subtraction. -/
theorem stationaryProjector_sub {S : CouplingSource Ω} (π : StationaryLaw S)
    (A B : Matrix Ω Ω ℂ) :
    stationaryProjector π (A - B) =
      stationaryProjector π A - stationaryProjector π B := by
  dsimp [stationaryProjector]
  rw [Matrix.trace_sub, sub_smul]

/-- `stationaryProjector π` fixes `sourceTarget π`. -/
@[simp] theorem stationaryProjector_sourceTarget {S : CouplingSource Ω}
    (π : StationaryLaw S) :
    stationaryProjector π (sourceTarget π) = sourceTarget π := by
  dsimp [stationaryProjector]
  rw [sourceTarget_trace π, one_smul]

/-- `stationaryProjector π` maps `diagonalTarget π` to `sourceTarget π`. -/
@[simp] theorem stationaryProjector_diagonalTarget {S : CouplingSource Ω}
    (π : StationaryLaw S) :
    stationaryProjector π (diagonalTarget π) = sourceTarget π := by
  dsimp [stationaryProjector]
  rw [diagonalTarget_trace π, one_smul]

/-- `stationaryProjector π` maps any unit-phase projector `phaseProjector π z` to `sourceTarget π`. -/
theorem stationaryProjector_phaseProjector {S : CouplingSource Ω}
    (π : StationaryLaw S) {z : Ω → ℂ} (hz : UnitPhases z) :
    stationaryProjector π (phaseProjector π z) = sourceTarget π := by
  dsimp [stationaryProjector]
  rw [(phaseProjector_density π z hz).2.1, one_smul]

/-- `stationaryProjector π` preserves matrix trace. -/
@[simp] theorem stationaryProjector_trace {S : CouplingSource Ω} (π : StationaryLaw S)
    (A : Matrix Ω Ω ℂ) :
    Matrix.trace (stationaryProjector π A) = Matrix.trace A := by
  dsimp [stationaryProjector]
  rw [Matrix.trace_smul, sourceTarget_trace π, smul_eq_mul, mul_one]

/-- `stationaryProjector π` is idempotent: `Π_π(Π_π(A)) = Π_π(A)`. -/
@[simp] theorem stationaryProjector_idempotent {S : CouplingSource Ω} (π : StationaryLaw S)
    (A : Matrix Ω Ω ℂ) :
    stationaryProjector π (stationaryProjector π A) = stationaryProjector π A := by
  dsimp [stationaryProjector]
  rw [Matrix.trace_smul, sourceTarget_trace π, smul_eq_mul, mul_one]

/-- The complementary deviation `A - stationaryProjector π A` has zero trace. -/
@[simp] theorem trace_sub_stationaryProjector {S : CouplingSource Ω} (π : StationaryLaw S)
    (A : Matrix Ω Ω ℂ) :
    Matrix.trace (A - stationaryProjector π A) = 0 := by
  rw [Matrix.trace_sub, stationaryProjector_trace, sub_self]

/-- `stationaryProjector π` annihilates the deviation `A - stationaryProjector π A`. -/
@[simp] theorem stationaryProjector_sub_stationaryProjector {S : CouplingSource Ω}
    (π : StationaryLaw S) (A : Matrix Ω Ω ℂ) :
    stationaryProjector π (A - stationaryProjector π A) = 0 := by
  rw [stationaryProjector_sub, stationaryProjector_idempotent, sub_self]

/-- `stationaryProjector π` commutes with conjugate transpose (`†`). -/
theorem stationaryProjector_conjTranspose {S : CouplingSource Ω} (π : StationaryLaw S)
    (A : Matrix Ω Ω ℂ) :
    (stationaryProjector π A).conjTranspose = stationaryProjector π A.conjTranspose := by
  dsimp [stationaryProjector]
  rw [Matrix.conjTranspose_smul, sourceTarget_conjTranspose]
  congr 1
  simp [Matrix.trace, Matrix.diag_apply]

/-- `stationaryProjector π` preserves Hermitian matrices. -/
theorem stationaryProjector_isHermitian {S : CouplingSource Ω} (π : StationaryLaw S)
    {A : Matrix Ω Ω ℂ} (hA : A.IsHermitian) :
    (stationaryProjector π A).IsHermitian := by
  rw [Matrix.IsHermitian, stationaryProjector_conjTranspose, hA.eq]

/-- Left absorption: `weightedLift S π (stationaryProjector π A) = stationaryProjector π A`. -/
@[simp] theorem weightedLift_stationaryProjector (S : CouplingSource Ω) (π : StationaryLaw S)
    (A : Matrix Ω Ω ℂ) :
    weightedLift S π (stationaryProjector π A) = stationaryProjector π A := by
  dsimp [stationaryProjector]
  rw [weightedLift_smul, weightedLift_target π]

/-- Right absorption: `stationaryProjector π (weightedLift S π A) = stationaryProjector π A`. -/
@[simp] theorem stationaryProjector_weightedLift (S : CouplingSource Ω) (π : StationaryLaw S)
    (A : Matrix Ω Ω ℂ) :
    stationaryProjector π (weightedLift S π A) = stationaryProjector π A := by
  dsimp [stationaryProjector]
  rw [weightedLift_trace π]

/-- `weightedLift S π` and `stationaryProjector π` commute. -/
theorem weightedLift_stationaryProjector_comm (S : CouplingSource Ω) (π : StationaryLaw S)
    (A : Matrix Ω Ω ℂ) :
    weightedLift S π (stationaryProjector π A) =
      stationaryProjector π (weightedLift S π A) := by
  rw [weightedLift_stationaryProjector, stationaryProjector_weightedLift]

/-- Every iterate `(weightedLift S π)^[t]` fixes `stationaryProjector π A`. -/
@[simp] theorem weightedLift_iter_stationaryProjector (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    ((weightedLift S π)^[t] (stationaryProjector π A)) = stationaryProjector π A := by
  dsimp [stationaryProjector]
  rw [weightedLift_iter_smul, weightedLift_iter_sourceTarget]

/-- `stationaryProjector π` absorbs every iterate `(weightedLift S π)^[t]`. -/
@[simp] theorem stationaryProjector_weightedLift_iter (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    stationaryProjector π (((weightedLift S π)^[t]) A) = stationaryProjector π A := by
  dsimp [stationaryProjector]
  rw [trace_weightedLift_iter_eq_trace]

/-- `(weightedLift S π)^[t]` commutes with subtracting `stationaryProjector π A`. -/
theorem weightedLift_iter_sub_stationaryProjector (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    ((weightedLift S π)^[t]) (A - stationaryProjector π A) =
      ((weightedLift S π)^[t]) A - stationaryProjector π A := by
  rw [weightedLift_iter_sub, weightedLift_iter_stationaryProjector]

/-- `weightedLift` of `coalescingSource` equals `stationaryProjector`. -/
theorem weightedLift_coalescingSource_eq_stationaryProjector
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (A : Matrix Ω Ω ℂ) :
    weightedLift (coalescingSource π_prob hpos hsum) (coalescingLaw π_prob hpos hsum) A =
      stationaryProjector (coalescingLaw π_prob hpos hsum) A :=
  weightedLift_coalescingSource_eq_trace_smul_sourceTarget π_prob hpos hsum A

/-- Superoperator decomposition of `weightedLift` for `refreshSource` in terms of `stationaryProjector`. -/
theorem weightedLift_refreshSource_eq_stationaryProjector
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (A : Matrix Ω Ω ℂ) :
    weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) A =
      ((1 - α : ℝ) : ℂ) • weightedLift S π A + (α : ℂ) • stationaryProjector π A :=
  weightedLift_refreshSource S π α hα0 hα1 A

/-! ## 2. Cesàro time-averaged quantum lift (`cesaroLift`) & von Neumann telescoping identity -/

/-- The $t$-step Cesàro time-averaged quantum channel
`cesaroLift S π t A = (t + 1)⁻¹ • ∑ s ∈ Finset.range (t + 1), (weightedLift S π)^[s] A`. -/
noncomputable def cesaroLift (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix Ω Ω ℂ) : Matrix Ω Ω ℂ :=
  (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ s ∈ Finset.range (t + 1), ((weightedLift S π)^[s] A)

/-- At $t = 0$, `cesaroLift S π 0 A` equals `A`. -/
@[simp] theorem cesaroLift_zero (S : CouplingSource Ω) (π : StationaryLaw S)
    (A : Matrix Ω Ω ℂ) :
    cesaroLift S π 0 A = A := by
  simp [cesaroLift]

/-- `cesaroLift S π t` preserves matrix addition. -/
theorem cesaroLift_add (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A B : Matrix Ω Ω ℂ) :
    cesaroLift S π t (A + B) = cesaroLift S π t A + cesaroLift S π t B := by
  dsimp [cesaroLift]
  have hiter (s : ℕ) :
      ((weightedLift S π)^[s] (A + B)) =
        ((weightedLift S π)^[s] A) + ((weightedLift S π)^[s] B) := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih]
      exact (weightedMap S π).map_add _ _
  simp_rw [hiter, Finset.sum_add_distrib, smul_add]

/-- `cesaroLift S π t` preserves complex scalar multiplication. -/
theorem cesaroLift_smul (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (c : ℂ) (A : Matrix Ω Ω ℂ) :
    cesaroLift S π t (c • A) = c • cesaroLift S π t A := by
  unfold cesaroLift
  simp_rw [weightedLift_iter_smul, ← Finset.smul_sum]
  rw [smul_comm]

/-- `cesaroLift S π t` preserves matrix subtraction. -/
theorem cesaroLift_sub (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A B : Matrix Ω Ω ℂ) :
    cesaroLift S π t (A - B) = cesaroLift S π t A - cesaroLift S π t B := by
  unfold cesaroLift
  simp_rw [weightedLift_iter_sub, Finset.sum_sub_distrib, smul_sub]

/-- `cesaroLift S π t` fixes `sourceTarget π` for every $t \in \mathbb{N}$. -/
@[simp] theorem cesaroLift_sourceTarget (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) :
    cesaroLift S π t (sourceTarget π) = sourceTarget π := by
  unfold cesaroLift
  simp_rw [weightedLift_iter_sourceTarget]
  rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hne : (t : ℝ) + 1 ≠ 0 := by positivity
  have hmul : (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ((t + 1 : ℕ) : ℂ) = 1 := by
    have hreal : (t + 1 : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      exact inv_mul_cancel₀ hne
    exact_mod_cast hreal
  rw [hmul, one_smul]

/-- `cesaroLift S π t` fixes `stationaryProjector π A` for every $t \in \mathbb{N}$. -/
@[simp] theorem cesaroLift_stationaryProjector (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix Ω Ω ℂ) :
    cesaroLift S π t (stationaryProjector π A) = stationaryProjector π A := by
  dsimp [stationaryProjector]
  rw [cesaroLift_smul, cesaroLift_sourceTarget]

/-- `cesaroLift S π t` preserves matrix trace for every $t \in \mathbb{N}$. -/
@[simp] theorem cesaroLift_trace (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix Ω Ω ℂ) :
    Matrix.trace (cesaroLift S π t A) = Matrix.trace A := by
  unfold cesaroLift
  rw [Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [trace_weightedLift_iter_eq_trace]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  have hne : (t : ℝ) + 1 ≠ 0 := by positivity
  have hmul : (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ((t + 1 : ℕ) : ℂ) = 1 := by
    have hreal : (t + 1 : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      exact inv_mul_cancel₀ hne
    exact_mod_cast hreal
  rw [hmul, one_mul]

/-- `stationaryProjector π` absorbs `cesaroLift S π t` on the right. -/
@[simp] theorem stationaryProjector_cesaroLift (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix Ω Ω ℂ) :
    stationaryProjector π (cesaroLift S π t A) = stationaryProjector π A := by
  dsimp [stationaryProjector]
  rw [cesaroLift_trace]

/-- `cesaroLift S π t` commutes with `stationaryProjector π`. -/
theorem cesaroLift_stationaryProjector_comm (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix Ω Ω ℂ) :
    cesaroLift S π t (stationaryProjector π A) =
      stationaryProjector π (cesaroLift S π t A) := by
  rw [cesaroLift_stationaryProjector, stationaryProjector_cesaroLift]

/-- `cesaroLift S π t` commutes with subtracting `stationaryProjector π A`. -/
theorem cesaroLift_sub_stationaryProjector (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix Ω Ω ℂ) :
    cesaroLift S π t (A - stationaryProjector π A) =
      cesaroLift S π t A - stationaryProjector π A := by
  rw [cesaroLift_sub, cesaroLift_stationaryProjector]

/-- Every iterate `(weightedLift S π)^[s]` commutes with conjugate transpose (`†`). -/
theorem weightedLift_iterate_conjTranspose (S : CouplingSource Ω) (π : StationaryLaw S)
    (s : ℕ) (A : Matrix Ω Ω ℂ) :
    (((weightedLift S π)^[s]) A).conjTranspose =
      ((weightedLift S π)^[s]) A.conjTranspose := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      weightedLift_conjTranspose, ih]

/-- `cesaroLift S π t` commutes with conjugate transpose (`†`). -/
theorem cesaroLift_conjTranspose (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix Ω Ω ℂ) :
    (cesaroLift S π t A).conjTranspose = cesaroLift S π t A.conjTranspose := by
  unfold cesaroLift
  rw [Matrix.conjTranspose_smul]
  have hstar : star (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) = (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [hstar]
  congr 1
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
  apply Finset.sum_congr rfl
  intro s _
  have h := congr_fun (congr_fun (weightedLift_iterate_conjTranspose S π s A) x) y
  simpa only [Matrix.conjTranspose_apply] using h

/-- `cesaroLift S π t` preserves Hermitian matrices for every $t \in \mathbb{N}$. -/
theorem cesaroLift_isHermitian (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) {A : Matrix Ω Ω ℂ} (hA : A.IsHermitian) :
    (cesaroLift S π t A).IsHermitian := by
  rw [Matrix.IsHermitian, cesaroLift_conjTranspose, hA.eq]

/-- Action of `weightedLift S π` on the Cesàro sum shifts indices by `1`. -/
theorem weightedLift_sum_range_iterate (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix Ω Ω ℂ) :
    weightedLift S π (∑ s ∈ Finset.range (t + 1), ((weightedLift S π)^[s] A)) =
      ∑ s ∈ Finset.range (t + 1), ((weightedLift S π)^[s + 1] A) := by
  change (weightedMap S π) (∑ s ∈ Finset.range (t + 1), ((weightedLift S π)^[s] A)) =
    ∑ s ∈ Finset.range (t + 1), ((weightedLift S π)^[s + 1] A)
  rw [map_sum (weightedMap S π)]
  apply Finset.sum_congr rfl
  intro s _
  exact (Function.iterate_succ_apply' (weightedLift S π) s A).symm

/-- `weightedLift S π` commutes with `cesaroLift S π t`. -/
theorem weightedLift_cesaroLift_eq_cesaroLift_weightedLift
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    weightedLift S π (cesaroLift S π t A) = cesaroLift S π t (weightedLift S π A) := by
  unfold cesaroLift
  rw [weightedLift_smul, weightedLift_sum_range_iterate]
  congr 1

/-- Exact telescoping identity for the unnormalized ergodic sum:
`(∑_{s=0}^t L^s(A)) - L(∑_{s=0}^t L^s(A)) = A - L^{t+1}(A)`. -/
theorem sum_range_iterate_sub_weightedLift_sum (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    (∑ s ∈ Finset.range (t + 1), ((weightedLift S π)^[s] A)) -
        weightedLift S π (∑ s ∈ Finset.range (t + 1), ((weightedLift S π)^[s] A)) =
      A - ((weightedLift S π)^[t + 1] A) := by
  induction t with
  | zero =>
    rw [weightedLift_sum_range_iterate]
    simp
  | succ t ih =>
    rw [weightedLift_sum_range_iterate] at ih ⊢
    rw [Finset.sum_range_succ (fun s => ((weightedLift S π)^[s] A)) (t + 1),
      Finset.sum_range_succ (fun s => ((weightedLift S π)^[s + 1] A)) (t + 1)]
    calc
      (∑ s ∈ Finset.range (t + 1), ((weightedLift S π)^[s] A) + ((weightedLift S π)^[t + 1] A)) -
          (∑ s ∈ Finset.range (t + 1), ((weightedLift S π)^[s + 1] A) + ((weightedLift S π)^[t + 1 + 1] A)) =
        ((∑ s ∈ Finset.range (t + 1), ((weightedLift S π)^[s] A)) -
          (∑ s ∈ Finset.range (t + 1), ((weightedLift S π)^[s + 1] A))) +
        (((weightedLift S π)^[t + 1] A) - ((weightedLift S π)^[t + 1 + 1] A)) := by abel
      _ = (A - ((weightedLift S π)^[t + 1] A)) +
          (((weightedLift S π)^[t + 1] A) - ((weightedLift S π)^[t + 1 + 1] A)) := by rw [ih]
      _ = A - ((weightedLift S π)^[t + 1 + 1] A) := by abel

/-- Exact von Neumann ergodic telescoping identity for `cesaroLift`:
`cesaroLift S π t A - weightedLift S π (cesaroLift S π t A) = (t + 1)⁻¹ • (A - (weightedLift S π)^[t + 1] A)`. -/
theorem cesaroLift_sub_weightedLift_cesaroLift (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    cesaroLift S π t A - weightedLift S π (cesaroLift S π t A) =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S π)^[t + 1] A)) := by
  unfold cesaroLift
  rw [weightedLift_smul, ← smul_sub, sum_range_iterate_sub_weightedLift_sum]

/-- Iterate of `weightedLift` on `coalescingSource` for positive step `s + 1` equals
`stationaryProjector`. -/
@[simp] theorem weightedLift_iter_succ_coalescingSource
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (s : ℕ) (A : Matrix Ω Ω ℂ) :
    ((weightedLift (coalescingSource π_prob hpos hsum) (coalescingLaw π_prob hpos hsum))^[s + 1]) A =
      stationaryProjector (coalescingLaw π_prob hpos hsum) A := by
  rw [Function.iterate_succ_apply, weightedLift_coalescingSource_eq_stationaryProjector,
    weightedLift_iter_stationaryProjector]

/-- Exact closed-form evaluation of `cesaroLift` on `coalescingSource`:
`cesaroLift (coalescingSource ...) t A = (t + 1)⁻¹ • (A + t • stationaryProjector π A)`. -/
theorem cesaroLift_coalescingSource
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (t : ℕ) (A : Matrix Ω Ω ℂ) :
    let S_coal := coalescingSource π_prob hpos hsum
    let π_coal := coalescingLaw π_prob hpos hsum
    cesaroLift S_coal π_coal t A =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A + (t : ℂ) • stationaryProjector π_coal A) := by
  dsimp only
  unfold cesaroLift
  congr 1
  rw [Finset.sum_range_succ' (fun s =>
    ((weightedLift (coalescingSource π_prob hpos hsum) (coalescingLaw π_prob hpos hsum))^[s] A)) t]
  simp only [Function.iterate_zero_apply, weightedLift_iter_succ_coalescingSource,
    Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, add_comm]

/-- Exact geometric-sum evaluation of `cesaroLift` on an `S`-fixed pure phase deviation
`phaseProjector π z - sourceTarget π` under `refreshSource S π α hα0 hα1`:
equals `((t + 1)⁻¹ * ∑_{s=0}^t (1 - α)^s) • (phaseProjector π z - sourceTarget π)`. -/
theorem cesaroLift_refreshSource_phaseDeviation
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {z : Ω → ℂ} (hz : UnitPhases z)
    (hphase : weightedLift S π (phaseProjector π z) = phaseProjector π z)
    (t : ℕ) :
    cesaroLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) t
        (phaseProjector π z - sourceTarget π) =
      ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α) ^ s : ℝ)) : ℂ) •
        (phaseProjector π z - sourceTarget π) := by
  unfold cesaroLift
  have htarget : sourceTarget π = sourceTarget (refreshLaw S π α hα0 hα1) := rfl
  have hiter (s : ℕ) :
      ((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[s])
          (phaseProjector π z - sourceTarget π) =
        (((1 - α) ^ s : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π) := by
    rw [weightedLift_iter_sub, htarget,
      weightedLift_iter_sourceTarget (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) s,
      ← htarget]
    exact iterated_weightedLift_refreshSource_phaseDeviation S π α hα0 hα1 hz hphase s
  simp_rw [hiter]
  rw [← Finset.sum_smul, smul_smul]
  congr 1
  push_cast
  rfl

/-- Master synthesis theorem for `stationaryProjector` and `cesaroLift`:
unifies idempotence, trace preservation, Hermitian preservation, left/right invariance
under `weightedLift` and `cesaroLift`, the exact von Neumann ergodic telescoping identity,
the exact `coalescingSource` Cesàro formula, and the exact geometric Cesàro contraction
for `refreshSource` on pure phase deviations. -/
theorem general_cesaro_mixing_and_projector_master_synthesis
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    (stationaryProjector π (sourceTarget π) = sourceTarget π ∧
     Matrix.trace (stationaryProjector π A) = Matrix.trace A ∧
     stationaryProjector π (stationaryProjector π A) = stationaryProjector π A ∧
     (A.IsHermitian → (stationaryProjector π A).IsHermitian) ∧
     weightedLift S π (stationaryProjector π A) = stationaryProjector π A ∧
     stationaryProjector π (weightedLift S π A) = stationaryProjector π A ∧
     ((weightedLift S π)^[t] (stationaryProjector π A)) = stationaryProjector π A ∧
     stationaryProjector π (((weightedLift S π)^[t]) A) = stationaryProjector π A) ∧
    (cesaroLift S π 0 A = A ∧
     cesaroLift S π t (sourceTarget π) = sourceTarget π ∧
     cesaroLift S π t (stationaryProjector π A) = stationaryProjector π A ∧
     stationaryProjector π (cesaroLift S π t A) = stationaryProjector π A ∧
     Matrix.trace (cesaroLift S π t A) = Matrix.trace A ∧
     (A.IsHermitian → (cesaroLift S π t A).IsHermitian) ∧
     cesaroLift S π t A - weightedLift S π (cesaroLift S π t A) =
       (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((weightedLift S π)^[t + 1] A))) ∧
    (cesaroLift (coalescingSource π.prob π.positive π.normalized)
        (coalescingLaw π.prob π.positive π.normalized) t A =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) •
        (A + (t : ℂ) • stationaryProjector (coalescingLaw π.prob π.positive π.normalized) A)) ∧
    (∀ (z : Ω → ℂ), UnitPhases z →
      weightedLift S π (phaseProjector π z) = phaseProjector π z →
      cesaroLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) t
          (phaseProjector π z - sourceTarget π) =
        ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α) ^ s : ℝ)) : ℂ) •
          (phaseProjector π z - sourceTarget π)) :=
  ⟨⟨stationaryProjector_sourceTarget π,
    stationaryProjector_trace π A,
    stationaryProjector_idempotent π A,
    fun hA => stationaryProjector_isHermitian π hA,
    weightedLift_stationaryProjector S π A,
    stationaryProjector_weightedLift S π A,
    weightedLift_iter_stationaryProjector S π t A,
    stationaryProjector_weightedLift_iter S π t A⟩,
   ⟨cesaroLift_zero S π A,
    cesaroLift_sourceTarget S π t,
    cesaroLift_stationaryProjector S π t A,
    stationaryProjector_cesaroLift S π t A,
    cesaroLift_trace S π t A,
    fun hA => cesaroLift_isHermitian S π t hA,
    cesaroLift_sub_weightedLift_cesaroLift S π t A⟩,
   cesaroLift_coalescingSource π.prob π.positive π.normalized t A,
   fun _ hz hphase => cesaroLift_refreshSource_phaseDeviation S π α hα0 hα1 hz hphase t⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (RandomMappingSource
   stationaryProjector
   stationaryProjector_zero
   stationaryProjector_add
   stationaryProjector_smul
   stationaryProjector_sub
   stationaryProjector_sourceTarget
   stationaryProjector_diagonalTarget
   stationaryProjector_phaseProjector
   stationaryProjector_trace
   stationaryProjector_idempotent
   trace_sub_stationaryProjector
   stationaryProjector_sub_stationaryProjector
   stationaryProjector_conjTranspose
   stationaryProjector_isHermitian
   weightedLift_stationaryProjector
   stationaryProjector_weightedLift
   weightedLift_stationaryProjector_comm
   weightedLift_iter_stationaryProjector
   stationaryProjector_weightedLift_iter
   weightedLift_iter_sub_stationaryProjector
   weightedLift_coalescingSource_eq_stationaryProjector
   weightedLift_refreshSource_eq_stationaryProjector
   cesaroLift
   cesaroLift_zero
   cesaroLift_add
   cesaroLift_smul
   cesaroLift_sub
   cesaroLift_sourceTarget
   cesaroLift_stationaryProjector
   cesaroLift_trace
   stationaryProjector_cesaroLift
   cesaroLift_stationaryProjector_comm
   cesaroLift_sub_stationaryProjector
   weightedLift_iterate_conjTranspose
   cesaroLift_conjTranspose
   cesaroLift_isHermitian
   weightedLift_cesaroLift_eq_cesaroLift_weightedLift
   weightedLift_sum_range_iterate
   sum_range_iterate_sub_weightedLift_sum
   cesaroLift_sub_weightedLift_cesaroLift
   weightedLift_iter_succ_coalescingSource
   cesaroLift_coalescingSource
   cesaroLift_refreshSource_phaseDeviation
   general_cesaro_mixing_and_projector_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (RandomMappingSource
   stationaryProjector
   stationaryProjector_zero
   stationaryProjector_add
   stationaryProjector_smul
   stationaryProjector_sub
   stationaryProjector_sourceTarget
   stationaryProjector_diagonalTarget
   stationaryProjector_phaseProjector
   stationaryProjector_trace
   stationaryProjector_idempotent
   trace_sub_stationaryProjector
   stationaryProjector_sub_stationaryProjector
   stationaryProjector_conjTranspose
   stationaryProjector_isHermitian
   weightedLift_stationaryProjector
   stationaryProjector_weightedLift
   weightedLift_stationaryProjector_comm
   weightedLift_iter_stationaryProjector
   stationaryProjector_weightedLift_iter
   weightedLift_iter_sub_stationaryProjector
   weightedLift_coalescingSource_eq_stationaryProjector
   weightedLift_refreshSource_eq_stationaryProjector
   cesaroLift
   cesaroLift_zero
   cesaroLift_add
   cesaroLift_smul
   cesaroLift_sub
   cesaroLift_sourceTarget
   cesaroLift_stationaryProjector
   cesaroLift_trace
   stationaryProjector_cesaroLift
   cesaroLift_stationaryProjector_comm
   cesaroLift_sub_stationaryProjector
   weightedLift_iterate_conjTranspose
   cesaroLift_conjTranspose
   cesaroLift_isHermitian
   weightedLift_cesaroLift_eq_cesaroLift_weightedLift
   weightedLift_sum_range_iterate
   sum_range_iterate_sub_weightedLift_sum
   cesaroLift_sub_weightedLift_cesaroLift
   weightedLift_iter_succ_coalescingSource
   cesaroLift_coalescingSource
   cesaroLift_refreshSource_phaseDeviation
   general_cesaro_mixing_and_projector_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
