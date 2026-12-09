module

public import QuantumAlgorithmResearch.QlsParallelDepth.WindowOnWalk
public import QuantumAlgorithmResearch.QlsParallelDepth.StationaryProjector
import Mathlib.Analysis.Matrix.Hermitian

/-!

The zero-mode matrix used by the Fourier cutoff is the orthogonal
stationary projection on the active workspace.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.ZeroModeMatrix

open WindowOnWalk

variable {W K I : Type} [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I]

/-- The coordinate selector for the stationary modes. -/
noncomputable def selector (eigen : K → ℝ) : Matrix K K ℂ :=
  diagonal (fun i => if eigen i = 0 then 1 else 0)

/-- The stationary projection onto the zero compressed eigenvalues. -/
noncomputable def projector (B : Matrix W K ℂ) (eigen : K → ℝ) : Matrix W W ℂ :=
  B * selector eigen * Bᴴ

omit [Fintype W] [DecidableEq W] in
/-- The zero-mode projector is Hermitian in the actual workspace. -/
theorem projector_hermitian (B : Matrix W K ℂ) (eigen : K → ℝ) :
    (projector B eigen).IsHermitian := by
  have hs : (selector eigen)ᴴ = selector eigen := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : eigen i = 0 <;> simp [selector, hi]
    · simp [selector, h, Ne.symm h]
  unfold Matrix.IsHermitian projector
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hs,
    Matrix.mul_assoc]

omit [DecidableEq W] [Fintype I] [DecidableEq I] in
/-- The ideal block compresses the zero-mode projector through the same
input embedding as the scheduled filter. -/
theorem projected_corner (B : Matrix W K ℂ) (E : Matrix K I ℂ) (eigen : K → ℝ) (hB : Bᴴ * B = 1) :
    (B * E)ᴴ * projector B eigen * (B * E) = zeroCorner E eigen := by
  simp only [Matrix.conjTranspose_mul, projector, zeroCorner, selector, Matrix.mul_assoc,
    ← Matrix.mul_assoc Bᴴ B, hB, Matrix.one_mul]

omit [DecidableEq W] in
/-- The stationary projector takes values in the fixed space of the actual walk. -/
theorem projector_fixed (V : Matrix W W ℂ) (B : Matrix W K ℂ) (eigen : K → ℝ) (z : K → ℂ)
    (hV : V * B = B * diagonal z) (hzero : ∀ i, eigen i = 0 → z i = 1) :
    V * projector B eigen = projector B eigen := by
  have hD : diagonal z * selector eigen = selector eigen := by
    rw [selector, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : eigen i = 0 <;> simp [hi, hzero i]
  unfold projector
  rw [← Matrix.mul_assoc V, ← Matrix.mul_assoc V, hV, Matrix.mul_assoc B, hD]

omit [DecidableEq W] in
/-- Conversely the projector fixes every stationary vector in the active
mode span. A zero-mode index is determined by its actual walk eigenphase. -/
theorem projector_on_fixed (V : Matrix W W ℂ) (B : Matrix W K ℂ) (eigen : K → ℝ) (z : K → ℂ)
    (hB : Bᴴ * B = 1) (hV : V * B = B * diagonal z)
    (hzero : ∀ i, z i = 1 → eigen i = 0) (coordinates : K → ℂ)
    (hfix : V *ᵥ (B *ᵥ coordinates) = B *ᵥ coordinates) :
    projector B eigen *ᵥ (B *ᵥ coordinates) = B *ᵥ coordinates := by
  have hD : diagonal z *ᵥ coordinates = coordinates := by
    rw [Matrix.mulVec_mulVec, hV, ← Matrix.mulVec_mulVec] at hfix
    have he := congrArg (fun v => Bᴴ *ᵥ v) hfix
    simpa only [Matrix.mulVec_mulVec _ Bᴴ B, hB, Matrix.one_mulVec] using he
  have hD0 : selector eigen *ᵥ coordinates = coordinates := by
    funext i
    rw [selector, Matrix.mulVec_diagonal]
    by_cases hi : eigen i = 0
    · simp [hi]
    · have hv : z i * coordinates i = coordinates i := by
        simpa only [Matrix.mulVec_diagonal] using congrFun hD i
      have hz : z i ≠ 1 := fun eq => hi (hzero _ eq)
      have hw : coordinates i = 0 := by
        have hf : (z i - 1) * coordinates i = 0 := by rw [sub_mul, one_mul, hv, sub_self]
        exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hz)
      simp [hw]
  unfold projector
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hB, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, hD0]

/-- The true signed phase is one exactly on zero compressed eigenvalues. -/
theorem phase_one_iff (sign value : ℝ) (hSign : |sign| = 1) (hl : -1 ≤ value) (hu : value ≤ 1) :
    fourier 1 (phase sign value) = 1 ↔ value = 0 := by
  constructor
  · intro h
    have hx : phase sign value = 0 := by
      apply AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0)
      apply Subtype.ext
      simpa only [fourier_one, AddCircle.toCircle_zero, Circle.coe_one] using h
    have hg := phase_norm sign value hSign hl hu
    rw [hx, norm_zero, div_le_iff₀ Real.pi_pos, zero_mul] at hg
    exact abs_eq_zero.mp (le_antisymm hg (abs_nonneg _))
  · rintro rfl
    simp [phase]


/-- If the walk modes and the signal compression describe the actual masked
inverse problem, the zero corner is the normalized inverse solution projector.
No spectral-filter approximation is part of the hypotheses. -/
theorem zeroCorner_solution (A : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (b : I)
    (V : Matrix W W ℂ) (B : Matrix W K ℂ) (E : Matrix K I ℂ) (eigen sign : K → ℝ)
    (hB : Bᴴ * B = 1) (hE : Eᴴ * E = 1)
    (hV : V * B = B * diagonal (fun i => fourier 1 (phase (sign i) (eigen i))))
    (hSign : ∀ i, |sign i| = 1) (hl : ∀ i, -1 ≤ eigen i) (hu : ∀ i, eigen i ≤ 1)
    (P U : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W)
    (hWalk : V.toEuclideanLin = WalkSpectrum.shiftedWalk P U)
    (hP : ∀ v, P (P v) = P v) (hU : ∀ v, U (U v) = v) (hPs : P.IsSymmetric)
    (S : ((I → ℂ) × (I → ℂ)) →ₗ[ℂ] EuclideanSpace ℂ W)
    (hS : Function.Injective S) (hSignal : ∀ xy, P (S xy) = S xy)
    (hImage : ∀ v, ∃ xy, P v = S xy)
    (hInner : ∀ p q, ⟪S p, S q⟫_ℂ = star p.1 ⬝ᵥ q.1 + star p.2 ⬝ᵥ q.2)
    (hModes : ∀ v, P v = v → ∃ y : K → ℂ, v = WithLp.toLp 2 (B *ᵥ y))
    (hTop : ∀ x : I → ℂ, S (x, 0) = WithLp.toLp 2 ((B * E) *ᵥ x))
    (scale : ℂ) (hs : scale ≠ 0)
    (hCompression : ∀ xy, P (U (S xy)) = scale • S (WalkSpectrum.carrier A b xy)) :
    zeroCorner E eigen = Postselection.solutionProjector (solution A b) := by
  let Q := projector B eigen
  let z (i : K) := fourier 1 (phase (sign i) (eigen i))
  have hq := projector_fixed V B eigen z hV (fun i => (phase_one_iff _ _ (hSign i) (hl i) (hu i)).2)
  have hQrange (v : EuclideanSpace ℂ W) :
      WalkSpectrum.shiftedWalk P U (Q.toEuclideanLin v) = Q.toEuclideanLin v := by
    rw [← hWalk]
    change WithLp.toLp 2 (V *ᵥ (Q *ᵥ v.ofLp)) = WithLp.toLp 2 (Q *ᵥ v.ofLp)
    rw [Matrix.mulVec_mulVec, hq]
  have hQsignal (v : EuclideanSpace ℂ W) (hv : P v = v)
      (hfix : WalkSpectrum.shiftedWalk P U v = v) : Q.toEuclideanLin v = v := by
    obtain ⟨y, rfl⟩ := hModes v hv
    rw [← hWalk] at hfix
    have hf : V *ᵥ (B *ᵥ y) = B *ᵥ y := congrArg WithLp.ofLp hfix
    have hp := projector_on_fixed V B eigen z hB hV
      (fun i => (phase_one_iff _ _ (hSign i) (hl i) (hu i)).1) y hf
    exact congrArg (WithLp.toLp 2) hp
  obtain ⟨factor, hf, hLine⟩ := solution_scale A b
  let x := solution A b
  have hQAct (v : I → ℂ) :
      Q *ᵥ ((B * E) *ᵥ v) = (star x ⬝ᵥ v) • ((B * E) *ᵥ x) := by
    have he := StationaryProjector.carrier_rankOne A b P U Q.toEuclideanLin hP hU hPs
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (projector_hermitian B eigen)) hQrange hQsignal
      S hS hSignal hImage hInner scale hs hCompression x (solution_norm A b) factor hf hLine v
    rw [hTop v, hTop x] at he
    exact congrArg WithLp.ofLp he
  have hIso : (B * E)ᴴ * (B * E) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B,
      hB, Matrix.one_mul, hE]
  rw [← projected_corner B E eigen hB]
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  change ((B * E)ᴴ * Q * (B * E)) *ᵥ v = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQAct,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hIso, Matrix.one_mulVec,
    Postselection.solutionProjector, Matrix.vecMulVec_mulVec]
  ext i
  simp [Pi.smul_apply, smul_eq_mul, x, mul_comm]

end QuantumAlgorithmResearch.QlsParallelDepth.ZeroModeMatrix
