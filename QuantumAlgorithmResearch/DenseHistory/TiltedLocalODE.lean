import QuantumAlgorithmResearch.DenseHistory.LocalPauliReadout
import QuantumAlgorithmResearch.DenseHistory.SpectralStability
import Qatlib.Concepts.TrotterFormula.LieStrang.HermitianEvolutionStability
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath

/-! The noncommuting center Hamiltonian hx X + b Z has a closed Y orbit.
The full local-sector Hamiltonian retains the actual matrix exponential and an
arbitrary center-independent diagonal environment. The real square root below
is a mathematical definition, not a supplied numerical oracle. Digital radius
certificates, actual three-Pauli readout and all execution costs are separate. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable def tiltedCenter (hx b : ℝ) : Matrix Bool Bool ℂ :=
  (hx : ℂ) • PauliX + (b : ℂ) • PauliZ

noncomputable def tiltedRadius (hx b : ℝ) : ℝ := Real.sqrt (hx^2+b^2)

noncomputable def tiltedQuadrature (hx b : ℝ) : Matrix Bool Bool ℂ :=
  (b : ℂ) • PauliX - (hx : ℂ) • PauliZ

noncomputable def tiltedYOrbit (hx b t : ℝ) : Matrix Bool Bool ℂ :=
  (Real.cos (2*tiltedRadius hx b*t) : ℂ) • pauliY +
    (Real.sin (2*tiltedRadius hx b*t)/tiltedRadius hx b : ℂ) • tiltedQuadrature hx b

theorem tilted_center_square (hx b : ℝ) :
    tiltedCenter hx b * tiltedCenter hx b =
      ((hx^2+b^2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  ext i j
  cases i <;> cases j <;>
    simp [tiltedCenter, PauliX, PauliZ, permMatrix, Matrix.mul_apply] <;>
    ring

theorem tilted_center_hermitian (hx b : ℝ) : (tiltedCenter hx b).IsHermitian := by
  ext i j
  cases i <;> cases j <;>
    simp [tiltedCenter, PauliX, PauliZ, permMatrix, Matrix.conjTranspose_apply]

theorem tilted_radius_nonneg (hx b : ℝ) : 0 ≤ tiltedRadius hx b := Real.sqrt_nonneg _

theorem tilted_radius_sq (hx b : ℝ) : tiltedRadius hx b ^ 2 = hx^2+b^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg hx) (sq_nonneg b))

theorem tilted_radius_eq_zero (hx b : ℝ) : tiltedRadius hx b = 0 ↔ hx = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hs := tilted_radius_sq hx b
    rw [h] at hs
    constructor <;> nlinarith [sq_nonneg hx, sq_nonneg b]
  · rintro ⟨rfl,rfl⟩
    simp [tiltedRadius]

theorem tilted_radius_ge_transverse (hx b : ℝ) : |hx| ≤ tiltedRadius hx b := by
  nlinarith [tilted_radius_sq hx b, tilted_radius_nonneg hx b, sq_nonneg b, sq_abs hx]

/-- The actual matrix exponential has the trigonometric closed form. The
zero-radius case is the zero Hamiltonian, with the identity evolution. -/
theorem tilted_center_evolution_closed (hx b t : ℝ) :
    HamiltonianEvolution (tiltedCenter hx b) t =
      (Real.cos (tiltedRadius hx b*t) : ℂ) • 1 +
        (-Complex.I * (Real.sin (tiltedRadius hx b*t)/tiltedRadius hx b : ℂ)) •
          tiltedCenter hx b := by
  by_cases hR : tiltedRadius hx b = 0
  · obtain ⟨rfl,rfl⟩ := (tilted_radius_eq_zero hx b).mp hR
    simp [tiltedCenter, tiltedRadius, HamiltonianEvolution]
  · let H := tiltedCenter hx b
    let R := tiltedRadius hx b
    let V : ℝ → Matrix Bool Bool ℂ := fun s =>
      (Real.cos (R*s) : ℂ) • 1 + (-Complex.I * (Real.sin (R*s)/R : ℂ)) • H
    let A : Matrix Bool Bool ℂ := Complex.I • H
    let F : ℝ → Matrix Bool Bool ℂ := fun s => NormedSpace.exp (s • A)
    have hRn : R ≠ 0 := hR
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRn
    have hsq : H*H = ((R^2 : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
      dsimp only [H,R]
      rw [tilted_center_square, tilted_radius_sq]
    have hV (s : ℝ) : HasDerivAt V
        (((-R*Real.sin (R*s) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
          (-Complex.I * (Real.cos (R*s) : ℂ)) • H) s := by
      have ha : HasDerivAt (fun u : ℝ => R*u) R s := by
        simpa using (hasDerivAt_id s).const_mul R
      have hc := ((Real.hasDerivAt_cos (R*s)).comp s ha).ofReal_comp
      have hs := (((Real.hasDerivAt_sin (R*s)).comp s ha).div_const R).ofReal_comp
      have hv := (hc.smul_const (1 : Matrix Bool Bool ℂ)).add
        ((hs.const_mul (-Complex.I)).smul_const H)
      convert hv using 1 <;>
        ext <;> simp [V, Matrix.smul_apply, hRn] <;> exact Or.inl (mul_comm _ _)
    have hODE (s : ℝ) :
        (((-R*Real.sin (R*s) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
          (-Complex.I * (Real.cos (R*s) : ℂ)) • H) = -A * V s := by
      dsimp only [A,V]
      rw [← neg_smul, Matrix.mul_add]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, hsq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      field_simp [hRc]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hFV (s : ℝ) : HasDerivAt (fun u => F u * V u) 0 s := by
      have hf : HasDerivAt F (F s * A) s := hasDerivAt_exp_smul_const A s
      convert hf.mul (hV s) using 1
      rw [hODE]
      noncomm_ring
    have he := is_const_of_deriv_eq_zero (fun s => (hFV s).differentiableAt)
      (fun s => (hFV s).deriv) t 0
    have hz : F 0 * V 0 = (1 : Matrix Bool Bool ℂ) := by simp [F,V]
    rw [hz] at he
    have hF : F t = HamiltonianEvolution H (-t) := by
      change NormedSpace.exp (t • A) =
        NormedSpace.exp ((-Complex.I * ((-t : ℝ) : ℂ)) • H)
      apply congrArg NormedSpace.exp
      ext i j
      simp [A, Matrix.smul_apply, Complex.real_smul]
      ring
    have hmul : HamiltonianEvolution H t * HamiltonianEvolution H (-t) = 1 := by
      rw [← hamiltonianEvolution_add, add_neg_cancel, hamiltonianEvolution_zero]
    have hm := congrArg (fun U : Matrix Bool Bool ℂ => HamiltonianEvolution H t * U) he
    change HamiltonianEvolution H t * (F t * V t) = HamiltonianEvolution H t * 1 at hm
    rw [hF, ← Matrix.mul_assoc, hmul, Matrix.one_mul, Matrix.mul_one] at hm
    exact hm.symm

private theorem tilted_normalized_y_orbit (a b c s : ℝ) (haxis : a^2+b^2 = 1) :
    ((c : ℂ) • 1 + (-Complex.I * (s : ℂ)) • tiltedCenter a b)ᴴ * pauliY *
      ((c : ℂ) • 1 + (-Complex.I * (s : ℂ)) • tiltedCenter a b) =
      ((c^2-s^2 : ℝ) : ℂ) • pauliY + ((2*c*s : ℝ) : ℂ) • tiltedQuadrature a b := by
  have hs := congrArg (fun x : ℝ => x*s^2) haxis
  ext i j
  cases i <;> cases j <;> apply Complex.ext <;>
    simp [tiltedCenter, tiltedQuadrature, PauliX, PauliZ, pauliY, permMatrix,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_re, Complex.mul_im,
      pow_two] <;>
      nlinarith

theorem tilted_center_y_orbit (hx b t : ℝ) :
    (HamiltonianEvolution (tiltedCenter hx b) t)ᴴ * pauliY *
      HamiltonianEvolution (tiltedCenter hx b) t = tiltedYOrbit hx b t := by
  by_cases hR : tiltedRadius hx b = 0
  · obtain ⟨rfl,rfl⟩ := (tilted_radius_eq_zero hx b).mp hR
    simp [tiltedCenter, tiltedRadius, tiltedYOrbit, HamiltonianEvolution]
  · let R := tiltedRadius hx b
    have hRn : R ≠ 0 := hR
    have haxis : (hx/R)^2+(b/R)^2 = 1 := by
      have hs := tilted_radius_sq hx b
      change R^2 = hx^2+b^2 at hs
      field_simp [hRn]
      nlinarith
    have hU : HamiltonianEvolution (tiltedCenter hx b) t =
        (Real.cos (R*t) : ℂ) • 1 + (-Complex.I * (Real.sin (R*t) : ℂ)) •
          tiltedCenter (hx/R) (b/R) := by
      rw [tilted_center_evolution_closed]
      ext i j
      simp [tiltedCenter, Matrix.smul_apply, Matrix.add_apply]
      ring
    rw [hU, tilted_normalized_y_orbit _ _ _ _ haxis]
    have hcos : Real.cos (2*R*t) = Real.cos (R*t)^2-Real.sin (R*t)^2 := by
      rw [show 2*R*t = 2*(R*t) by ring, Real.cos_two_mul']
    have hsin : Real.sin (2*R*t) = 2*Real.cos (R*t)*Real.sin (R*t) := by
      rw [show 2*R*t = 2*(R*t) by ring, Real.sin_two_mul]
      ring
    change _ = (Real.cos (2*R*t) : ℂ) • pauliY +
      (Real.sin (2*R*t)/R : ℂ) • tiltedQuadrature hx b
    rw [hcos,hsin]
    ext i j
    simp [tiltedQuadrature, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
    ring

noncomputable def tiltedYCoeff (hx b T : ℝ) : ℝ :=
  (phaseIntegral (2*tiltedRadius hx b) T).re

noncomputable def tiltedXCoeff (hx b T : ℝ) : ℝ :=
  (b/tiltedRadius hx b)*(phaseIntegral (2*tiltedRadius hx b) T).im

noncomputable def tiltedZCoeff (hx b T : ℝ) : ℝ :=
  (-hx/tiltedRadius hx b)*(phaseIntegral (2*tiltedRadius hx b) T).im

theorem tilted_coeff_radius_sq (hx b T : ℝ) :
    tiltedXCoeff hx b T ^ 2 + tiltedYCoeff hx b T ^ 2 + tiltedZCoeff hx b T ^ 2 =
      ‖phaseIntegral (2*tiltedRadius hx b) T‖ ^ 2 := by
  by_cases hR : tiltedRadius hx b = 0
  · obtain ⟨rfl,rfl⟩ := (tilted_radius_eq_zero hx b).mp hR
    simp [tiltedXCoeff, tiltedYCoeff, tiltedZCoeff, tiltedRadius, phaseIntegral,
      Complex.norm_real, Real.norm_eq_abs]
  · have hs := tilted_radius_sq hx b
    let z := phaseIntegral (2*tiltedRadius hx b) T
    have hq : (b/tiltedRadius hx b)^2+(-hx/tiltedRadius hx b)^2 = 1 := by
      field_simp [hR]
      nlinarith
    change ((b/tiltedRadius hx b)*z.im)^2+z.re^2+
      ((-hx/tiltedRadius hx b)*z.im)^2 = ‖z‖^2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [congrArg (fun a : ℝ => a*z.im^2) hq]

theorem tilted_coeff_radius_bound (hx b T Δ : ℝ) (hΔ : 0 < Δ)
    (hgap : Δ ≤ tiltedRadius hx b) :
    tiltedXCoeff hx b T ^ 2 + tiltedYCoeff hx b T ^ 2 + tiltedZCoeff hx b T ^ 2 ≤
      (min |T| (1/Δ)) ^ 2 := by
  rw [tilted_coeff_radius_sq]
  have hR0 := tilted_radius_nonneg hx b
  have hg : 2*Δ ≤ |2*tiltedRadius hx b| := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hR0)]
    linarith
  have hn := phase_integral_norm_le_gap (2*tiltedRadius hx b) T (2*Δ) (by positivity) hg
  have he : 2/(2*Δ) = 1/Δ := by field_simp [ne_of_gt hΔ]
  rw [he] at hn
  have hm : 0 ≤ min |T| (1/Δ) := le_min (abs_nonneg _) (by positivity)
  nlinarith [norm_nonneg (phaseIntegral (2*tiltedRadius hx b) T)]

variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]

noncomputable def tiltedHamiltonian (base : S × E → ℝ) (field : S → ℝ) (hx : ℝ) :
    Matrix (Bool × (S × E)) (Bool × (S × E)) ℂ :=
  TensorGate (1 : Matrix Bool Bool ℂ) (Matrix.diagonal (fun j => (base j : ℂ))) +
    (hx : ℂ) • TensorGate PauliX (1 : Matrix (S × E) (S × E) ℂ) +
      TensorGate PauliZ (Matrix.diagonal (fun j : S × E => (field j.1 : ℂ)))

noncomputable def tiltedIntegral (base : S × E → ℝ) (field : S → ℝ) (hx : ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (Matrix.trace (TensorGate pauliY (1 : Matrix (S × E) (S × E) ℂ) *
      (HamiltonianEvolution (tiltedHamiltonian base field hx) t * ketDensity ψ *
        (HamiltonianEvolution (tiltedHamiltonian base field hx) t)ᴴ))).re

noncomputable def integratedTiltedY (hx : ℝ) (field : S → ℝ) (T : ℝ) :
    Matrix (Bool × (S × E)) (Bool × (S × E)) ℂ :=
  Matrix.blockDiagonal (fun j : S × E =>
    (tiltedXCoeff hx (field j.1) T : ℂ) • PauliX +
      (tiltedYCoeff hx (field j.1) T : ℂ) • pauliY +
        (tiltedZCoeff hx (field j.1) T : ℂ) • PauliZ)

theorem tilted_hamiltonian_blocks (base : S × E → ℝ) (field : S → ℝ) (hx : ℝ) :
    tiltedHamiltonian base field hx = Matrix.blockDiagonal
      (fun j : S × E => (base j : ℂ) • 1 + tiltedCenter hx (field j.1)) := by
  ext ⟨a,j⟩ ⟨b,k⟩
  by_cases hjk : j = k
  · subst k
    simp [tiltedHamiltonian, TensorGate, tiltedCenter, Matrix.blockDiagonal_apply,
      Matrix.one_apply]
    ring
  · simp [tiltedHamiltonian, TensorGate, Matrix.blockDiagonal_apply,
      Matrix.one_apply, hjk]

theorem tilted_hamiltonian_hermitian (base : S × E → ℝ) (field : S → ℝ) (hx : ℝ) :
    (tiltedHamiltonian base field hx).IsHermitian := by
  rw [tilted_hamiltonian_blocks, Matrix.isHermitian_blockDiagonal_iff]
  intro j
  have hb : ((base j : ℂ) • (1 : Matrix Bool Bool ℂ)).IsHermitian := by
    change ((base j : ℂ) • (1 : Matrix Bool Bool ℂ))ᴴ = _
    simp
  exact hb.add (tilted_center_hermitian hx (field j.1))

private theorem tilted_scalar_evolution (a t : ℝ) :
    HamiltonianEvolution ((a : ℂ) • (1 : Matrix Bool Bool ℂ)) t =
      Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ)) • (1 : Matrix Bool Bool ℂ) := by
  have hd : (a : ℂ) • (1 : Matrix Bool Bool ℂ) =
      Matrix.diagonal (fun _ : Bool => (a : ℂ)) := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
  rw [hd, ← diagonal_evolution_eq_hamiltonian]
  ext i j
  simp [diagonalEvolution, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]

private theorem tilted_shifted_evolution (a hx b t : ℝ) :
    HamiltonianEvolution ((a : ℂ) • 1 + tiltedCenter hx b) t =
      Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ)) •
        HamiltonianEvolution (tiltedCenter hx b) t := by
  have hc : Commute
      ((-Complex.I * (t : ℂ)) • ((a : ℂ) • (1 : Matrix Bool Bool ℂ)))
      ((-Complex.I * (t : ℂ)) • tiltedCenter hx b) := by
    change _ * _ = _ * _
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, mul_comm]
  unfold HamiltonianEvolution
  rw [smul_add, Matrix.exp_add_of_commute _ _ hc]
  change HamiltonianEvolution ((a : ℂ) • (1 : Matrix Bool Bool ℂ)) t *
    HamiltonianEvolution (tiltedCenter hx b) t = _
  rw [tilted_scalar_evolution, Matrix.smul_mul, Matrix.one_mul]
  rfl

private theorem tilted_phase_unit (a t : ℝ) :
    star (Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ))) *
      Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ)) = 1 := by
  have hn : ‖Complex.exp (-Complex.I * (a : ℂ) * (t : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
  norm_num

private theorem tilted_evolution_blocks (base : S × E → ℝ) (field : S → ℝ)
    (hx t : ℝ) :
    HamiltonianEvolution (tiltedHamiltonian base field hx) t = Matrix.blockDiagonal
      (fun j : S × E => HamiltonianEvolution ((base j : ℂ) • 1 +
        tiltedCenter hx (field j.1)) t) := by
  letI : NormedAlgebra ℚ (Matrix Bool Bool ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [tilted_hamiltonian_blocks]
  simp only [HamiltonianEvolution, ← Matrix.blockDiagonal_smul,
    Matrix.exp_blockDiagonal]
  apply congrArg Matrix.blockDiagonal
  funext j
  exact Pi.coe_exp (ι := S × E) (𝔸 := fun _ => Matrix Bool Bool ℂ)
    ((-Complex.I * (t : ℂ)) • (fun j : S × E =>
      (base j : ℂ) • 1 + tiltedCenter hx (field j.1))) j

private theorem tilted_y_tensor_blocks :
    TensorGate pauliY (1 : Matrix (S × E) (S × E) ℂ) =
      Matrix.blockDiagonal (fun _ : S × E => pauliY) := by
  ext ⟨a,j⟩ ⟨b,k⟩
  by_cases hjk : j = k <;>
    simp [TensorGate, Matrix.blockDiagonal_apply, hjk]

/-- The entire actual evolution has the closed center-Y orbit, with no
product-state assumption and no dependence on the diagonal environment energy. -/
theorem tilted_y_orbit (base : S × E → ℝ) (field : S → ℝ) (hx t : ℝ) :
    (HamiltonianEvolution (tiltedHamiltonian base field hx) t)ᴴ *
      TensorGate pauliY (1 : Matrix (S × E) (S × E) ℂ) *
        HamiltonianEvolution (tiltedHamiltonian base field hx) t =
      Matrix.blockDiagonal (fun j : S × E => tiltedYOrbit hx (field j.1) t) := by
  rw [tilted_evolution_blocks, Matrix.blockDiagonal_conjTranspose,
    tilted_y_tensor_blocks, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  apply congrArg Matrix.blockDiagonal
  funext j
  rw [tilted_shifted_evolution]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hp := (mul_comm (Complex.exp (-Complex.I * (base j : ℂ) * (t : ℂ)))
    (star (Complex.exp (-Complex.I * (base j : ℂ) * (t : ℂ))))).trans
      (tilted_phase_unit (base j) t)
  rw [hp, one_smul, tilted_center_y_orbit]

private theorem tilted_cos_integral (ω T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.cos (ω*t)) = (phaseIntegral ω T).re := by
  let f : ℝ → ℂ := fun t => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  have hf : Continuous f := by fun_prop
  have hr (t : ℝ) : (f t).re = Real.cos (ω*t) := by
    dsimp only [f]
    have ha : Complex.I*(ω : ℂ)*(t : ℂ) = ((ω*t : ℝ) : ℂ)*Complex.I := by
      push_cast
      ring
    rw [ha, Complex.exp_ofReal_mul_I_re]
  have he : (∫ t in (0 : ℝ)..T, (f t).re) = (∫ t in (0 : ℝ)..T, f t).re :=
    Complex.reCLM.intervalIntegral_comp_comm
      (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
  simp_rw [hr] at he
  rw [show (∫ t in (0 : ℝ)..T, f t) = phaseIntegral ω T from phase_integral_eq ω T] at he
  exact he

private theorem tilted_sin_integral (ω T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.sin (ω*t)) = (phaseIntegral ω T).im := by
  let f : ℝ → ℂ := fun t => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  have hf : Continuous f := by fun_prop
  have hr (t : ℝ) : (f t).im = Real.sin (ω*t) := by
    dsimp only [f]
    have ha : Complex.I*(ω : ℂ)*(t : ℂ) = ((ω*t : ℝ) : ℂ)*Complex.I := by
      push_cast
      ring
    rw [ha, Complex.exp_ofReal_mul_I_im]
  have he : (∫ t in (0 : ℝ)..T, (f t).im) = (∫ t in (0 : ℝ)..T, f t).im :=
    Complex.imCLM.intervalIntegral_comp_comm
      (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
  simp_rw [hr] at he
  rw [show (∫ t in (0 : ℝ)..T, f t) = phaseIntegral ω T from phase_integral_eq ω T] at he
  exact he

private theorem tilted_one_block_integral (hx b T : ℝ) (ρ : Matrix Bool Bool ℂ) :
    (∫ t in (0 : ℝ)..T, (Matrix.trace (tiltedYOrbit hx b t * ρ)).re) =
      (Matrix.trace (((tiltedXCoeff hx b T : ℂ) • PauliX +
        (tiltedYCoeff hx b T : ℂ) • pauliY +
          (tiltedZCoeff hx b T : ℂ) • PauliZ) * ρ)).re := by
  let R := tiltedRadius hx b
  let y := (Matrix.trace (pauliY * ρ)).re
  let q := (Matrix.trace (tiltedQuadrature hx b * ρ)).re
  have hp (t : ℝ) : (Matrix.trace (tiltedYOrbit hx b t * ρ)).re =
      Real.cos (2*R*t)*y + (Real.sin (2*R*t)/R)*q := by
    simp only [tiltedYOrbit, R, y, q, Matrix.add_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.mul_re,
      smul_eq_mul,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im, zero_div, zero_mul, sub_zero]
  simp_rw [hp]
  rw [intervalIntegral.integral_add
    ((show Continuous (fun t : ℝ => Real.cos (2*R*t)*y) from by fun_prop).intervalIntegrable 0 T)
    ((show Continuous (fun t : ℝ => (Real.sin (2*R*t)/R)*q) from by fun_prop).intervalIntegrable 0 T),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_div]
  rw [tilted_cos_integral, tilted_sin_integral]
  simp [R, y, q, tiltedQuadrature, tiltedXCoeff, tiltedYCoeff, tiltedZCoeff,
    Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, Complex.mul_re]
  ring

/-- The real physical integral of the entire actual evolved state equals the
integrated local observable. All sector and environment coherences are retained. -/
theorem tilted_readout_integral (base : S × E → ℝ) (field : S → ℝ) (hx : ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (T : ℝ) :
    tiltedIntegral base field hx ψ T =
      (Matrix.trace (integratedTiltedY hx field T * ketDensity ψ)).re := by
  have ht (t : ℝ) :
      Matrix.trace (TensorGate pauliY (1 : Matrix (S × E) (S × E) ℂ) *
        (HamiltonianEvolution (tiltedHamiltonian base field hx) t * ketDensity ψ *
          (HamiltonianEvolution (tiltedHamiltonian base field hx) t)ᴴ)) =
      Matrix.trace (Matrix.blockDiagonal (fun j : S × E => tiltedYOrbit hx (field j.1) t) *
        ketDensity ψ) := by
    have hcycle := Matrix.trace_mul_cycle'
      (TensorGate pauliY (1 : Matrix (S × E) (S × E) ℂ))
      (HamiltonianEvolution (tiltedHamiltonian base field hx) t * ketDensity ψ)
      (HamiltonianEvolution (tiltedHamiltonian base field hx) t)ᴴ
    have he : Matrix.trace (TensorGate pauliY (1 : Matrix (S × E) (S × E) ℂ) *
        (HamiltonianEvolution (tiltedHamiltonian base field hx) t * ketDensity ψ *
          (HamiltonianEvolution (tiltedHamiltonian base field hx) t)ᴴ)) =
      Matrix.trace (((HamiltonianEvolution (tiltedHamiltonian base field hx) t)ᴴ *
        TensorGate pauliY (1 : Matrix (S × E) (S × E) ℂ) *
          HamiltonianEvolution (tiltedHamiltonian base field hx) t) * ketDensity ψ) := by
      simpa only [Matrix.mul_assoc] using hcycle
    rw [he, tilted_y_orbit]
  unfold tiltedIntegral integratedTiltedY
  simp_rw [ht, clock_readout_trace, Complex.re_sum]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (show Continuous (fun t : ℝ => (Matrix.trace (tiltedYOrbit hx (field j.1) t *
      (ketDensity ψ).submatrix (fun a => (a,j)) (fun b => (b,j)))).re) from by
        unfold tiltedYOrbit
        fun_prop).intervalIntegrable 0 T)]
  apply Finset.sum_congr rfl
  intro j _
  exact tilted_one_block_integral hx (field j.1) T _

theorem tilted_integral_base_invariant (base base' : S × E → ℝ) (field : S → ℝ)
    (hx : ℝ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (T : ℝ) :
    tiltedIntegral base field hx ψ T = tiltedIntegral base' field hx ψ T := by
  rw [tilted_readout_integral, tilted_readout_integral]

/-- A truly zero center generator still contributes its entire T times Y
readout, despite arbitrary diagonal environment energies. -/
theorem tilted_integral_zero_center (base : S × E → ℝ)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × (S × E))) (T : ℝ) :
    tiltedIntegral base (fun _ => 0) 0 ψ T =
      T * (Matrix.trace (TensorGate pauliY (1 : Matrix (S × E) (S × E) ℂ) *
        ketDensity ψ)).re := by
  rw [tilted_readout_integral]
  have hX : tiltedXCoeff 0 0 T = 0 := by simp [tiltedXCoeff, tiltedRadius]
  have hY : tiltedYCoeff 0 0 T = T := by simp [tiltedYCoeff, tiltedRadius, phaseIntegral]
  have hZ : tiltedZCoeff 0 0 T = 0 := by simp [tiltedZCoeff, tiltedRadius]
  have he : integratedTiltedY (E := E) 0 (fun _ : S => 0) T =
      (T : ℂ) • TensorGate pauliY (1 : Matrix (S × E) (S × E) ℂ) := by
    unfold integratedTiltedY
    simp_rw [hX,hY,hZ]
    simp only [Complex.ofReal_zero, zero_smul, zero_add, add_zero]
    change Matrix.blockDiagonal ((T : ℂ) • (fun _ : S × E => pauliY)) = _
    rw [Matrix.blockDiagonal_smul, ← tilted_y_tensor_blocks]
  rw [he, Matrix.smul_mul, Matrix.trace_smul]
  simp [Complex.mul_re]

end QuantumAlgorithmResearch.DenseHistory
