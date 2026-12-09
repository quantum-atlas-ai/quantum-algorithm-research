import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring.RingNF

/-!

# Qubit rotations, forward queries, and exact three-query operator error
-/

open scoped Matrix.Norms.L2Operator ComplexConjugate
open Matrix

namespace QuasistaticQSP

/-- Qubit operators in the orthonormal basis `(|+⟩, i|-⟩)`. -/
abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

/-- Physical phase rotation `exp(i a Z)`, in the signal eigenbasis. -/
noncomputable def phase (a : ℝ) : Qubit :=
  !![(Real.cos a : ℂ), -(Real.sin a : ℂ);
     (Real.sin a : ℂ), (Real.cos a : ℂ)]

/-- Diagonal matrix with the two indicated entries. -/
def diag (u v : ℂ) : Qubit := !![u, 0; 0, v]

/-- Forward signal query `exp(i θ X)`, in the signal eigenbasis. -/
noncomputable def signal (θ : ℝ) : Qubit :=
  diag ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)
       ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)

/-- Signal query parameterized by the original real signal `x`. -/
noncomputable def query (x : ℝ) : Qubit := signal (Real.arccos x)

/-- The ideal Pauli X gate in the signal eigenbasis. -/
def bitFlip : Qubit := diag 1 (-1)

local macro "entries" : tactic =>
  `(tactic| (ext i j : 2; fin_cases i <;> fin_cases j))

/-- Multiplying phases adds their angles. -/
theorem phase_mul (a b : ℝ) : phase a * phase b = phase (a + b) := by
  entries <;> simp [phase, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Zero phase is the identity. -/
@[simp] theorem phase_zero : phase 0 = 1 := by
  entries <;> simp [phase]

/-- Taking the adjoint negates the phase. -/
theorem phase_adj (a : ℝ) : (phase a)ᴴ = phase (-a) := by
  entries <;> simp [phase, Matrix.conjTranspose_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- The adjoint of a signal query negates its angle. -/
theorem signal_adj (θ : ℝ) : (signal θ)ᴴ = signal (-θ) := by
  entries <;> simp [signal, diag, Matrix.conjTranspose_apply, sub_eq_add_neg,
    -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Forward queries add their angles when adjacent. -/
theorem signal_mul (a b : ℝ) : signal a * signal b = signal (a + b) := by
  entries <;> simp [signal, diag, Matrix.mul_apply, Fin.sum_univ_two,
    Real.cos_add, Real.sin_add] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Zero signal angle gives the identity. -/
@[simp] theorem signal_zero : signal 0 = 1 := by
  entries <;> simp [signal, diag]

/-- Ideal X gates commute with every signal query. -/
theorem x_signal (θ : ℝ) : bitFlip * signal θ = signal θ * bitFlip := by
  entries <;> simp [bitFlip, signal, diag, Matrix.mul_apply, Fin.sum_univ_two]

/-- The ideal X gate is an involution. -/
@[simp] theorem x_sq : bitFlip * bitFlip = 1 := by
  entries <;> simp [bitFlip, diag, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli X conjugation reverses a phase angle, implementing a negative drift sign. -/
theorem x_phase (a : ℝ) : bitFlip * phase a * bitFlip = phase (-a) := by
  entries <;> simp [bitFlip, phase, diag, Matrix.mul_apply, Fin.sum_univ_two]

/-- The two quarter-turn phases reverse a query under conjugation. -/
theorem quarter_cancel (θ : ℝ) :
    signal θ * phase (Real.pi / 2) * signal θ * phase (-(Real.pi / 2)) = 1 := by
  have h : signal θ * phase (Real.pi / 2) = phase (Real.pi / 2) * signal (-θ) := by
    entries <;> simp [signal, phase, diag, Matrix.mul_apply, Fin.sum_univ_two,
      Real.sin_pi_div_two, Real.cos_pi_div_two, sub_eq_add_neg]
  rw [h]
  calc
    _ = phase (Real.pi / 2) * (signal (-θ) * signal θ) * phase (-(Real.pi / 2)) := by
      simp only [mul_assoc]
    _ = 1 := by simp [signal_mul, phase_mul]

/-- Every physical phase rotation is unitary. -/
theorem phase_unitary (a : ℝ) : phase a ∈ unitary Qubit := by
  rw [Unitary.mem_iff]
  change (phase a)ᴴ * phase a = 1 ∧ phase a * (phase a)ᴴ = 1
  simp [phase_adj, phase_mul]

/-- Every signal query is unitary. -/
theorem signal_unitary (θ : ℝ) : signal θ ∈ unitary Qubit := by
  rw [Unitary.mem_iff]
  change (signal θ)ᴴ * signal θ = 1 ∧ signal θ * (signal θ)ᴴ = 1
  simp [signal_adj, signal_mul]

/-- Left multiplication by a unitary preserves the qubit operator norm. -/
theorem norm_unitary_left {A : Qubit} (h : A ∈ unitary Qubit) (B : Qubit) :
    ‖A * B‖ = ‖B‖ :=
  CStarRing.norm_coe_unitary_mul ⟨A, h⟩ B

/-- Right multiplication by a unitary preserves the qubit operator norm. -/
theorem norm_unitary_right (A : Qubit) {B : Qubit} (h : B ∈ unitary Qubit) :
    ‖A * B‖ = ‖A‖ :=
  CStarRing.norm_mul_coe_unitary A ⟨B, h⟩

/-- A quarter-turn conjugation changes the sign of the signal angle. -/
theorem quarter_conj (θ : ℝ) :
    phase (Real.pi / 2) * signal θ * phase (-(Real.pi / 2)) = signal (-θ) := by
  entries <;> simp [signal, phase, diag, Matrix.mul_apply, Fin.sum_univ_two,
    Real.sin_pi_div_two, Real.cos_pi_div_two, sub_eq_add_neg]

/-- The four phase pulses with signs `-,-,+,+` implement this three-query block. -/
noncomputable def block (a b θ e : ℝ) : Qubit :=
  phase (a - e) * signal θ * phase (Real.pi / 2 - e) *
    signal θ * phase (-(Real.pi / 2) + e) * signal θ * phase (b + e)

/-- Moving the two quarter-turns through a query exposes the commutator word. -/
theorem block_rewrite (a b θ e : ℝ) :
    block a b θ e =
      phase a * ((phase (-e) * signal θ * phase (-e) * signal (-θ)) *
        (phase e * signal θ * phase e)) * phase b := by
  unfold block
  rw [sub_eq_add_neg, ← phase_mul, sub_eq_add_neg, ← phase_mul,
    add_comm (-(Real.pi / 2)) e, ← phase_mul, add_comm b e, ← phase_mul]
  rw [show phase (Real.pi / 2) * phase (-e) = phase (-e) * phase (Real.pi / 2) by
    rw [phase_mul, phase_mul, add_comm]]
  rw [show phase e * phase (-(Real.pi / 2)) = phase (-(Real.pi / 2)) * phase e by
    rw [phase_mul, phase_mul, add_comm]]
  calc
    _ = phase a * ((phase (-e) * signal θ * phase (-e)) *
          (phase (Real.pi / 2) * signal θ * phase (-(Real.pi / 2))) *
          (phase e * signal θ * phase e)) * phase b := by simp only [mul_assoc]
    _ = _ := by rw [quarter_conj]

/-- The three-query block reproduces its nominal one-query operator at zero drift. -/
@[simp] theorem block_zero (a b θ : ℝ) : block a b θ 0 = phase a * signal θ * phase b := by
  simp [block_rewrite, signal_mul]

/-- The commutator of the two rotated drift pulses is a multiple of the Pauli X gate. -/
theorem drift_commutator (θ e : ℝ) :
    let h := phase e
    let k := signal θ * h * signal (-θ)
    h * k - k * h =
      ((2 : ℂ) * Complex.I * (Real.sin (2 * θ) : ℂ) * (Real.sin e : ℂ)^2) • bitFlip := by
  dsimp only
  entries <;>
    simp [phase, signal, diag, bitFlip,
      two_mul θ, Real.sin_add, Matrix.sub_apply, Matrix.smul_apply] <;> ring

/-- The Pauli X gate is unitary. -/
theorem bitFlip_unitary : bitFlip ∈ unitary Qubit := by
  have h : bitFlipᴴ = bitFlip := by
    entries <;> simp [bitFlip, diag, Matrix.conjTranspose_apply]
  rw [Unitary.mem_iff]
  change bitFlipᴴ * bitFlip = 1 ∧ bitFlip * bitFlipᴴ = 1
  simp [h]

/-- The three-query block has this exact full-matrix operator-norm error. -/
theorem block_error (a b θ e : ℝ) :
    ‖block a b θ e - phase a * signal θ * phase b‖ =
      2 * |Real.sin (2 * θ)| * Real.sin e ^ 2 := by
  let h := phase e
  let hi := phase (-e)
  let w := signal θ
  let wi := signal (-θ)
  let k := w * h * wi
  let ki := w * hi * wi
  have hhi : hi * h = 1 := by simp [hi, h, phase_mul]
  have wh : wi * w = 1 := by simp [wi, w, signal_mul]
  have ww : w * wi = 1 := by simp [wi, w, signal_mul]
  have hki : ki * k = 1 := by
    calc
      _ = w * hi * (wi * w) * h * wi := by simp only [ki, k, mul_assoc]
      _ = 1 := by rw [wh, mul_one, mul_assoc w hi h, hhi, mul_one, ww]
  have eq : block a b θ e - phase a * w * phase b =
      phase a * hi * ki * (h * k - k * h) * w * phase b := by
    rw [block_rewrite]
    rw [mul_sub, sub_mul, sub_mul]
    congr 1
    · change phase a * ((hi * w * hi * wi) * (h * w * h)) * phase b =
        phase a * hi * ki * (h * k) * w * phase b
      calc
        _ = phase a * hi * ki * h * w * h * (wi * w) * phase b := by
          rw [wh, mul_one]
          simp only [ki, mul_assoc]
        _ = _ := by simp only [k, mul_assoc]
    · symm
      calc
        _ = phase a * (hi * (ki * k) * h) * w * phase b := by simp only [mul_assoc]
        _ = _ := by rw [hki, mul_one, hhi, mul_one]
  rw [eq, norm_unitary_right _ (phase_unitary b), norm_unitary_right _ (signal_unitary θ)]
  have hu : phase a * hi * ki ∈ unitary Qubit :=
    (unitary Qubit).mul_mem ((unitary Qubit).mul_mem (phase_unitary a) (phase_unitary (-e)))
      ((unitary Qubit).mul_mem ((unitary Qubit).mul_mem (signal_unitary θ) (phase_unitary (-e)))
        (signal_unitary (-θ)))
  rw [norm_unitary_left hu]
  change ‖phase e * (signal θ * phase e * signal (-θ)) -
    (signal θ * phase e * signal (-θ)) * phase e‖ = _
  rw [drift_commutator, norm_smul, CStarRing.norm_of_mem_unitary bitFlip_unitary]
  simp [-Complex.ofReal_sin, Real.norm_eq_abs, sq_abs]

end QuasistaticQSP
