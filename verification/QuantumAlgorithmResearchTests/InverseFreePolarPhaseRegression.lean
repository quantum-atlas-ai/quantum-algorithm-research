import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarPhaseCoordinates
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarLeakageProbes
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ChannelTheory.Stinespring

set_option autoImplicit false
open Matrix QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Matrix.Norms.L2Operator

-- Full actual-matrix types, not an assumed phase oracle or derivative certificate.
example (a : ℝ) (x : Fin 3 → ℝ) (h : a^2 + polarVectorSq x = 1) :
    polarQuaternion a x ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  polar_quaternion_unitary a x h

example (a s0 : ℝ) (x s : Fin 3 → ℝ) (j : Fin 3) :
    polarAxisProduct (polarQuaternion a x * polarHermitian s0 s) j =
      (s0 : ℂ)^2 * ((a : ℂ) + Complex.I * x j)^2 +
      ((x ⬝ᵥ s : ℝ) - Complex.I * polarMix a x s j)^2 :=
  polar_axis_product_exact a s0 x s j

example (a : ℝ) (x s : Fin 3 → ℝ) :
    (x ⬝ᵥ s)^2 + polarVectorSq (polarMix a x s) =
      (a^2 + polarVectorSq x) * polarVectorSq s := polar_mix_norm a x s

example (a s0 : ℝ) (x s : Fin 3 → ℝ)
    (h : a^2 + polarVectorSq x = 1) (j : Fin 3) :
    ‖polarAxisProduct (polarQuaternion a x * polarHermitian s0 s) j -
      (s0 : ℂ)^2 * ((a : ℂ) + Complex.I * x j)^2‖ ≤ polarVectorSq s :=
  polar_axis_product_quadratic_error a s0 x s h j

example (B : Operator 2) (j : Fin 3) (z : ℂ) (hz : ‖z‖ = 1) :
    polarAxisProduct (z • B) j = polarAxisProduct B j :=
  polar_axis_product_phase_invariant B j z hz

-- An anisotropic, noncommuting polar factor must not be replaced by S=I.
example : polarQuaternion 0 ![0, 0, 1] * polarHermitian 1 ![1/10, 0, 0] ≠
    polarHermitian 1 ![1/10, 0, 0] * polarQuaternion 0 ![0, 0, 1] := by
  intro h
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hi := congrArg (fun B : Operator 2 => (B 0 1).im) h
  norm_num [polarQuaternion, polarHermitian, pauliObservable, pauliMatrix,
    pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.one_apply, h21, Fin.sum_univ_succ] at hi

private theorem saturated_y :
    polarAxisProduct (polarQuaternion 0 ![0, 0, 1] * polarHermitian 1 ![1/10, 0, 0]) 1 =
      -(1/100 : ℂ) := by
  rw [polar_axis_product_exact]
  norm_num [polarMix, dotProduct, cross_apply, Fin.sum_univ_succ]
  ring_nf
  norm_num [Complex.I_sq]

-- The quadratic error bound is sharp; this is a nonzero error, not only a zero case.
example :
    ‖polarAxisProduct (polarQuaternion 0 ![0, 0, 1] * polarHermitian 1 ![1/10, 0, 0]) 1‖ =
      polarVectorSq ![1/10, 0, 0] := by
  rw [saturated_y]
  norm_num [polarVectorSq, Fin.sum_univ_succ]

private noncomputable def localX : Fin 3 → ℝ := ![40/401, 0, 0]
private noncomputable def localS : Fin 3 → ℝ := ![1/512, 1/512, 0]

-- Rational data genuinely lie inside the analytic inverse's coordinate neighborhood.
example : (399/401 : ℝ)^2 + polarVectorSq localX = 1 ∧
    polarVectorSq localX ≤ (1/8 : ℝ)^2 ∧ polarVectorSq localS ≤ (1/64 : ℝ)^2 := by
  norm_num [polarVectorSq, localX, localS, Fin.sum_univ_succ]

example (j : Fin 3) :
    ‖polarAxisProduct (polarQuaternion (399/401) localX * polarHermitian 1 localS) j -
      ((399/401 : ℂ) + Complex.I * localX j)^2‖ ≤ 1/131072 := by
  have h : (399/401 : ℝ)^2 + polarVectorSq localX = 1 := by
    norm_num [polarVectorSq, localX, Fin.sum_univ_succ]
  have he := polar_axis_product_quadratic_error (399/401) 1 localX localS h j
  norm_num [polarVectorSq, localS, Fin.sum_univ_succ] at he
  exact he

#print axioms polar_quaternion_unitary
#print axioms polar_hermitian
#print axioms polar_axis_diagonals
#print axioms polar_axis_product_exact
#print axioms polar_mix_norm
#print axioms polar_axis_product_quadratic_error
#print axioms polar_axis_product_scalar
#print axioms polar_axis_product_phase_invariant

example (a s0 : ℝ) (x s : Fin 3 → ℝ)
    (h : a^2 + polarVectorSq x = 1) (hx : polarVectorSq x ≤ 1/64)
    (hs0 : 7/8 ≤ s0) (hs : polarVectorSq s ≤ 1/4096) (j : Fin 3) :
    1/2 ≤ (polarAxisProduct (polarQuaternion a x * polarHermitian s0 s) j).re :=
  polar_axis_product_re_lower a s0 x s h hx hs0 hs j

-- A local nontrivial rational quaternion has no vanishing measured phase product.
example (j : Fin 3) :
    polarAxisProduct (polarQuaternion (399/401) localX * polarHermitian 1 localS) j ≠ 0 := by
  have h := polar_axis_product_re_lower (399/401) 1 localX localS
    (by norm_num [polarVectorSq, localX, Fin.sum_univ_succ])
    (by norm_num [polarVectorSq, localX, Fin.sum_univ_succ]) (by norm_num)
    (by norm_num [polarVectorSq, localS, Fin.sum_univ_succ]) j
  intro hz
  rw [hz] at h
  norm_num at h

#print axioms polar_axis_product_parts
#print axioms polar_axis_product_re_lower

example (k : Fin 4) : Qatlib.Foundations.PureStateMath.Normalized (polarLeakageProbe k) := polar_leakage_probe_normalized k

example (d : ℕ) (F : Matrix (Fin d) (Fin 2) ℂ) :
    polarLeakageReconstruct (polarLeakageMass F) = F.conjTranspose * F :=
  polar_leakage_reconstruction F

-- Empty output retains the correct zero Gram, rather than requiring an isometry.
example (F : Matrix (Fin 0) (Fin 2) ℂ) :
    polarLeakageReconstruct (polarLeakageMass F) = 0 := by
  rw [polar_leakage_reconstruction]
  ext i j
  simp [Matrix.mul_apply]

private noncomputable def phaseLeakage : Matrix (Fin 1) (Fin 2) ℂ :=
  fun _ => ![1/2, Complex.I/2]

-- The +i input interferes destructively; this fixes the imaginary reconstruction sign.
example : polarLeakageMass phaseLeakage 3 = 0 := by
  unfold polarLeakageMass
  have h : phaseLeakage *ᵥ polarLeakageProbe 3 = 0 := by
    ext i
    simp [phaseLeakage, polarLeakageProbe, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring_nf
    norm_num [Complex.I_sq]
  rw [h]
  simp [toEuclidean_fromVec]

example : polarLeakageReconstruct (polarLeakageMass phaseLeakage) =
    (!![1/4, Complex.I/4; -Complex.I/4, 1/4] : Operator 2) := by
  rw [polar_leakage_reconstruction]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseLeakage, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
    <;> ring_nf
  all_goals norm_num [Complex.I_sq]

example (d : ℕ) (F : Matrix (Fin d) (Fin 2) ℂ) (z : ℂ) (hz : ‖z‖ = 1) (k : Fin 4) :
    polarLeakageMass (z • F) k = polarLeakageMass F k := polar_leakage_mass_phase F z hz k

#print axioms polar_leakage_probe_normalized
#print axioms polar_leakage_mass_nonneg
#print axioms polar_leakage_reconstruction
#print axioms polar_leakage_mass_phase
