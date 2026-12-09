import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKernel
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceAttainment
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceFeedback
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKraus
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceHelstrom
import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GramQueryCore.GramRealization
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Late-classical qubit feedback attainment on the two-dimensional active plane

In data dimension two (`Fin 2`), the active plane `H = Y` is the entire space
(`P = I`) and there is no dormant coordinate. As shown in R56 §4 (equations
(21)--(22)), the complex-phase canonical pair

`qubitLeft r = ![A, i B]`, `qubitRight r = ![A, -i B]`

with `A = sqrt((1+r)/2)` and `B = sqrt((1-r)/2)` is normalized with inner
product `r`, and satisfies `<qubitLeft r, Y (qubitRight r)> = 0`. Therefore,
for every known left unitary `K ∈ unitaryGroup (Fin 2) ℂ` and every returned
fresh sign `s : Bool`, the raw ordinary-query branch `rawBranch2 K eta s`
produces conditional outputs with exact inner product `cos(phi - theta) * r`
separately on each branch, before any sign averaging.

Common unitary transport (`gram_equal_actual_unitary_transport`) constructs a
known 2×2 feedback gate `feedbackMatrix2` depending only on `(theta, phi)`,
the stage `n`, and the already returned sign `s : Bool`, mapping both hypotheses
from the common initial vector `qubitAnchor = ![1, 0]` to
`(qubitLeft (c^T), qubitRight (c^T))` on every complete history of length `T`.
No old flag registers are retained or mixed.

The complete chronological Kraus history matrices `historyMatrix2` and the
final binary `+Y / -Y` projective readout are packaged both as explicit matrix
Born sums and as a typed `Instrument Bool 2 2`, attaining the full R56 qubit
curve `(1 ± sqrt(1 - c^(2T))) / 2` for all `0 ≤ c` and `T : ℕ`, including the
`T = 0`, `c = 0`, and `c = 1` boundary regimes.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitFeedback

open Matrix Qatlib
open FreshDeviceKernel FreshDeviceAttainment FreshDeviceKraus FreshDeviceHelstrom
open scoped BigOperators

/-! ## 1. Raw 2D sign branches with arbitrary known unitary `K : M2` -/

/-- The two-dimensional reflection `G = 2|e₀⟩⟨e₀| - I = Z` fixing the anchor
and reversing the active rotation `rotation2`. -/
def z2 : M2 := !![1, 0; 0, -1]

theorem z2_self_adjoint : z2ᴴ = z2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [z2, Matrix.conjTranspose_apply]

theorem z2_involution : z2 * z2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [z2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem z2_rotation (eta : ℝ) :
    z2 * rotation2 eta * z2 = rotation2 (-eta) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [z2, rotation2, Matrix.mul_apply, Fin.sum_univ_two]

/-- The known sign frame `G_s` applied before and after the ordinary query. -/
def signFrame2 (s : Bool) : M2 := if s then z2 else 1

/-- The effective signed active-plane rotation `exp(-i σ_s eta Y)`. -/
def signRotation2 (eta : ℝ) (s : Bool) : M2 :=
  if s then rotation2 (-eta) else rotation2 eta

theorem signFrame2_self_adjoint (s : Bool) : (signFrame2 s)ᴴ = signFrame2 s := by
  cases s <;> simp [signFrame2, z2_self_adjoint]

theorem signFrame2_involution (s : Bool) : signFrame2 s * signFrame2 s = 1 := by
  cases s <;> simp [signFrame2, z2_involution]

theorem signFrame2_unitary (s : Bool) : signFrame2 s ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    signFrame2_self_adjoint, signFrame2_involution]

theorem signFrame2_conjugates (eta : ℝ) (s : Bool) :
    signFrame2 s * rotation2 eta * signFrame2 s = signRotation2 eta s := by
  cases s <;> simp [signFrame2, signRotation2, z2_rotation]

/-- The physical ordinary-forward qubit oracle `U_eta = K exp(-i eta Y)` with
known left unitary `K : M2`. -/
def ordinaryOracle2 (K : M2) (eta : ℝ) : M2 := K * rotation2 eta

/-- One device branch `D_s(eta) = G_s U_eta G_s` containing a single ordinary
forward oracle call between known sign frames. -/
def rawBranch2 (K : M2) (eta : ℝ) (s : Bool) : M2 :=
  signFrame2 s * ordinaryOracle2 K eta * signFrame2 s

/-- Known post-label correction `K_s† = G_s K† G_s`. -/
def branchCorrection2 (K : M2) (s : Bool) : M2 :=
  signFrame2 s * Kᴴ * signFrame2 s

theorem rawBranch2_unitary (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (eta : ℝ) (s : Bool) : rawBranch2 K eta s ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  unfold rawBranch2 ordinaryOracle2
  exact (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin 2) ℂ).mul_mem (signFrame2_unitary s)
      ((Matrix.unitaryGroup (Fin 2) ℂ).mul_mem hK (rotation2_unitary eta)))
    (signFrame2_unitary s)

theorem branchCorrection2_unitary (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (s : Bool) : branchCorrection2 K s ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hKH : Kᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.star_eq_conjTranspose] using hK.2
  unfold branchCorrection2
  exact (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem
    ((Matrix.unitaryGroup (Fin 2) ℂ).mul_mem (signFrame2_unitary s) hKH)
    (signFrame2_unitary s)

/-- Known postprocessing cancels `K` from the returned qubit branch without any
commutation assumption. -/
theorem corrected_rawBranch2 (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (eta : ℝ) (s : Bool) :
    branchCorrection2 K s * rawBranch2 K eta s = signRotation2 eta s := by
  have hKK : Kᴴ * K = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hK.1
  unfold branchCorrection2 rawBranch2 ordinaryOracle2
  calc
    (signFrame2 s * Kᴴ * signFrame2 s) *
        (signFrame2 s * (K * rotation2 eta) * signFrame2 s) =
      signFrame2 s * Kᴴ * (signFrame2 s * signFrame2 s) * K *
        rotation2 eta * signFrame2 s := by simp only [Matrix.mul_assoc]
    _ = signFrame2 s * (Kᴴ * K) * rotation2 eta * signFrame2 s := by
      rw [signFrame2_involution, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = signFrame2 s * rotation2 eta * signFrame2 s := by
      rw [hKK, Matrix.mul_one]
    _ = signRotation2 eta s := signFrame2_conjugates eta s

/-- The conditional branch cross Gram is `signRotation2 (phi - theta) s` before
any correction, for every known unitary `K`. -/
theorem rawBranch2_cross (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (s : Bool) :
    (rawBranch2 K theta s)ᴴ * rawBranch2 K phi s = signRotation2 (phi - theta) s := by
  have hKK : Kᴴ * K = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hK.1
  unfold rawBranch2 ordinaryOracle2
  calc
    (signFrame2 s * (K * rotation2 theta) * signFrame2 s)ᴴ *
        (signFrame2 s * (K * rotation2 phi) * signFrame2 s) =
      signFrame2 s * (rotation2 theta)ᴴ * Kᴴ *
        (signFrame2 s * signFrame2 s) * K * rotation2 phi * signFrame2 s := by
          simp only [Matrix.conjTranspose_mul, signFrame2_self_adjoint, Matrix.mul_assoc]
    _ = signFrame2 s * ((rotation2 theta)ᴴ * (Kᴴ * K) * rotation2 phi) *
        signFrame2 s := by
      rw [signFrame2_involution, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = signFrame2 s * ((rotation2 theta)ᴴ * rotation2 phi) * signFrame2 s := by
      rw [hKK, Matrix.mul_one]
    _ = signFrame2 s * rotation2 (phi - theta) * signFrame2 s := by
      rw [rotation2_cross]
    _ = signRotation2 (phi - theta) s := signFrame2_conjugates (phi - theta) s

theorem rawBranch2_self_gram (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (eta : ℝ) (s : Bool) :
    (rawBranch2 K eta s)ᴴ * rawBranch2 K eta s = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using (rawBranch2_unitary K hK eta s).1

/-- Uncorrected coherent qubit kernel retaining both raw sign branches. -/
def rawCoherent2 (K : M2) (eta : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  flaggedPair (rawBranch2 K eta false) (rawBranch2 K eta true)

theorem rawCoherent2_cross (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) :
    (rawCoherent2 K theta)ᴴ * rawCoherent2 K phi =
      (Real.cos (phi - theta) : ℂ) • (1 : M2) := by
  unfold rawCoherent2
  rw [flaggedPair_cross, rawBranch2_cross K hK, rawBranch2_cross K hK]
  simpa only [signRotation2, Bool.false_eq_true, if_false, if_true,
    coherent2, flaggedPair_cross, rotation2_cross, sub_zero, neg_zero] using
    coherent2_cross 0 (phi - theta)

theorem rawCoherent2_isometry (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (eta : ℝ) : (rawCoherent2 K eta)ᴴ * rawCoherent2 K eta = 1 := by
  rw [rawCoherent2_cross K hK]
  simp

/-! ## 2. R56 §4 complex-phase canonical qubit pair -/

/-- General two-component complex qubit vector `![a, b]`. -/
def qubitPlane (a b : ℂ) : Fin 2 → ℂ := ![a, b]

/-- Real parameters `(p, q)` embedded with a relative `+i` phase `![p, i q]`. -/
def qubitPhasePlane (p q : ℝ) : Fin 2 → ℂ :=
  ![(p : ℂ), Complex.I * (q : ℂ)]

/-- Left canonical qubit vector `x_r = A e₀ + i B e₁` from R56 equation (21). -/
def qubitLeft (r : ℝ) : Fin 2 → ℂ :=
  ![(amplitudeA r : ℂ), Complex.I * (amplitudeB r : ℂ)]

/-- Right canonical qubit vector `y_r = A e₀ - i B e₁` from R56 equation (21). -/
def qubitRight (r : ℝ) : Fin 2 → ℂ :=
  ![(amplitudeA r : ℂ), -Complex.I * (amplitudeB r : ℂ)]

theorem qubitLeft_eq_phasePlane (r : ℝ) :
    qubitLeft r = qubitPhasePlane (amplitudeA r) (amplitudeB r) := rfl

theorem qubitRight_eq_phasePlane (r : ℝ) :
    qubitRight r = qubitPhasePlane (amplitudeA r) (-amplitudeB r) := by
  ext i
  fin_cases i <;> simp [qubitRight, qubitPhasePlane]

theorem qubitPhasePlane_inner (p q u v : ℝ) :
    star (qubitPhasePlane p q) ⬝ᵥ qubitPhasePlane u v =
      ((p * u + q * v : ℝ) : ℂ) := by
  calc
    star (qubitPhasePlane p q) ⬝ᵥ qubitPhasePlane u v =
        (p : ℂ) * (u : ℂ) + (-Complex.I * (q : ℂ)) * (Complex.I * (v : ℂ)) := by
      simp [qubitPhasePlane, dotProduct, Fin.sum_univ_two]
    _ = (p : ℂ) * (u : ℂ) - (Complex.I * Complex.I) * ((q : ℂ) * (v : ℂ)) := by ring
    _ = ((p * u + q * v : ℝ) : ℂ) := by
      rw [Complex.I_mul_I]
      push_cast
      ring

theorem qubitPhasePlane_self (p q : ℝ) :
    star (qubitPhasePlane p q) ⬝ᵥ qubitPhasePlane p q =
      ((p ^ 2 + q ^ 2 : ℝ) : ℂ) := by
  rw [qubitPhasePlane_inner]
  congr 1
  ring

/-- The complex-phase qubit pair is normalized and has exact real overlap `r`. -/
theorem qubit_pair_gram (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    star (qubitLeft r) ⬝ᵥ qubitLeft r = 1 ∧
      star (qubitRight r) ⬝ᵥ qubitRight r = 1 ∧
      star (qubitLeft r) ⬝ᵥ qubitRight r = (r : ℂ) := by
  have hn := amplitudes_normalized r hr0 hr1
  have ho := amplitudes_overlap r hr0 hr1
  refine ⟨?_, ?_, ?_⟩
  · rw [qubitLeft_eq_phasePlane, qubitPhasePlane_self]
    exact_mod_cast hn
  · rw [qubitRight_eq_phasePlane, qubitPhasePlane_self, neg_sq]
    exact_mod_cast hn
  · rw [qubitLeft_eq_phasePlane, qubitRight_eq_phasePlane, qubitPhasePlane_inner]
    have hreal : amplitudeA r * amplitudeA r + amplitudeB r * -amplitudeB r = r := by
      nlinarith [ho]
    exact_mod_cast hreal

/-- On the complex-phase pair `(qubitLeft r, qubitRight r)`, the off-diagonal
`sin t` term in `rotation2 t` cancels identically (`-i A B sin t + i A B sin t = 0`). -/
theorem qubit_rotation2_inner (t r : ℝ) :
    star (qubitLeft r) ⬝ᵥ (rotation2 t *ᵥ qubitRight r) =
      ((Real.cos t * (amplitudeA r ^ 2 - amplitudeB r ^ 2) : ℝ) : ℂ) := by
  calc
    star (qubitLeft r) ⬝ᵥ (rotation2 t *ᵥ qubitRight r) =
        (amplitudeA r : ℂ) *
            ((Real.cos t : ℂ) * (amplitudeA r : ℂ) +
              -(Real.sin t : ℂ) * (-Complex.I * (amplitudeB r : ℂ))) +
          (-Complex.I * (amplitudeB r : ℂ)) *
            ((Real.sin t : ℂ) * (amplitudeA r : ℂ) +
              (Real.cos t : ℂ) * (-Complex.I * (amplitudeB r : ℂ))) := by
      simp [qubitLeft, qubitRight, rotation2, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    _ = (Real.cos t : ℂ) *
          ((amplitudeA r : ℂ) ^ 2 + (Complex.I * Complex.I) * (amplitudeB r : ℂ) ^ 2) := by
      ring
    _ = ((Real.cos t * (amplitudeA r ^ 2 - amplitudeB r ^ 2) : ℝ) : ℂ) := by
      rw [Complex.I_mul_I]
      push_cast
      ring

/-- Every sign `s : Bool` gives the same conditional overlap before averaging. -/
theorem qubit_signRotation2_inner (t r : ℝ) (s : Bool) :
    star (qubitLeft r) ⬝ᵥ (signRotation2 t s *ᵥ qubitRight r) =
      ((Real.cos t * (amplitudeA r ^ 2 - amplitudeB r ^ 2) : ℝ) : ℂ) := by
  cases s
  · simpa only [signRotation2, Bool.false_eq_true, ↓reduceIte] using
      qubit_rotation2_inner t r
  · simpa only [signRotation2, ↓reduceIte, Real.cos_neg] using
      qubit_rotation2_inner (-t) r

theorem rawBranch2_inner (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (s : Bool) (x y : Fin 2 → ℂ) :
    star (rawBranch2 K theta s *ᵥ x) ⬝ᵥ (rawBranch2 K phi s *ᵥ y) =
      star x ⬝ᵥ (signRotation2 (phi - theta) s *ᵥ y) := by
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    rawBranch2_cross K hK]

theorem rawBranch2_preserves_inner (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (eta : ℝ) (s : Bool) (x y : Fin 2 → ℂ) :
    star (rawBranch2 K eta s *ᵥ x) ⬝ᵥ (rawBranch2 K eta s *ᵥ y) =
      star x ⬝ᵥ y := by
  simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    rawBranch2_self_gram K hK, Matrix.vecMul_one]

/-- Exact one-step returned-label overlap `c * r` on `Fin 2` (R56 equation (22)). -/
theorem qubit_raw_inner (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : Bool) :
    star (rawBranch2 K theta s *ᵥ qubitLeft r) ⬝ᵥ
        (rawBranch2 K phi s *ᵥ qubitRight r) =
      ((Real.cos (phi - theta) * r : ℝ) : ℂ) := by
  rw [rawBranch2_inner K hK, qubit_signRotation2_inner, amplitudes_overlap r hr0 hr1]

/-- Complete one-step Gram data for the input pair and every returned sign's outputs. -/
theorem qubit_step_pair_data
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let c := Real.cos (phi - theta)
    star (qubitLeft r) ⬝ᵥ qubitLeft r = 1 ∧
      star (qubitRight r) ⬝ᵥ qubitRight r = 1 ∧
      star (qubitLeft r) ⬝ᵥ qubitRight r = (r : ℂ) ∧
      ∀ s : Bool,
        star (rawBranch2 K theta s *ᵥ qubitLeft r) ⬝ᵥ
            (rawBranch2 K theta s *ᵥ qubitLeft r) = 1 ∧
          star (rawBranch2 K phi s *ᵥ qubitRight r) ⬝ᵥ
            (rawBranch2 K phi s *ᵥ qubitRight r) = 1 ∧
          star (rawBranch2 K theta s *ᵥ qubitLeft r) ⬝ᵥ
            (rawBranch2 K phi s *ᵥ qubitRight r) = ((c * r : ℝ) : ℂ) := by
  have hgram := qubit_pair_gram r hr0 hr1
  refine ⟨hgram.1, hgram.2.1, hgram.2.2, ?_⟩
  intro s
  refine ⟨?_, ?_, qubit_raw_inner K hK theta phi r hr0 hr1 s⟩
  · rw [rawBranch2_preserves_inner K hK]
    exact hgram.1
  · rw [rawBranch2_preserves_inner K hK]
    exact hgram.2.1

/-! ## 3. Per-label feedback unitary `feedbackMatrix2` and ordinary-query circuit ledger -/

/-- Two-column matrix packing a qubit hypothesis pair on `Fin 2`. -/
def pairColumns2 (x y : Fin 2 → ℂ) : Matrix (Fin 2) Bool ℂ :=
  fun i b => if b then y i else x i

private theorem pairColumns2_gram (x y : Fin 2 → ℂ) (r : ℝ)
    (hxx : star x ⬝ᵥ x = 1) (hyy : star y ⬝ᵥ y = 1)
    (hxy : star x ⬝ᵥ y = (r : ℂ)) :
    (pairColumns2 x y)ᴴ * pairColumns2 x y =
      (fun b b' : Bool => if b = b' then 1 else (r : ℂ)) := by
  ext b b'
  cases b <;> cases b'
  · change star x ⬝ᵥ x = 1
    exact hxx
  · change star x ⬝ᵥ y = (r : ℂ)
    exact hxy
  · change star y ⬝ᵥ x = (r : ℂ)
    rw [Matrix.star_dotProduct y x, hxy]
    simp
  · change star y ⬝ᵥ y = 1
    exact hyy

/-- Equal two-column Grams on `Fin 2` yield a single common unitary `U ∈ unitaryGroup (Fin 2) ℂ`. -/
theorem common_pair_transport2 (x y u v : Fin 2 → ℂ) (r : ℝ)
    (hxx : star x ⬝ᵥ x = 1) (hyy : star y ⬝ᵥ y = 1)
    (hxy : star x ⬝ᵥ y = (r : ℂ))
    (huu : star u ⬝ᵥ u = 1) (hvv : star v ⬝ᵥ v = 1)
    (huv : star u ⬝ᵥ v = (r : ℂ)) :
    ∃ U : M2, U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ U *ᵥ x = u ∧ U *ᵥ y = v := by
  have hGram : (pairColumns2 x y)ᴴ * pairColumns2 x y =
      (pairColumns2 u v)ᴴ * pairColumns2 u v := by
    rw [pairColumns2_gram x y r hxx hyy hxy, pairColumns2_gram u v r huu hvv huv]
  obtain ⟨U, hU, hUV⟩ := Qatlib.Concepts.GramQueryCore.GramRealization.gram_equal_actual_unitary_transport
    (Fin 2) Bool (pairColumns2 x y) (pairColumns2 u v) hGram
  refine ⟨U, hU, ?_, ?_⟩
  · have h := congrArg (fun A : Matrix (Fin 2) Bool ℂ => fun i => A i false) hUV
    change U *ᵥ x = u at h
    exact h
  · have h := congrArg (fun A : Matrix (Fin 2) Bool ℂ => fun i => A i true) hUV
    change U *ᵥ y = v at h
    exact h

def qubitLeftAt (theta phi : ℝ) (n : ℕ) : Fin 2 → ℂ :=
  qubitLeft (Real.cos (phi - theta) ^ n)

def qubitRightAt (theta phi : ℝ) (n : ℕ) : Fin 2 → ℂ :=
  qubitRight (Real.cos (phi - theta) ^ n)

/-- After observing `s : Bool` at stage `n`, a single known unitary on `Fin 2`
transports both conditional outputs to `(qubitLeft (c^(n+1)), qubitRight (c^(n+1)))`. -/
theorem known_qubit_step_transport
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (s : Bool) :
    ∃ U : M2, U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      U *ᵥ (rawBranch2 K theta s *ᵥ qubitLeftAt theta phi n) = qubitLeftAt theta phi (n + 1) ∧
      U *ᵥ (rawBranch2 K phi s *ᵥ qubitRightAt theta phi n) = qubitRightAt theta phi (n + 1) := by
  let c := Real.cos (phi - theta)
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hr0 : 0 ≤ c ^ n := pow_nonneg hc0 n
  have hr1 : c ^ n ≤ 1 := pow_le_one₀ hc0 hc1
  have hd := qubit_step_pair_data K hK theta phi (c ^ n) hr0 hr1
  have hs := hd.2.2.2 s
  have hsxy : star (rawBranch2 K theta s *ᵥ qubitLeft (c ^ n)) ⬝ᵥ
      (rawBranch2 K phi s *ᵥ qubitRight (c ^ n)) = ((c ^ (n + 1) : ℝ) : ℂ) := by
    rw [hs.2.2, ← pow_succ']
  have ht := qubit_pair_gram (c ^ (n + 1)) (pow_nonneg hc0 (n + 1)) (pow_le_one₀ hc0 hc1)
  simpa only [qubitLeftAt, qubitRightAt] using common_pair_transport2
    (rawBranch2 K theta s *ᵥ qubitLeft (c ^ n))
    (rawBranch2 K phi s *ᵥ qubitRight (c ^ n))
    (qubitLeft (c ^ (n + 1)))
    (qubitRight (c ^ (n + 1)))
    (c ^ (n + 1)) hs.1 hs.2.1 hsxy ht.1 ht.2.1 ht.2.2

/-- Known per-label 2×2 feedback gate depending only on `(K, theta, phi, n, s)`,
never on the unknown true hypothesis `eta`. -/
def feedbackMatrix2
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (s : Bool) : M2 :=
  Classical.choose (known_qubit_step_transport K hK theta phi hc0 n s)

theorem feedbackMatrix2_spec
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (s : Bool) :
    feedbackMatrix2 K hK theta phi hc0 n s ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      feedbackMatrix2 K hK theta phi hc0 n s *ᵥ
        (rawBranch2 K theta s *ᵥ qubitLeftAt theta phi n) = qubitLeftAt theta phi (n + 1) ∧
      feedbackMatrix2 K hK theta phi hc0 n s *ᵥ
        (rawBranch2 K phi s *ᵥ qubitRightAt theta phi n) = qubitRightAt theta phi (n + 1) :=
  Classical.choose_spec (known_qubit_step_transport K hK theta phi hc0 n s)

/-- Chronological conditional execution on `Fin 2`: one raw device call and one
known feedback unitary per returned sign `s : Bool`. -/
def feedbackRun2
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (eta : ℝ) :
    ℕ → List Bool → (Fin 2 → ℂ) → (Fin 2 → ℂ)
  | _, [], x => x
  | n, s :: history, x =>
      feedbackRun2 K hK theta phi hc0 eta (n + 1) history
        (feedbackMatrix2 K hK theta phi hc0 n s *ᵥ (rawBranch2 K eta s *ᵥ x))

theorem feedbackRun2_left
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (history : List Bool) :
    feedbackRun2 K hK theta phi hc0 theta n history (qubitLeftAt theta phi n) =
      qubitLeftAt theta phi (n + history.length) := by
  induction history generalizing n with
  | nil => simp [feedbackRun2]
  | cons s history ih =>
      simp only [feedbackRun2]
      rw [(feedbackMatrix2_spec K hK theta phi hc0 n s).2.1]
      have hn : n + 1 + history.length = n + (history.length + 1) := by omega
      simpa only [List.length_cons, hn] using ih (n + 1)

theorem feedbackRun2_right
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (history : List Bool) :
    feedbackRun2 K hK theta phi hc0 phi n history (qubitRightAt theta phi n) =
      qubitRightAt theta phi (n + history.length) := by
  induction history generalizing n with
  | nil => simp [feedbackRun2]
  | cons s history ih =>
      simp only [feedbackRun2]
      rw [(feedbackMatrix2_spec K hK theta phi hc0 n s).2.2]
      have hn : n + 1 + history.length = n + (history.length + 1) := by omega
      simpa only [List.length_cons, hn] using ih (n + 1)

/-- The common initial basis vector `|e₀⟩ = ![1, 0]` on `Fin 2`. -/
def qubitAnchor : Fin 2 → ℂ := ![1, 0]

theorem qubitAnchor_normalized : star qubitAnchor ⬝ᵥ qubitAnchor = 1 := by
  norm_num [qubitAnchor, dotProduct, Fin.sum_univ_two]

theorem qubitAnchor_normalized_state : Qatlib.Foundations.PureStateMath.Normalized qubitAnchor := by
  rw [normalized_iff_inner_self]
  exact qubitAnchor_normalized

theorem qubitLeft_one : qubitLeft 1 = qubitAnchor := by
  ext i
  fin_cases i <;> norm_num [qubitLeft, qubitAnchor, amplitudeA, amplitudeB]

theorem qubitRight_one : qubitRight 1 = qubitAnchor := by
  ext i
  fin_cases i <;> norm_num [qubitRight, qubitAnchor, amplitudeA, amplitudeB]

theorem qubitLeftAt_zero (theta phi : ℝ) : qubitLeftAt theta phi 0 = qubitAnchor := by
  simpa only [qubitLeftAt, pow_zero] using qubitLeft_one

theorem qubitRightAt_zero (theta phi : ℝ) : qubitRightAt theta phi 0 = qubitAnchor := by
  simpa only [qubitRightAt, pow_zero] using qubitRight_one

/-- Starting from the common initial vector `qubitAnchor`, every returned sign
history reaches `qubitLeft (c^T)` under `theta` and `qubitRight (c^T)` under `phi`. -/
theorem actual_qubit_feedback_outputs
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (history : List Bool) :
    feedbackRun2 K hK theta phi hc0 theta 0 history qubitAnchor =
        qubitLeft (Real.cos (phi - theta) ^ history.length) ∧
      feedbackRun2 K hK theta phi hc0 phi 0 history qubitAnchor =
        qubitRight (Real.cos (phi - theta) ^ history.length) := by
  constructor
  · rw [← qubitLeftAt_zero theta phi]
    simpa only [zero_add, qubitLeftAt] using
      feedbackRun2_left K hK theta phi hc0 0 history
  · rw [← qubitRightAt_zero theta phi]
    simpa only [zero_add, qubitRightAt] using
      feedbackRun2_right K hK theta phi hc0 0 history

/-- Every complete returned history produces normalized terminal qubit states
with exact inner product `c ^ history.length`. -/
theorem actual_qubit_feedback_terminal_gram
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (history : List Bool) :
    let x := feedbackRun2 K hK theta phi hc0 theta 0 history qubitAnchor
    let y := feedbackRun2 K hK theta phi hc0 phi 0 history qubitAnchor
    star x ⬝ᵥ x = 1 ∧ star y ⬝ᵥ y = 1 ∧
      star x ⬝ᵥ y = ((Real.cos (phi - theta) ^ history.length : ℝ) : ℂ) := by
  dsimp only
  have h := actual_qubit_feedback_outputs K hK theta phi hc0 history
  rw [h.1, h.2]
  exact qubit_pair_gram (Real.cos (phi - theta) ^ history.length)
    (pow_nonneg hc0 history.length) (pow_le_one₀ hc0 (Real.cos_le_one _))

/-- Conditional ordinary-query circuit word on `Fin 2`, using `Step.query` once
per returned sign. -/
def feedbackWord2
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) :
    ℕ → List Bool → Circuit (Fin 2)
  | _, [] => []
  | n, s :: history =>
      Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (signFrame2 s) :: Qatlib.Foundations.QueryWordCore.Circuit.Step.query :: Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (signFrame2 s) ::
        Qatlib.Foundations.QueryWordCore.Circuit.Step.gate (feedbackMatrix2 K hK theta phi hc0 n s) ::
          feedbackWord2 K hK theta phi hc0 (n + 1) history

theorem feedbackWord2_queryCount
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (history : List Bool) :
    QueryCount (feedbackWord2 K hK theta phi hc0 n history) = history.length := by
  induction history generalizing n with
  | nil => rfl
  | cons s history ih => simp only [feedbackWord2, QueryCount, List.length_cons, ih]

theorem feedbackWord2_unitary
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (n : ℕ) (history : List Bool) :
    IsUnitaryCircuit (feedbackWord2 K hK theta phi hc0 n history) := by
  induction history generalizing n with
  | nil => exact isUnitaryCircuit_nil
  | cons s history ih =>
      simp only [feedbackWord2, isUnitaryCircuit_gate, isUnitaryCircuit_query]
      exact ⟨signFrame2_unitary s, signFrame2_unitary s,
        (feedbackMatrix2_spec K hK theta phi hc0 n s).1, ih (n + 1)⟩

theorem feedbackWord2_run
    (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (eta : ℝ)
    (n : ℕ) (history : List Bool) (x : Fin 2 → ℂ) :
    Run (ordinaryOracle2 K eta) (feedbackWord2 K hK theta phi hc0 n history) x =
      feedbackRun2 K hK theta phi hc0 eta n history x := by
  induction history generalizing n x with
  | nil => rfl
  | cons s history ih =>
      simp only [feedbackWord2, Run, ApplyGate, feedbackRun2]
      rw [ih]
      congr 1
      simp only [rawBranch2, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-! ## 4. Complete Kraus histories, typed `Instrument Bool 2 2`, and Helstrom curve -/

private theorem weight_star_mul : star flagWeight * flagWeight = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [flagWeight, map_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← pow_two, hs]
  norm_num

private theorem half_pow_cast (T : ℕ) :
    (1 / 2 : ℂ) ^ T = (((1 / 2 : ℝ) ^ T : ℝ) : ℂ) := by
  push_cast
  norm_num

section KrausAndReadout

variable (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))

/-- Unnormalized unitary step operator `U_{n,s} D_s(eta)` on `Fin 2`. -/
def stepUnitary2 (eta : ℝ) (n : ℕ) (s : Bool) : M2 :=
  feedbackMatrix2 K hK theta phi hc0 n s * rawBranch2 K eta s

theorem stepUnitary2_unitary (eta : ℝ) (n : ℕ) (s : Bool) :
    stepUnitary2 K hK theta phi hc0 eta n s ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  exact (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem
    (feedbackMatrix2_spec K hK theta phi hc0 n s).1 (rawBranch2_unitary K hK eta s)

/-- Physical Kraus operator `(1/√2) U_{n,s} D_s(eta)` for one late-classical step. -/
def stepKraus2 (eta : ℝ) (n : ℕ) (s : Bool) : M2 :=
  flagWeight • stepUnitary2 K hK theta phi hc0 eta n s

theorem stepKraus2_gram (eta : ℝ) (n : ℕ) (s : Bool) :
    (stepKraus2 K hK theta phi hc0 eta n s)ᴴ *
        stepKraus2 K hK theta phi hc0 eta n s = (1 / 2 : ℂ) • (1 : M2) := by
  have hU : (stepUnitary2 K hK theta phi hc0 eta n s)ᴴ *
      stepUnitary2 K hK theta phi hc0 eta n s = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (stepUnitary2_unitary K hK theta phi hc0 eta n s).1
  unfold stepKraus2
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, weight_star_mul, hU]

theorem stepKraus2_complete (eta : ℝ) (n : ℕ) :
    ∑ s : Bool, (stepKraus2 K hK theta phi hc0 eta n s)ᴴ *
      stepKraus2 K hK theta phi hc0 eta n s = (1 : M2) := by
  simp_rw [stepKraus2_gram]
  rw [Fintype.sum_bool, ← add_smul]
  norm_num

/-- Chronological Kraus product over a complete `T`-step Boolean sign history. -/
def historyMatrix2 (eta : ℝ) : (n T : ℕ) → History T → M2
  | _, 0, _ => 1
  | n, T + 1, (s, history) =>
      historyMatrix2 eta (n + 1) T history * stepKraus2 K hK theta phi hc0 eta n s

theorem historyMatrix2_gram (eta : ℝ) (n T : ℕ) (history : History T) :
    (historyMatrix2 K hK theta phi hc0 eta n T history)ᴴ *
      historyMatrix2 K hK theta phi hc0 eta n T history =
        (1 / 2 : ℂ) ^ T • (1 : M2) := by
  induction T generalizing n with
  | zero => simp [historyMatrix2]
  | succ T ih =>
      rcases history with ⟨s, history⟩
      change
        (historyMatrix2 K hK theta phi hc0 eta (n + 1) T history *
          stepKraus2 K hK theta phi hc0 eta n s)ᴴ *
          (historyMatrix2 K hK theta phi hc0 eta (n + 1) T history *
            stepKraus2 K hK theta phi hc0 eta n s) = _
      rw [Matrix.conjTranspose_mul]
      calc
        _ = (stepKraus2 K hK theta phi hc0 eta n s)ᴴ *
            ((historyMatrix2 K hK theta phi hc0 eta (n + 1) T history)ᴴ *
              historyMatrix2 K hK theta phi hc0 eta (n + 1) T history) *
              stepKraus2 K hK theta phi hc0 eta n s := by simp only [Matrix.mul_assoc]
        _ = (1 / 2 : ℂ) ^ T •
            ((stepKraus2 K hK theta phi hc0 eta n s)ᴴ *
              stepKraus2 K hK theta phi hc0 eta n s) := by
          rw [ih]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = _ := by rw [stepKraus2_gram, smul_smul, pow_succ]

/-- Completeness over all `2^T` histories on `Fin 2`. -/
theorem historyMatrix2_complete (eta : ℝ) (n T : ℕ) :
    ∑ history : History T, (historyMatrix2 K hK theta phi hc0 eta n T history)ᴴ *
      historyMatrix2 K hK theta phi hc0 eta n T history = (1 : M2) := by
  simp_rw [historyMatrix2_gram]
  rw [← Finset.sum_smul, history_weights_sum, one_smul]

theorem historyMatrix2_inner (eta : ℝ) (n T : ℕ) (history : History T)
    (x y : Fin 2 → ℂ) :
    star (historyMatrix2 K hK theta phi hc0 eta n T history *ᵥ x) ⬝ᵥ
        (historyMatrix2 K hK theta phi hc0 eta n T history *ᵥ y) =
      (1 / 2 : ℂ) ^ T * (star x ⬝ᵥ y) := by
  calc
    _ = star x ⬝ᵥ (((historyMatrix2 K hK theta phi hc0 eta n T history)ᴴ *
        historyMatrix2 K hK theta phi hc0 eta n T history) *ᵥ y) := by
      simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    _ = star x ⬝ᵥ ((1 / 2 : ℂ) ^ T • y) := by
      rw [historyMatrix2_gram, Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = _ := by simpa only [smul_eq_mul] using dotProduct_smul ((1 / 2 : ℂ) ^ T) (star x) y

theorem historyMatrix2_self_gram (eta : ℝ) (n T : ℕ) (history : History T)
    (x : Fin 2 → ℂ) (hx : star x ⬝ᵥ x = 1) :
    star (historyMatrix2 K hK theta phi hc0 eta n T history *ᵥ x) ⬝ᵥ
        (historyMatrix2 K hK theta phi hc0 eta n T history *ᵥ x) = (1 / 2 : ℂ) ^ T := by
  rw [historyMatrix2_inner, hx, mul_one]

theorem historyMatrix2_mass (eta : ℝ) (n T : ℕ) (history : History T)
    (x : Fin 2 → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (star (historyMatrix2 K hK theta phi hc0 eta n T history *ᵥ x) ⬝ᵥ
        (historyMatrix2 K hK theta phi hc0 eta n T history *ᵥ x)).re =
      (1 / 2 : ℝ) ^ T := by
  rw [historyMatrix2_self_gram K hK theta phi hc0 eta n T history x hx,
    half_pow_cast, Complex.ofReal_re]

theorem historyMatrix2_total_mass (eta : ℝ) (n T : ℕ)
    (x : Fin 2 → ℂ) (hx : star x ⬝ᵥ x = 1) :
    ∑ history : History T,
      (star (historyMatrix2 K hK theta phi hc0 eta n T history *ᵥ x) ⬝ᵥ
        (historyMatrix2 K hK theta phi hc0 eta n T history *ᵥ x)).re = 1 := by
  simp_rw [historyMatrix2_mass K hK theta phi hc0 eta n T _ x hx]
  have h := congrArg Complex.re (history_weights_sum T)
  simpa only [Complex.re_sum, half_pow_cast, Complex.ofReal_re, Complex.one_re] using h

theorem stepKraus2_apply (eta : ℝ) (n : ℕ) (s : Bool) (x : Fin 2 → ℂ) :
    stepKraus2 K hK theta phi hc0 eta n s *ᵥ x =
      flagWeight • (feedbackMatrix2 K hK theta phi hc0 n s *ᵥ (rawBranch2 K eta s *ᵥ x)) := by
  simp only [stepKraus2, stepUnitary2, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

private theorem feedbackRun2_smul (eta : ℝ) (n : ℕ) (history : List Bool)
    (z : ℂ) (x : Fin 2 → ℂ) :
    feedbackRun2 K hK theta phi hc0 eta n history (z • x) =
      z • feedbackRun2 K hK theta phi hc0 eta n history x := by
  induction history generalizing n x with
  | nil => rfl
  | cons s history ih =>
      simp only [feedbackRun2, Matrix.mulVec_smul]
      exact ih (n + 1) _

theorem historyMatrix2_apply (eta : ℝ) (n T : ℕ) (history : History T) (x : Fin 2 → ℂ) :
    historyMatrix2 K hK theta phi hc0 eta n T history *ᵥ x =
      flagWeight ^ T • feedbackRun2 K hK theta phi hc0 eta n (historyList history) x := by
  induction T generalizing n x with
  | zero => simp [historyMatrix2, historyList, feedbackRun2]
  | succ T ih =>
      rcases history with ⟨s, history⟩
      change (historyMatrix2 K hK theta phi hc0 eta (n + 1) T history *
        stepKraus2 K hK theta phi hc0 eta n s) *ᵥ x = _
      rw [← Matrix.mulVec_mulVec, ih, stepKraus2_apply, feedbackRun2_smul]
      simp only [historyList, feedbackRun2, pow_succ, smul_smul]

/-- Every complete history produces the exact weighted canonical qubit output. -/
theorem actual_qubit_subnormalized_outputs (T : ℕ) (history : History T) :
    historyMatrix2 K hK theta phi hc0 theta 0 T history *ᵥ qubitAnchor =
        flagWeight ^ T • qubitLeft (Real.cos (phi - theta) ^ T) ∧
      historyMatrix2 K hK theta phi hc0 phi 0 T history *ᵥ qubitAnchor =
        flagWeight ^ T • qubitRight (Real.cos (phi - theta) ^ T) := by
  have h := actual_qubit_feedback_outputs K hK theta phi hc0 (historyList history)
  rw [historyList_length] at h
  constructor
  · rw [historyMatrix2_apply, h.1]
  · rw [historyMatrix2_apply, h.2]

theorem actual_qubit_history_queryCount (n T : ℕ) (history : History T) :
    QueryCount (feedbackWord2 K hK theta phi hc0 n (historyList history)) = T := by
  rw [feedbackWord2_queryCount, historyList_length]

end KrausAndReadout

/-! ## Binary `+Y / -Y` Helstrom measurement on `Fin 2` -/

/-- Orthogonal projector onto `(|0⟩ + i|1⟩)/√2`, the symmetric Helstrom direction
for `(qubitLeft r, qubitRight r)`. -/
def plusYProjector : M2 := !![1 / 2, -Complex.I / 2; Complex.I / 2, 1 / 2]

/-- Orthogonal projector onto `(|0⟩ - i|1⟩)/√2`, the complementary outcome. -/
def minusYProjector : M2 := 1 - plusYProjector

theorem plusYProjector_self_adjoint : plusYProjectorᴴ = plusYProjector := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plusYProjector, Matrix.conjTranspose_apply]

theorem plusYProjector_idempotent : plusYProjector * plusYProjector = plusYProjector := by
  ext i j
  fin_cases i <;> fin_cases j
  · calc
      (plusYProjector * plusYProjector) 0 0 =
          (1 / 2 : ℂ) * (1 / 2 : ℂ) + (-Complex.I / 2) * (Complex.I / 2) := by
        simp [plusYProjector, Matrix.mul_apply, Fin.sum_univ_two]
      _ = (1 / 4 : ℂ) - (Complex.I * Complex.I) / 4 := by ring
      _ = plusYProjector 0 0 := by rw [Complex.I_mul_I]; norm_num [plusYProjector]
  · simp [plusYProjector, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [plusYProjector, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · calc
      (plusYProjector * plusYProjector) 1 1 =
          (Complex.I / 2) * (-Complex.I / 2) + (1 / 2 : ℂ) * (1 / 2 : ℂ) := by
        simp [plusYProjector, Matrix.mul_apply, Fin.sum_univ_two]
      _ = (1 / 4 : ℂ) - (Complex.I * Complex.I) / 4 := by ring
      _ = plusYProjector 1 1 := by rw [Complex.I_mul_I]; norm_num [plusYProjector]

theorem projector2_pair :
    plusYProjectorᴴ = plusYProjector ∧ plusYProjector * plusYProjector = plusYProjector ∧
      minusYProjectorᴴ = minusYProjector ∧ minusYProjector * minusYProjector = minusYProjector ∧
      plusYProjectorᴴ * plusYProjector + minusYProjectorᴴ * minusYProjector = 1 := by
  have hp := plusYProjector_self_adjoint
  have hpp := plusYProjector_idempotent
  have hm : minusYProjectorᴴ = minusYProjector := by
    rw [minusYProjector, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp]
  have hmm : minusYProjector * minusYProjector = minusYProjector := by
    unfold minusYProjector
    simp only [mul_sub, sub_mul, mul_one, one_mul, hpp, sub_self, sub_zero]
  refine ⟨hp, hpp, hm, hmm, ?_⟩
  rw [hp, hm, hpp, hmm, minusYProjector, add_comm]
  exact sub_add_cancel 1 plusYProjector

theorem plusYProjector_phasePlane (p q : ℝ) :
    plusYProjector *ᵥ qubitPhasePlane p q =
      qubitPhasePlane ((p + q) / 2) ((p + q) / 2) := by
  ext i
  fin_cases i
  · calc
      (plusYProjector *ᵥ qubitPhasePlane p q) 0 =
          (1 / 2 : ℂ) * (p : ℂ) + (-Complex.I / 2) * (Complex.I * (q : ℂ)) := by
        simp [plusYProjector, qubitPhasePlane, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      _ = (1 / 2 : ℂ) * (p : ℂ) - (Complex.I * Complex.I) / 2 * (q : ℂ) := by ring
      _ = qubitPhasePlane ((p + q) / 2) ((p + q) / 2) 0 := by
        rw [Complex.I_mul_I]
        simp [qubitPhasePlane]
        ring
  · calc
      (plusYProjector *ᵥ qubitPhasePlane p q) 1 =
          (Complex.I / 2) * (p : ℂ) + (1 / 2 : ℂ) * (Complex.I * (q : ℂ)) := by
        simp [plusYProjector, qubitPhasePlane, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      _ = qubitPhasePlane ((p + q) / 2) ((p + q) / 2) 1 := by
        simp [qubitPhasePlane]
        ring

theorem minusYProjector_phasePlane (p q : ℝ) :
    minusYProjector *ᵥ qubitPhasePlane p q =
      qubitPhasePlane ((p - q) / 2) ((q - p) / 2) := by
  rw [minusYProjector, Matrix.sub_mulVec, Matrix.one_mulVec, plusYProjector_phasePlane]
  ext i
  fin_cases i <;> simp [qubitPhasePlane] <;> ring

/-- Physical Born mass on `Fin 2` after applying a projector `P : M2`. -/
def bornEvent2 (P : M2) (x : Fin 2 → ℂ) : ℝ :=
  (star (P *ᵥ x) ⬝ᵥ (P *ᵥ x)).re

theorem born_plusY_phasePlane (p q : ℝ) :
    bornEvent2 plusYProjector (qubitPhasePlane p q) = (p + q) ^ 2 / 2 := by
  rw [bornEvent2, plusYProjector_phasePlane, qubitPhasePlane_self, Complex.ofReal_re]
  ring

theorem born_minusY_phasePlane (p q : ℝ) :
    bornEvent2 minusYProjector (qubitPhasePlane p q) = (p - q) ^ 2 / 2 := by
  rw [bornEvent2, minusYProjector_phasePlane, qubitPhasePlane_self, Complex.ofReal_re]
  ring

theorem qubit_pair_born (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    bornEvent2 plusYProjector (qubitLeft r) = successProbability r ∧
      bornEvent2 plusYProjector (qubitRight r) = failureProbability r ∧
      bornEvent2 minusYProjector (qubitLeft r) = failureProbability r ∧
      bornEvent2 minusYProjector (qubitRight r) = successProbability r := by
  have hn := amplitudes_normalized r hr0 hr1
  have hc := amplitudes_cross r hr0 hr1
  simp only [qubitLeft_eq_phasePlane, qubitRight_eq_phasePlane,
    born_plusY_phasePlane, born_minusY_phasePlane,
    successProbability, failureProbability]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem bornEvent2_weighted (P : M2) (x : Fin 2 → ℂ) (T : ℕ) :
    bornEvent2 P (flagWeight ^ T • x) = (1 / 2 : ℝ) ^ T * bornEvent2 P x := by
  have hz : star (flagWeight ^ T) * flagWeight ^ T = (1 / 2 : ℂ) ^ T := by
    rw [star_pow, ← mul_pow, weight_star_mul]
  have hscale (z : ℂ) (y : Fin 2 → ℂ) :
      star (z • y) ⬝ᵥ (z • y) = (star z * z) * (star y ⬝ᵥ y) := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [bornEvent2, Matrix.mulVec_smul, hscale, hz, half_pow_cast]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem history_bornEvent2_sum (P : M2) (x : Fin 2 → ℂ) (T : ℕ) :
    ∑ _ : History T, bornEvent2 P (flagWeight ^ T • x) = bornEvent2 P x := by
  have hw : ∑ _ : History T, (1 / 2 : ℝ) ^ T = 1 := by
    have h := congrArg Complex.re (history_weights_sum T)
    simpa only [Complex.re_sum, half_pow_cast, Complex.ofReal_re, Complex.one_re] using h
  simp_rw [bornEvent2_weighted]
  rw [← Finset.sum_mul, hw, one_mul]

section FullCurveAndInstrument

variable (K : M2) (hK : K ∈ Matrix.unitaryGroup (Fin 2) ℂ)
  (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))

/-- Complete-history Born readout mass on `Fin 2`, summing all `2^T` weighted
returned-label histories without postselection. -/
def actualQubitReadoutMass (P : M2) (eta : ℝ) (T : ℕ) : ℝ :=
  ∑ history : History T, bornEvent2 P
    (historyMatrix2 K hK theta phi hc0 eta 0 T history *ᵥ qubitAnchor)

theorem actual_qubit_left_mass (P : M2) (T : ℕ) :
    actualQubitReadoutMass K hK theta phi hc0 P theta T =
      bornEvent2 P (qubitLeft (Real.cos (phi - theta) ^ T)) := by
  unfold actualQubitReadoutMass
  have hout (history : History T) :=
    (actual_qubit_subnormalized_outputs K hK theta phi hc0 T history).1
  simp_rw [hout]
  exact history_bornEvent2_sum P _ T

theorem actual_qubit_right_mass (P : M2) (T : ℕ) :
    actualQubitReadoutMass K hK theta phi hc0 P phi T =
      bornEvent2 P (qubitRight (Real.cos (phi - theta) ^ T)) := by
  unfold actualQubitReadoutMass
  have hout (history : History T) :=
    (actual_qubit_subnormalized_outputs K hK theta phi hc0 T history).2
  simp_rw [hout]
  exact history_bornEvent2_sum P _ T

/-- Indexed binary Helstrom projectors on `Fin 2` (`true ↦ +Y`, `false ↦ -Y`). -/
def helstromProjector2 (b : Bool) : M2 :=
  if b then plusYProjector else minusYProjector

theorem helstromProjector2_complete :
    ∑ b : Bool, (helstromProjector2 b)ᴴ * helstromProjector2 b = (1 : M2) := by
  rw [Fintype.sum_bool]
  exact projector2_pair.2.2.2.2

/-- Single-step late-classical qubit feedback packaged as a typed `Instrument Bool 2 2`. -/
def stepInstrument2 (eta : ℝ) (n : ℕ) : Instrument Bool 2 2 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (stepKraus2 K hK theta phi hc0 eta n)
    (stepKraus2_complete K hK theta phi hc0 eta n)

/-- Complete `T`-step history feedback packaged as a typed `Instrument (History T) 2 2`. -/
def historyInstrument2 (eta : ℝ) (n T : ℕ) : Instrument (History T) 2 2 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (historyMatrix2 K hK theta phi hc0 eta n T)
    (historyMatrix2_complete K hK theta phi hc0 eta n T)

/-- Final binary `+Y / -Y` Helstrom measurement packaged as a typed `Instrument Bool 2 2`. -/
def helstromInstrument2 : Instrument Bool 2 2 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus helstromProjector2 helstromProjector2_complete

/-- Complete `T`-call late-classical qubit protocol followed by the binary Helstrom
readout, coarse-grained over the classical sign history into a single typed
`Instrument Bool 2 2`. -/
def protocolInstrument2 (eta : ℝ) (T : ℕ) : Instrument Bool 2 2 :=
  ((historyInstrument2 K hK theta phi hc0 eta 0 T).seq helstromInstrument2).coarsen Prod.snd

theorem trace_conjBranch_outerProduct_re (M : M2) (x : Fin 2 → ℂ) :
    (Matrix.trace (conjBranch M (outerProduct x))).re =
      (star (M *ᵥ x) ⬝ᵥ (M *ᵥ x)).re := by
  rw [conjBranch_outerProduct, trace_outerProduct, Complex.ofReal_re]
  have h := congrArg Complex.re (Qatlib.Foundations.PureStateMath.inner_self (M *ᵥ x))
  simpa only [Qatlib.Foundations.PureStateMath.Inner, ← Complex.ofReal_sum, Complex.ofReal_re] using h.symm

theorem instrumentProb_ofKraus_outerProduct {O : Type*} [Fintype O]
    (L : O → M2) (hL : ∑ o, (L o)ᴴ * L o = 1) (x : Fin 2 → ℂ) (o : O) :
    instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus L hL) (outerProduct x) o =
      (star (L o *ᵥ x) ⬝ᵥ (L o *ᵥ x)).re :=
  trace_conjBranch_outerProduct_re (L o) x

theorem instrumentProb_historyInstrument2 (eta : ℝ) (n T : ℕ)
    (x : Fin 2 → ℂ) (hx : star x ⬝ᵥ x = 1) (history : History T) :
    instrumentProb (historyInstrument2 K hK theta phi hc0 eta n T)
        (outerProduct x) history = (1 / 2 : ℝ) ^ T := by
  rw [historyInstrument2, instrumentProb_ofKraus_outerProduct]
  exact historyMatrix2_mass K hK theta phi hc0 eta n T history x hx

/-- The typed `Instrument Bool 2 2` probability on `outerProduct qubitAnchor`
equals the complete-history Born readout mass `actualQubitReadoutMass`. -/
theorem instrumentProb_protocolInstrument2 (eta : ℝ) (T : ℕ) (b : Bool) :
    instrumentProb (protocolInstrument2 K hK theta phi hc0 eta T)
        (outerProduct qubitAnchor) b =
      actualQubitReadoutMass K hK theta phi hc0 (helstromProjector2 b) eta T := by
  rw [protocolInstrument2, instrumentProb_coarsen, Finset.sum_filter, Fintype.sum_prod_type]
  unfold actualQubitReadoutMass
  apply Finset.sum_congr rfl
  intro history _
  have hbranch :
      (historyInstrument2 K hK theta phi hc0 eta 0 T).branch history (outerProduct qubitAnchor) =
        outerProduct (historyMatrix2 K hK theta phi hc0 eta 0 T history *ᵥ qubitAnchor) := by
    change conjBranch (historyMatrix2 K hK theta phi hc0 eta 0 T history)
        (outerProduct qubitAnchor) = _
    exact conjBranch_outerProduct _ _
  have hbool (b' : Bool) :
      instrumentProb ((historyInstrument2 K hK theta phi hc0 eta 0 T).seq helstromInstrument2)
          (outerProduct qubitAnchor) (history, b') =
        bornEvent2 (helstromProjector2 b')
          (historyMatrix2 K hK theta phi hc0 eta 0 T history *ᵥ qubitAnchor) := by
    rw [instrumentProb_seq, hbranch, helstromInstrument2,
      instrumentProb_ofKraus_outerProduct, bornEvent2]
  rw [Fintype.sum_bool]
  cases b <;> simp [hbool]

theorem successProbability_pow (c : ℝ) (T : ℕ) :
    successProbability (c ^ T) = (1 + Real.sqrt (1 - c ^ (2 * T))) / 2 := by
  unfold successProbability
  rw [← pow_mul, Nat.mul_comm T 2]

theorem failureProbability_pow (c : ℝ) (T : ℕ) :
    failureProbability (c ^ T) = (1 - Real.sqrt (1 - c ^ (2 * T))) / 2 := by
  unfold failureProbability
  rw [← pow_mul, Nat.mul_comm T 2]

/-- Full-curve late-classical qubit attainment on `Fin 2` for both the matrix
history sums and the typed `Instrument Bool 2 2`. -/
theorem actual_late_classical_qubit_fullcurve (T : ℕ) :
    let c := Real.cos (phi - theta)
    let r := c ^ T
    let ρ₀ := outerProduct qubitAnchor
    let I := fun eta => protocolInstrument2 K hK theta phi hc0 eta T
    IsDensityOperator ρ₀ ∧
      plusYProjectorᴴ * plusYProjector + minusYProjectorᴴ * minusYProjector = 1 ∧
      actualQubitReadoutMass K hK theta phi hc0 plusYProjector theta T =
        successProbability r ∧
      actualQubitReadoutMass K hK theta phi hc0 plusYProjector phi T =
        failureProbability r ∧
      actualQubitReadoutMass K hK theta phi hc0 minusYProjector theta T =
        failureProbability r ∧
      actualQubitReadoutMass K hK theta phi hc0 minusYProjector phi T =
        successProbability r ∧
      instrumentProb (I theta) ρ₀ true = (1 + Real.sqrt (1 - c ^ (2 * T))) / 2 ∧
      instrumentProb (I phi) ρ₀ true = (1 - Real.sqrt (1 - c ^ (2 * T))) / 2 ∧
      instrumentProb (I theta) ρ₀ false = (1 - Real.sqrt (1 - c ^ (2 * T))) / 2 ∧
      instrumentProb (I phi) ρ₀ false = (1 + Real.sqrt (1 - c ^ (2 * T))) / 2 := by
  let c := Real.cos (phi - theta)
  have hr0 : 0 ≤ c ^ T := pow_nonneg hc0 T
  have hr1 : c ^ T ≤ 1 := pow_le_one₀ hc0 (Real.cos_le_one _)
  have hb := qubit_pair_born (c ^ T) hr0 hr1
  have hLplus := actual_qubit_left_mass K hK theta phi hc0 plusYProjector T
  have hRplus := actual_qubit_right_mass K hK theta phi hc0 plusYProjector T
  have hLminus := actual_qubit_left_mass K hK theta phi hc0 minusYProjector T
  have hRminus := actual_qubit_right_mass K hK theta phi hc0 minusYProjector T
  refine ⟨isDensityOperator_outerProduct qubitAnchor_normalized_state,
    projector2_pair.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLplus, hb.1]
  · rw [hRplus, hb.2.1]
  · rw [hLminus, hb.2.2.1]
  · rw [hRminus, hb.2.2.2]
  · rw [instrumentProb_protocolInstrument2, helstromProjector2, if_pos rfl,
      hLplus, hb.1, successProbability_pow]
  · rw [instrumentProb_protocolInstrument2, helstromProjector2, if_pos rfl,
      hRplus, hb.2.1, failureProbability_pow]
  · rw [instrumentProb_protocolInstrument2, helstromProjector2, if_neg Bool.false_ne_true,
      hLminus, hb.2.2.1, failureProbability_pow]
  · rw [instrumentProb_protocolInstrument2, helstromProjector2, if_neg Bool.false_ne_true,
      hRminus, hb.2.2.2, successProbability_pow]

/-- Boundary regime `T = 0`: zero queries convey no information and all four
readout probabilities equal `1 / 2`. -/
theorem actual_late_classical_qubit_zero_budget :
    let ρ₀ := outerProduct qubitAnchor
    let I := fun eta => protocolInstrument2 K hK theta phi hc0 eta 0
    actualQubitReadoutMass K hK theta phi hc0 plusYProjector theta 0 = 1 / 2 ∧
      actualQubitReadoutMass K hK theta phi hc0 plusYProjector phi 0 = 1 / 2 ∧
      actualQubitReadoutMass K hK theta phi hc0 minusYProjector theta 0 = 1 / 2 ∧
      actualQubitReadoutMass K hK theta phi hc0 minusYProjector phi 0 = 1 / 2 ∧
      instrumentProb (I theta) ρ₀ true = 1 / 2 ∧
      instrumentProb (I phi) ρ₀ true = 1 / 2 ∧
      instrumentProb (I theta) ρ₀ false = 1 / 2 ∧
      instrumentProb (I phi) ρ₀ false = 1 / 2 := by
  have h := actual_late_classical_qubit_fullcurve K hK theta phi hc0 0
  have hs1 : successProbability (Real.cos (phi - theta) ^ 0) = 1 / 2 := by
    norm_num [successProbability]
  have hf1 : failureProbability (Real.cos (phi - theta) ^ 0) = 1 / 2 := by
    norm_num [failureProbability]
  have hpow : (1 + Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * 0))) / 2 = 1 / 2 := by
    norm_num
  have hpow' : (1 - Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * 0))) / 2 = 1 / 2 := by
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.2.2.1, hs1]
  · rw [h.2.2.2.1, hf1]
  · rw [h.2.2.2.2.1, hf1]
  · rw [h.2.2.2.2.2.1, hs1]
  · rw [h.2.2.2.2.2.2.1, hpow]
  · rw [h.2.2.2.2.2.2.2.1, hpow']
  · rw [h.2.2.2.2.2.2.2.2.1, hpow']
  · rw [h.2.2.2.2.2.2.2.2.2, hpow]

/-- Boundary regime `c = 1` (coincident hypotheses): at every budget `T`,
all four readout probabilities equal `1 / 2`. -/
theorem actual_late_classical_qubit_cos_one
    (hc1 : Real.cos (phi - theta) = 1) (T : ℕ) :
    let ρ₀ := outerProduct qubitAnchor
    let I := fun eta => protocolInstrument2 K hK theta phi hc0 eta T
    actualQubitReadoutMass K hK theta phi hc0 plusYProjector theta T = 1 / 2 ∧
      actualQubitReadoutMass K hK theta phi hc0 plusYProjector phi T = 1 / 2 ∧
      actualQubitReadoutMass K hK theta phi hc0 minusYProjector theta T = 1 / 2 ∧
      actualQubitReadoutMass K hK theta phi hc0 minusYProjector phi T = 1 / 2 ∧
      instrumentProb (I theta) ρ₀ true = 1 / 2 ∧
      instrumentProb (I phi) ρ₀ true = 1 / 2 ∧
      instrumentProb (I theta) ρ₀ false = 1 / 2 ∧
      instrumentProb (I phi) ρ₀ false = 1 / 2 := by
  have h := actual_late_classical_qubit_fullcurve K hK theta phi hc0 T
  have hs1 : successProbability (Real.cos (phi - theta) ^ T) = 1 / 2 := by
    rw [hc1]
    norm_num [successProbability]
  have hf1 : failureProbability (Real.cos (phi - theta) ^ T) = 1 / 2 := by
    rw [hc1]
    norm_num [failureProbability]
  have hpow : (1 + Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T))) / 2 = 1 / 2 := by
    rw [hc1]
    norm_num
  have hpow' : (1 - Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T))) / 2 = 1 / 2 := by
    rw [hc1]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.2.2.1, hs1]
  · rw [h.2.2.2.1, hf1]
  · rw [h.2.2.2.2.1, hf1]
  · rw [h.2.2.2.2.2.1, hs1]
  · rw [h.2.2.2.2.2.2.1, hpow]
  · rw [h.2.2.2.2.2.2.2.1, hpow']
  · rw [h.2.2.2.2.2.2.2.2.1, hpow']
  · rw [h.2.2.2.2.2.2.2.2.2, hpow]

/-- Boundary regime `c = 0` with `T + 1` calls: one or more calls achieve
perfect discrimination (`1` and `0`). -/
theorem actual_late_classical_qubit_cos_zero
    (hc_zero : Real.cos (phi - theta) = 0) (T : ℕ) :
    let ρ₀ := outerProduct qubitAnchor
    let I := fun eta => protocolInstrument2 K hK theta phi hc0 eta (T + 1)
    actualQubitReadoutMass K hK theta phi hc0 plusYProjector theta (T + 1) = 1 ∧
      actualQubitReadoutMass K hK theta phi hc0 plusYProjector phi (T + 1) = 0 ∧
      actualQubitReadoutMass K hK theta phi hc0 minusYProjector theta (T + 1) = 0 ∧
      actualQubitReadoutMass K hK theta phi hc0 minusYProjector phi (T + 1) = 1 ∧
      instrumentProb (I theta) ρ₀ true = 1 ∧
      instrumentProb (I phi) ρ₀ true = 0 ∧
      instrumentProb (I theta) ρ₀ false = 0 ∧
      instrumentProb (I phi) ρ₀ false = 1 := by
  have h := actual_late_classical_qubit_fullcurve K hK theta phi hc0 (T + 1)
  have hne : T + 1 ≠ 0 := Nat.succ_ne_zero T
  have hne2 : 2 * (T + 1) ≠ 0 := by omega
  have hs0 : successProbability (Real.cos (phi - theta) ^ (T + 1)) = 1 := by
    rw [hc_zero, zero_pow hne]
    norm_num [successProbability]
  have hf0 : failureProbability (Real.cos (phi - theta) ^ (T + 1)) = 0 := by
    rw [hc_zero, zero_pow hne]
    norm_num [failureProbability]
  have hpow : (1 + Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * (T + 1)))) / 2 = 1 := by
    rw [hc_zero, zero_pow hne2]
    norm_num
  have hpow' : (1 - Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * (T + 1)))) / 2 = 0 := by
    rw [hc_zero, zero_pow hne2]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.2.2.1, hs0]
  · rw [h.2.2.2.1, hf0]
  · rw [h.2.2.2.2.1, hf0]
  · rw [h.2.2.2.2.2.1, hs0]
  · rw [h.2.2.2.2.2.2.1, hpow]
  · rw [h.2.2.2.2.2.2.2.1, hpow']
  · rw [h.2.2.2.2.2.2.2.2.1, hpow']
  · rw [h.2.2.2.2.2.2.2.2.2, hpow]

end FullCurveAndInstrument

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitFeedback
