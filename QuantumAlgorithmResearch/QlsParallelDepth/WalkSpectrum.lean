module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!

The masked kernel of an invertible system and the signal-sector walk action.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.WalkSpectrum

/-- Delete the distinguished right-hand-side coordinate. -/
def mask {I : Type*} [DecidableEq I] (b : I) : (I → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun v i := if i = b then 0 else v i
  map_add' v w := by ext i; by_cases h : i = b <;> simp [h]
  map_smul' c v := by ext i; by_cases h : i = b <;> simp [h]

/-- Deleting a coordinate annihilates exactly the vectors on that basis line. -/
theorem mask_eq_zero_iff {I : Type*} [DecidableEq I] (b : I) (v : I → ℂ) :
    mask b v = 0 ↔ v = v b • Pi.single b 1 := by
  constructor
  · intro h
    funext i
    by_cases hi : i = b
    · subst i
      simp
    · have hv := congrFun h i
      simpa [mask, hi] using hv
  · intro h
    funext i
    by_cases hi : i = b
    · simp [mask, hi]
    · have hv := congrFun h i
      simp [mask, hi]
      simpa [hi] using hv

/-- The two-sector Hermitian embedding acts on a pair by the two masked products. -/
def carrier {I : Type*} [DecidableEq I] (A : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (b : I)
    (xy : (I → ℂ) × (I → ℂ)) : (I → ℂ) × (I → ℂ) :=
  (A (mask b xy.2), mask b (A xy.1))

/-- The first sector of the carrier kernel is precisely the solution line,
and the second is the distinguished right-hand-side line. -/
theorem carrier_kernel_iff {I : Type*} [DecidableEq I] (A : (I → ℂ) ≃ₗ[ℂ] (I → ℂ))
    (b : I) (x y : I → ℂ) :
    carrier A b (x, y) = 0 ↔
      x = A x b • A.symm (Pi.single b 1) ∧ y = y b • Pi.single b 1 := by
  change (A (mask b y), mask b (A x)) = (0, 0) ↔ _
  rw [Prod.mk.injEq, mask_eq_zero_iff]
  have hA : A (mask b y) = 0 ↔ mask b y = 0 := by
    constructor
    · intro h
      apply A.injective
      simpa only [map_zero] using h
    · intro h
      simp only [h, map_zero]
  rw [hA, mask_eq_zero_iff, and_comm]
  constructor
  · rintro ⟨hx, hy⟩
    have hm := congrArg A.symm hx
    exact ⟨by simpa using hm, hy⟩
  · rintro ⟨hx, hy⟩
    have hm := congrArg A hx
    exact ⟨by simpa using hm, hy⟩

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The reflected walk, with the projection applied after the Hermitian involution. -/
def reflectedWalk (P U : E →ₗ[ℂ] E) : E →ₗ[ℂ] E := (2 : ℂ) • P.comp U - U

/-- The phase-shifted squared walk used by the zero-phase filter. -/
def shiftedWalk (P U : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  -((reflectedWalk P U).comp (reflectedWalk P U))

/-- A compression eigenvector generates a two-dimensional invariant action
on the signal vector and its involution image. -/
theorem reflectedWalk_signal (P U : E →ₗ[ℂ] E) (e : E) (eigen : ℂ)
    (hP : P e = e) (hU : U (U e) = e) (hEig : P (U e) = eigen • e) :
    reflectedWalk P U e = (2 * eigen) • e - U e ∧
      reflectedWalk P U (U e) = e := by
  constructor
  · simp only [reflectedWalk, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      hEig, smul_smul]
  · simp [reflectedWalk, hU, hP, two_smul]

/-- The root equation of the two-dimensional action yields an actual walk eigenvector equation. -/
theorem shiftedWalk_root (P U : E →ₗ[ℂ] E) (e : E) (eigen z : ℂ)
    (hP : P e = e) (hU : U (U e) = e) (hEig : P (U e) = eigen • e)
    (hz : z * (2 * eigen) - 1 = z * z) :
    shiftedWalk P U (z • e - U e) = (-(z * z)) • (z • e - U e) := by
  obtain ⟨h1, h2⟩ := reflectedWalk_signal P U e eigen hP hU hEig
  have heig : reflectedWalk P U (z • e - U e) = z • (z • e - U e) := by
    rw [map_sub, map_smul, h1, h2, smul_sub, smul_sub, smul_smul, smul_smul, ← hz, sub_smul,
      one_smul]
    abel
  simp only [shiftedWalk, LinearMap.neg_apply, LinearMap.comp_apply, heig, map_smul, smul_smul,
    neg_smul]

/-- A zero compression eigenvector is fixed by the phase-shifted walk. -/
theorem shiftedWalk_at_zero (P U : E →ₗ[ℂ] E) (e : E)
    (hP : P e = e) (hU : U (U e) = e) (hzero : P (U e) = 0) :
    shiftedWalk P U e = e := by
  have hEig : P (U e) = (0 : ℂ) • e := by simpa using hzero
  obtain ⟨h1, h2⟩ := reflectedWalk_signal P U e 0 hP hU hEig
  simp only [mul_zero, zero_smul, zero_sub] at h1
  simp [shiftedWalk, h1, h2]

/-- The walk phase (2\arcsin λ) is at least twice the compressed spectral gap. -/
theorem shiftedPhase_gap (eigen gap : ℝ) (hEig0 : -1 ≤ eigen) (hEig1 : eigen ≤ 1)
    (hgap : gap ≤ |eigen|) : 2 * gap ≤ |2 * Real.arcsin eigen| := by
  have h := Real.abs_sin_le_abs (x := Real.arcsin eigen)
  rw [Real.sin_arcsin hEig0 hEig1] at h
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (hgap.trans h) (by norm_num)

/-- For a real compression angle, the root `exp(i(π/2 - θ))` produces the
eigenvalue `exp(-2 i θ)` of the shifted walk. -/
theorem shiftedWalk_phase (P U : E →ₗ[ℂ] E) (e : E) (θ : ℝ)
    (hP : P e = e) (hU : U (U e) = e) (hEig : P (U e) = (Real.sin θ : ℂ) • e) :
    let z := Complex.exp (((Real.pi / 2 - θ : ℝ) : ℂ) * Complex.I)
    shiftedWalk P U (z • e - U e) =
      Complex.exp (((-2 * θ : ℝ) : ℂ) * Complex.I) • (z • e - U e) := by
  let β := Real.pi / 2 - θ
  let z := Complex.exp ((β : ℂ) * Complex.I)
  have hzinv : z⁻¹ = Complex.exp (((-β : ℝ) : ℂ) * Complex.I) := by
    simp [z, Complex.exp_neg, neg_mul]
  have hsum : z + z⁻¹ = 2 * (Real.sin θ : ℂ) := by
    rw [hzinv]
    dsimp only [z]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [show Real.cos β = Real.sin θ by exact Real.cos_pi_div_two_sub θ]
    ring
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hroot : z * (2 * (Real.sin θ : ℂ)) - 1 = z * z := by
    rw [← hsum, mul_add, mul_inv_cancel₀ hz, add_sub_cancel_right]
  have heig := shiftedWalk_root P U e (Real.sin θ : ℂ) z hP hU hEig hroot
  have hphase : -(z * z) = Complex.exp (((-2 * θ : ℝ) : ℂ) * Complex.I) := by
    calc
      _ = Complex.exp (-(Real.pi : ℂ) * Complex.I) * (z * z) := by
        rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, neg_one_mul]
      _ = _ := by
        dsimp [z, β]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
  rw [hphase] at heig
  exact heig


/-- For the two-sector carrier of a symmetric matrix and an orthogonal mask, every
nonzero real eigenvalue inherits the lower singular-value bound of the matrix.
This uses the actual two block equations, including the discarded coordinate. -/
theorem carrier_nonzero_eigen_gap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A P : V →ₗ[ℂ] V) (hA : A.IsSymmetric) (hP : P.IsSymmetric)
    (hproj : ∀ v, P (P v) = P v) (gap eigen : ℝ)
    (hlower : ∀ v, gap * ‖v‖ ≤ ‖A v‖) (he : eigen ≠ 0)
    (x y : V) (hxy : x ≠ 0 ∨ y ≠ 0)
    (hx : A (P y) = (eigen : ℂ) • x) (hy : P (A x) = (eigen : ℂ) • y) :
    gap ≤ |eigen| := by
  have heC : (eigen : ℂ) ≠ 0 := by exact_mod_cast he
  have hPy : P y = y := by
    have h := congrArg P hy
    rw [hproj, hy, map_smul] at h
    exact (smul_right_injective V heC h).symm
  rw [hPy] at hx
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, map_zero] at hx
    have hx0 : x = 0 := (smul_eq_zero.mp hx.symm).resolve_left heC
    exact hxy.elim (fun h => h hx0) (fun h => h hy0)
  have hip : ⟪A y, x⟫_ℂ = ⟪y, P (A x)⟫_ℂ := by
    calc
      _ = ⟪y, A x⟫_ℂ := hA _ _
      _ = ⟪P y, A x⟫_ℂ := by rw [hPy]
      _ = _ := hP _ _
  rw [hx, hy, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at hip
  have hstar : (starRingEnd ℂ) (eigen : ℂ) = (eigen : ℂ) := Complex.conj_ofReal _
  rw [hstar] at hip
  have hnC : ((‖x‖ : ℝ) : ℂ) ^ 2 = ((‖y‖ : ℝ) : ℂ) ^ 2 :=
    mul_left_cancel₀ heC hip
  have hn : ‖x‖ = ‖y‖ := by
    have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by exact_mod_cast hnC
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hg := hlower y
  rw [hx, norm_smul, Complex.norm_real, Real.norm_eq_abs, hn] at hg
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hy_ne)).mp hg


/-- Reflecting after an involution is injective when the signal map is a projection. -/
theorem reflectedWalk_injective (P U : E →ₗ[ℂ] E) (hP : ∀ v, P (P v) = P v)
    (hU : ∀ v, U (U v) = v) : Function.Injective (reflectedWalk P U) := by
  let R : E →ₗ[ℂ] E := (2 : ℂ) • P - LinearMap.id
  have hR (v : E) : R (R v) = v := by
    simp only [R, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
      map_smul, hP, smul_sub, smul_smul]
    module
  have hwalk : reflectedWalk P U = R.comp U := by ext v; rfl
  rw [hwalk]
  exact (Function.Involutive.injective hR).comp (Function.Involutive.injective hU)

/-- A signal vector is fixed by the shifted squared walk exactly when its
compression is zero. This rules out spurious stationary signal modes. -/
theorem shiftedWalk_signal_fixed_iff (P U : E →ₗ[ℂ] E)
    (hP : ∀ v, P (P v) = P v) (hU : ∀ v, U (U v) = v) (e : E) (he : P e = e) :
    shiftedWalk P U e = e ↔ P (U e) = 0 := by
  constructor
  · intro hv
    let W := reflectedWalk P U
    have hW (v : E) : W v = (2 : ℂ) • P (U v) - U v := rfl
    have he' : W (U e) = e := by rw [hW, hU, he, two_smul, add_sub_cancel_right]
    have hv' : -(W (W e)) = e := hv
    nth_rw 2 [hW] at hv'
    rw [map_sub, map_smul, he'] at hv'
    have hz : (2 : ℂ) • W (P (U e)) = 0 := by
      rw [neg_sub, sub_eq_self] at hv'
      exact hv'
    exact reflectedWalk_injective P U hP hU
      ((smul_eq_zero.mp hz).resolve_left (by norm_num) |>.trans (map_zero W).symm)
  · exact shiftedWalk_at_zero P U e he (hU e)

/-- If the signal embedding compresses the involution to the masked system,
the stationary vectors in its first sector form exactly the solution line. -/
theorem solution_line_fixed_iff {I : Type} [DecidableEq I]
    (A : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (b : I) (P U : E →ₗ[ℂ] E)
    (S : ((I → ℂ) × (I → ℂ)) →ₗ[ℂ] E) (hS : Function.Injective S)
    (hP : ∀ v, P (P v) = P v) (hU : ∀ v, U (U v) = v)
    (hSignal : ∀ xy, P (S xy) = S xy) (scale : ℂ) (hs : scale ≠ 0)
    (hCompression : ∀ xy, P (U (S xy)) = scale • S (carrier A b xy)) (x : I → ℂ) :
    shiftedWalk P U (S (x, 0)) = S (x, 0) ↔ x = A x b • A.symm (Pi.single b 1) := by
  rw [shiftedWalk_signal_fixed_iff P U hP hU _ (hSignal _), hCompression]
  rw [smul_eq_zero, or_iff_right hs]
  rw [← map_zero S, hS.eq_iff, carrier_kernel_iff]
  simp


/-- The same known-address mask as a diagonal matrix on the computational basis. -/
def maskMatrix {I : Type} [DecidableEq I] (b : I) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => if i = b then 0 else 1)

/-- The known-address diagonal implements the coordinate deletion exactly. -/
theorem maskMatrix_mulVec {I : Type} [Fintype I] [DecidableEq I] (b : I) (x : I → ℂ) :
    maskMatrix b *ᵥ x = mask b x := by
  funext i
  rw [maskMatrix, Matrix.mulVec_diagonal]
  by_cases hi : i = b <;> simp [mask, hi]

/-- The sparse point table for the masked two-sector walk. -/
noncomputable def carrierMatrix {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (b : I) : Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  Matrix.fromBlocks 0 (M * maskMatrix b) (maskMatrix b * M) 0

/-- The two off-diagonal blocks are adjoints whenever the original matrix is Hermitian. -/
theorem carrierMatrix_hermitian {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (b : I) (hM : Mᴴ = M) :
    (carrierMatrix M b)ᴴ = carrierMatrix M b := by
  have hP : (maskMatrix b)ᴴ = maskMatrix b := by
    ext i j
    by_cases e : i = j
    · subst j
      by_cases e : i = b <;> simp [maskMatrix, e]
    · simp [maskMatrix, e, Ne.symm e]
  simp [carrierMatrix, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_mul, hP, hM]

/-- The actual block matrix has exactly the masked linear action used in the
kernel and spectral-gap arguments. -/
theorem carrierMatrix_mulVec {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (A : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (b : I)
    (hA : ∀ x, M *ᵥ x = A x) (x y : I → ℂ) :
    carrierMatrix M b *ᵥ Sum.elim x y = Sum.elim (carrier A b (x, y)).1 (carrier A b (x, y)).2 := by
  rw [carrierMatrix, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, zero_add, add_zero,
    ← Matrix.mulVec_mulVec]
  rw [maskMatrix_mulVec, hA, hA, maskMatrix_mulVec]
  rfl

end QuantumAlgorithmResearch.QlsParallelDepth.WalkSpectrum
