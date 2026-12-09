import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceParallel
import Mathlib.Tactic.NormNum
/-!
# Strict actual-matrix consumers for parallel fresh-device queries

The common input is permitted to be entangled with any finite reference.
Normalization is its physical Hermitian Gram, never its bare Pi norm.
Numerical expectations and active/dormant sectors are fixed independently
of the implementation. These tests do not assert a circuit cost ledger or
a compilation theorem for arbitrary CP programs.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.FreshDeviceParallelRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open FreshDeviceKernel FreshDeviceParallel

private theorem thirdCos_nonneg : 0 ≤ Real.cos (Real.pi / 3 - 0) := by
  norm_num [Real.cos_pi_div_three]

/-- The actual two-query output cross Gram is real and at least `1/4`,
including an arbitrary data/reference-entangled normalized input. -/
example (R : Type*) [Fintype R] [DecidableEq R]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (x : InputIndex 2 × R → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (star (referenceKernel R K 0 2 *ᵥ x) ⬝ᵥ
      (referenceKernel R K (Real.pi / 3) 2 *ᵥ x)).im = 0 ∧
    (1 / 4 : ℝ) ≤ (star (referenceKernel R K 0 2 *ᵥ x) ⬝ᵥ
      (referenceKernel R K (Real.pi / 3) 2 *ᵥ x)).re := by
  have h := actual_parallel_same_input R K hK 0 (Real.pi / 3)
    thirdCos_nonneg 2 x hx
  refine ⟨h.2.2.1, ?_⟩
  have hbound := h.2.2.2
  norm_num [Real.cos_pi_div_three] at hbound
  exact hbound

/-- Both actual outputs remain physically normalized for the same arbitrary input. -/
example (R : Type*) [Fintype R] [DecidableEq R]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (x : InputIndex 2 × R → ℂ) (hx : star x ⬝ᵥ x = 1) :
    star (referenceKernel R K 0 2 *ᵥ x) ⬝ᵥ
      (referenceKernel R K 0 2 *ᵥ x) = 1 ∧
    star (referenceKernel R K (Real.pi / 3) 2 *ᵥ x) ⬝ᵥ
      (referenceKernel R K (Real.pi / 3) 2 *ᵥ x) = 1 := by
  have h := actual_parallel_same_input R K hK 0 (Real.pi / 3)
    thirdCos_nonneg 2 x hx
  exact ⟨h.1, h.2.1⟩

/-- The expected diagonal is a literal two-factor active/dormant matrix. -/
example (R : Type*) [Fintype R] [DecidableEq R]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    (referenceKernel R K 0 2)ᴴ * referenceKernel R K (Real.pi / 3) 2 =
      Matrix.diagonal (fun i : InputIndex 2 × R =>
        (if i.1.1 = 2 then (1 : ℂ) else 1 / 2) *
          (if i.1.2.1 = 2 then (1 : ℂ) else 1 / 2)) := by
  rw [actual_parallel_cross R K hK, sub_zero, Real.cos_pi_div_three]
  congr 1
  funext i
  by_cases h0 : i.1.1 = (2 : Fin 3) <;>
    by_cases h1 : i.1.2.1 = (2 : Fin 3) <;>
    norm_num [sectorWeight, localWeight, h0, h1]

/-- The active product probe is a genuine physically normalized common input. -/
example (R : Type*) [Fintype R] [DecidableEq R] (T : ℕ) (r : R) :
    star (activeProbe R T r) ⬝ᵥ activeProbe R T r = 1 :=
  activeProbe_normalized R T r

/-- The literal active product input attains the numerical two-query lower endpoint. -/
example (R : Type*) [Fintype R] [DecidableEq R]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (r : R) :
    star (referenceKernel R K 0 2 *ᵥ activeProbe R 2 r) ⬝ᵥ
      (referenceKernel R K (Real.pi / 3) 2 *ᵥ activeProbe R 2 r) = (1 / 4 : ℂ) := by
  rw [actual_active_product_probe R K hK, sub_zero, Real.cos_pi_div_three]
  norm_num

/-- The empty tensor kernel has overlap one for every parameter pair. -/
example (R : Type*) [Fintype R] [DecidableEq R]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (r : R) :
    star (referenceKernel R K theta 0 *ᵥ activeProbe R 0 r) ⬝ᵥ
      (referenceKernel R K phi 0 *ᵥ activeProbe R 0 r) = 1 := by
  simpa only [pow_zero, Complex.ofReal_one] using
    actual_active_product_probe R K hK theta phi 0 r

/-- At zero cosine, every positive tensor count has an actually orthogonal active probe. -/
example (R : Type*) [Fintype R] [DecidableEq R]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (T : ℕ) (r : R) :
    star (referenceKernel R K 0 (T + 1) *ᵥ activeProbe R (T + 1) r) ⬝ᵥ
      (referenceKernel R K (Real.pi / 2) (T + 1) *ᵥ
        activeProbe R (T + 1) r) = 0 := by
  simpa only [sub_zero, Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero T),
    Complex.ofReal_zero] using
    actual_active_product_probe R K hK 0 (Real.pi / 2) (T + 1) r

/-- At cosine one, every active product probe retains overlap one. -/
example (R : Type*) [Fintype R] [DecidableEq R]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta : ℝ) (T : ℕ) (r : R) :
    star (referenceKernel R K theta T *ᵥ activeProbe R T r) ⬝ᵥ
      (referenceKernel R K theta T *ᵥ activeProbe R T r) = 1 := by
  simpa only [sub_self, Real.cos_zero, one_pow, Complex.ofReal_one] using
    actual_active_product_probe R K hK theta theta T r

/-- The cosine-one endpoint also covers every common normalized entangled input. -/
example (R : Type*) [Fintype R] [DecidableEq R]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta : ℝ) (T : ℕ) (x : InputIndex T × R → ℂ) (hx : star x ⬝ᵥ x = 1) :
    star (referenceKernel R K theta T *ᵥ x) ⬝ᵥ
      (referenceKernel R K theta T *ᵥ x) = 1 := by
  rw [referenceKernel_preserves_inner R K hK, hx]

end Qatlib.Tests.FreshDeviceParallelRegression
