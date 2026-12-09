module

public import QuantumAlgorithmResearch.QlsParallelDepth.WalkSpectrum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!

Stationarity of the shifted walk reduces the signal projection. The zero
spectral projection acts on an upper-sector input by its component on the
normalized solution line.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.StationaryProjector

open WalkSpectrum

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The inverse of the reflected walk applies the reflection before the involution. -/
def inverseReflection (P U : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  U.comp ((2 : ℂ) • P - LinearMap.id)

/-- The symmetrized action has the stationary shifted-walk vectors as its kernel. -/
def symmetricWalk (P U : V →ₗ[ℂ] V) : V →ₗ[ℂ] V :=
  reflectedWalk P U + inverseReflection P U

private theorem reflected_left_inverse (P U : V →ₗ[ℂ] V) (hP : ∀ v, P (P v) = P v)
    (hU : ∀ v, U (U v) = v) (v : V) :
    inverseReflection P U (reflectedWalk P U v) = v := by
  simp only [inverseReflection, reflectedWalk, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, hP, hU]
  module


private theorem reflected_right_inverse (P U : V →ₗ[ℂ] V) (hP : ∀ v, P (P v) = P v)
    (hU : ∀ v, U (U v) = v) (v : V) :
    reflectedWalk P U (inverseReflection P U v) = v := by
  simp only [inverseReflection, reflectedWalk, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, hP, hU]
  module

/-- An arbitrary workspace vector is stationary precisely when the two
oppositely ordered reflected actions cancel. -/
theorem stationary_iff_symmetric_zero (P U : V →ₗ[ℂ] V)
    (hP : ∀ v, P (P v) = P v) (hU : ∀ v, U (U v) = v) (v : V) :
    shiftedWalk P U v = v ↔ symmetricWalk P U v = 0 := by
  change -(reflectedWalk P U (reflectedWalk P U v)) = v ↔
    reflectedWalk P U v + inverseReflection P U v = 0
  constructor
  · intro h
    have he := congrArg (inverseReflection P U) h
    rw [map_neg, reflected_left_inverse P U hP hU] at he
    rw [← he, add_neg_cancel]
  · intro h
    have hi : Function.LeftInverse (reflectedWalk P U) (inverseReflection P U) :=
      reflected_right_inverse P U hP hU
    apply hi.injective
    rw [map_neg, reflected_left_inverse P U hP hU]
    exact neg_eq_of_add_eq_zero_right h

private theorem symmetricWalk_commutes (P U : V →ₗ[ℂ] V) (hP : ∀ v, P (P v) = P v) (v : V) :
    P (symmetricWalk P U v) = symmetricWalk P U (P v) := by
  simp only [symmetricWalk, inverseReflection, reflectedWalk, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    map_add, map_sub, map_smul, hP]
  module

/-- Projection of a stationary vector onto the signal space remains stationary. -/
theorem stationary_signal_projection (P U : V →ₗ[ℂ] V)
    (hP : ∀ v, P (P v) = P v) (hU : ∀ v, U (U v) = v) (v : V) (hv : shiftedWalk P U v = v) :
    shiftedWalk P U (P v) = P v := by
  rw [stationary_iff_symmetric_zero P U hP hU, ← symmetricWalk_commutes P U hP v,
    (stationary_iff_symmetric_zero P U hP hU v).1 hv, map_zero]

/-- A symmetric projection onto the stationary active modes commutes with the
signal projection. It suffices that all stationary signal vectors are included. -/
theorem stationary_projector_commutes (P U Q : V →ₗ[ℂ] V)
    (hP : ∀ v, P (P v) = P v) (hU : ∀ v, U (U v) = v)
    (hPs : P.IsSymmetric) (hQs : Q.IsSymmetric)
    (hQrange : ∀ v, shiftedWalk P U (Q v) = Q v)
    (hQsignal : ∀ v, P v = v → shiftedWalk P U v = v → Q v = v) (v : V) :
    P (Q v) = Q (P v) := by
  have hQPQ (z : V) : Q (P (Q z)) = P (Q z) :=
    hQsignal _ (hP _) (stationary_signal_projection P U hP hU _ (hQrange z))
  apply ext_inner_left ℂ
  intro z
  calc
    ⟪z, P (Q v)⟫_ℂ = ⟪z, Q (P (Q v))⟫_ℂ := by rw [hQPQ]
    _ = ⟪Q z, P (Q v)⟫_ℂ := (hQs _ _).symm
    _ = ⟪P (Q z), Q v⟫_ℂ := (hPs _ _).symm
    _ = ⟪Q (P (Q z)), v⟫_ℂ := (hQs _ _).symm
    _ = ⟪P (Q z), v⟫_ℂ := by rw [hQPQ]
    _ = ⟪z, Q (P v)⟫_ℂ := by rw [hPs, hQs]

/-- The stationary projection acts as the rank-one solution projector on the
upper-sector input. The lower stationary line is orthogonal to that input. -/
theorem stationary_rankOne (P U Q : V →ₗ[ℂ] V)
    (hP : ∀ v, P (P v) = P v) (hU : ∀ v, U (U v) = v)
    (hPs : P.IsSymmetric) (hQs : Q.IsSymmetric)
    (hQrange : ∀ v, shiftedWalk P U (Q v) = Q v)
    (hQsignal : ∀ v, P v = v → shiftedWalk P U v = v → Q v = v)
    (x bottom v : V)
    (hx : ⟪x, x⟫_ℂ = 1) (hbottom : ⟪bottom, bottom⟫_ℂ = 1) (horth : ⟪x, bottom⟫_ℂ = 0)
    (hPx : P x = x) (hPb : P bottom = bottom) (hPv : P v = v)
    (hWx : shiftedWalk P U x = x) (hWb : shiftedWalk P U bottom = bottom)
    (hin : ⟪bottom, v⟫_ℂ = 0)
    (hspan : ∀ z, P z = z → shiftedWalk P U z = z → ∃ a b : ℂ, z = a • x + b • bottom) :
    Q v = ⟪x, v⟫_ℂ • x := by
  have hc := stationary_projector_commutes P U Q hP hU hPs hQs hQrange hQsignal v
  rw [hPv] at hc
  obtain ⟨a, b, hspan⟩ := hspan (Q v) hc (hQrange v)
  have hQx := hQsignal x hPx hWx
  have hQb := hQsignal bottom hPb hWb
  have horth' : ⟪bottom, x⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have ha : ⟪x, v⟫_ℂ = a := by
    rw [← hQx, hQs, hspan, inner_add_right, inner_smul_right, inner_smul_right, hx, horth]
    simp
  have hb : b = 0 := by
    have h := hQs bottom v
    rw [hQb, hin, hspan, inner_add_right, inner_smul_right, inner_smul_right, horth', hbottom] at h
    simpa using h.symm
  rw [ha, hspan, hb, zero_smul, add_zero]


/-- For the actual masked system the stationary action on an upper-sector
input extracts its overlap with the normalized basis-state solution. -/
theorem carrier_rankOne {I : Type} [Fintype I] [DecidableEq I]
    (A : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (b : I)
    (P U Q : V →ₗ[ℂ] V) (hP : ∀ v, P (P v) = P v) (hU : ∀ v, U (U v) = v)
    (hPs : P.IsSymmetric) (hQs : Q.IsSymmetric)
    (hQrange : ∀ v, shiftedWalk P U (Q v) = Q v)
    (hQsignal : ∀ v, P v = v → shiftedWalk P U v = v → Q v = v)
    (S : ((I → ℂ) × (I → ℂ)) →ₗ[ℂ] V)
    (hS : Function.Injective S) (hSignal : ∀ xy, P (S xy) = S xy)
    (hImage : ∀ v, ∃ xy, P v = S xy)
    (hInner : ∀ p q, ⟪S p, S q⟫_ℂ = star p.1 ⬝ᵥ q.1 + star p.2 ⬝ᵥ q.2)
    (scale : ℂ) (hs : scale ≠ 0)
    (hCompression : ∀ xy, P (U (S xy)) = scale • S (carrier A b xy))
    (x : I → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 = 1) (factor : ℂ) (hf : factor ≠ 0)
    (hLine : A.symm (Pi.single b 1) = factor • x) (v : I → ℂ) :
    Q (S (v, 0)) = (star x ⬝ᵥ v) • S (x, 0) := by
  let base : I → ℂ := Pi.single b 1
  let sol := S (x, 0)
  let bot := S (0, base)
  have hxnorm : star x ⬝ᵥ x = 1 := by
    unfold dotProduct
    have he (i : I) : (star x) i * x i = Complex.ofReal (‖x i‖ ^ 2) := by
      change (starRingEnd ℂ) (x i) * x i = _
      rw [Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [he, ← Complex.ofReal_sum, hx, Complex.ofReal_one]
  have hDx : ⟪sol, sol⟫_ℂ = 1 := by
    dsimp only [sol]
    rw [hInner]
    simp [hxnorm]
  have hDb : ⟪bot, bot⟫_ℂ = 1 := by
    dsimp only [bot]
    rw [hInner]
    simp [base, dotProduct_single]
  have hob : ⟪sol, bot⟫_ℂ = 0 := by dsimp only [sol, bot]; rw [hInner]; simp
  have hin : ⟪bot, S (v, 0)⟫_ℂ = 0 := by dsimp only [bot]; rw [hInner]; simp
  have hcomp (xy : (I → ℂ) × (I → ℂ)) :
      shiftedWalk P U (S xy) = S xy ↔ carrier A b xy = 0 := by
    rw [shiftedWalk_signal_fixed_iff P U hP hU _ (hSignal _), hCompression, smul_eq_zero,
      or_iff_right hs, ← map_zero S, hS.eq_iff]
  have hbase : mask b base = 0 := by
    rw [mask_eq_zero_iff]
    simp [base]
  have hAx : A x = factor⁻¹ • base := by
    have h1 := congrArg A hLine
    have h2 : base = factor • A x := by simpa [base] using h1
    rw [h2, smul_smul, inv_mul_cancel₀ hf, one_smul]
  have hWx : shiftedWalk P U sol = sol := (hcomp _).2 (by
    change (A (mask b 0), mask b (A x)) = (0, 0)
    rw [hAx, map_smul, hbase]
    simp)
  have hWb : shiftedWalk P U bot = bot := (hcomp _).2 (by
    change (A (mask b base), mask b (A 0)) = (0, 0)
    simp [hbase])
  have hspan (z : V) (hzP : P z = z) (hzW : shiftedWalk P U z = z) :
      ∃ a c : ℂ, z = a • sol + c • bot := by
    obtain ⟨⟨y, w⟩, hyw⟩ := hImage z
    rw [hzP] at hyw
    rw [hyw] at hzW
    obtain ⟨hy, hw⟩ := (carrier_kernel_iff A b y w).mp ((hcomp _).1 hzW)
    refine ⟨A y b * factor, w b, ?_⟩
    have hy' : y = (A y b * factor) • x := by
      calc
        _ = A y b • A.symm (Pi.single b 1) := hy
        _ = _ := by rw [hLine, smul_smul]
    have hw' : w = w b • base := hw
    calc
      _ = S (y, w) := hyw
      _ = S ((A y b * factor) • (x, 0) + (w b) • (0, base)) := by
        congr 1
        exact Prod.ext (by simpa using hy') (by simpa using hw')
      _ = _ := by simp only [map_add, map_smul, sol, bot]
  have h := stationary_rankOne P U Q hP hU hPs hQs hQrange hQsignal sol bot (S (v, 0))
    hDx hDb hob (hSignal _) (hSignal _) (hSignal _) hWx hWb hin hspan
  dsimp only [sol] at h
  rw [hInner] at h
  simpa using h

end QuantumAlgorithmResearch.QlsParallelDepth.StationaryProjector
