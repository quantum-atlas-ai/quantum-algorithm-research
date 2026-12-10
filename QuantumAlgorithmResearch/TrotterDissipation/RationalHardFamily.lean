module

public import QuantumAlgorithmResearch.TrotterDissipation.RationalHardFamilyModel
public import QuantumAlgorithmResearch.TrotterDissipation.StructuredLCHSConsumer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
public import Qatlib.Foundations.PureStateMath.Qubit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-!
# Rational fixed-time instances with quadratic physical conditioning

The parameters are exact rationals. Their true frequency is one, so a fixed
rational time already gives a radius linear in the family parameter. The
existing actual-exponential condition-number identity then gives the quadratic
lower bound. No new oracle or successful-operation hypothesis is introduced.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.TrotterDissipation

open LCHSCommutatorScaling

/-- The original rational parameters are legal, have frequency square one,
and their damping parameter is a fixed fraction of the family parameter. -/
theorem rational_hard_family_parameters (m : ℕ) (hm : 2 ≤ m) :
    let a := rationalHardFamilyA m
    let ω := rationalHardFamilyOmega m
    0 < a ∧ a < ω ∧ ω ^ 2 - a ^ 2 = 1 ∧
      ω + a = (m : ℚ) ∧ 3 * (m : ℚ) / 8 ≤ a := by
  let q : ℚ := m
  let a := rationalHardFamilyA m
  let ω := rationalHardFamilyOmega m
  have hq : (2 : ℚ) ≤ q := by
    change (2 : ℚ) ≤ (m : ℚ)
    exact_mod_cast hm
  have hqpos : 0 < q := by linarith
  have hqne : q ≠ 0 := hqpos.ne'
  have hhalf : q⁻¹ ≤ (1 / 2 : ℚ) := by
    have h := inv_anti₀ (by norm_num : (0 : ℚ) < 2) hq
    norm_num at h
    exact h
  have hinv : q⁻¹ ≤ q / 4 := by linarith
  have halower : 3 * q / 8 ≤ a := by
    change 3 * q / 8 ≤ (q - q⁻¹) / 2
    linarith
  have ha : 0 < a := by linarith
  have hdiff : ω - a = q⁻¹ := by
    change (q + q⁻¹) / 2 - (q - q⁻¹) / 2 = q⁻¹
    ring
  have haω : a < ω := by
    have hi : 0 < q⁻¹ := inv_pos.mpr hqpos
    linarith
  have hsum : ω + a = q := by
    change (q + q⁻¹) / 2 + (q - q⁻¹) / 2 = q
    ring
  have hsquare : ω ^ 2 - a ^ 2 = 1 := by
    calc
      ω ^ 2 - a ^ 2 = (ω + a) * (ω - a) := by ring
      _ = q * q⁻¹ := by rw [hsum, hdiff]
      _ = 1 := mul_inv_cancel₀ hqne
  exact ⟨ha, haω, hsquare, hsum, halower⟩

/-- The rational fixed-time family has the asserted radius and condition-number
bounds on the actual exponential for every nonempty structured register. -/
theorem rational_hard_family_physical
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (P Q : Matrix I I ℂ) (m : ℕ) (hm : 2 ≤ m)
    (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : P * Q = -(Q * P)) :
    let a := rationalHardFamilyA m
    let ω := rationalHardFamilyOmega m
    let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
    let κfam := ((ω : ℝ) + (a : ℝ)) / ν
    let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius ((a : ℝ) * Real.sin 1)
    let M := physicalEvolutionEquiv P Q (a : ℝ) (ω : ℝ) 1
    0 < a ∧ a < ω ∧ ν = 1 ∧ κfam = (m : ℝ) ∧
      3 * (m : ℝ) / 8 ≤ R ∧
      9 * (m : ℝ) ^ 2 / 64 ≤ conditionNumber M := by
  let a := rationalHardFamilyA m
  let ω := rationalHardFamilyOmega m
  obtain ⟨ha, haω, hsquare, hsum, halower⟩ := rational_hard_family_parameters m hm
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have haωR : (a : ℝ) < ω := by exact_mod_cast haω
  have hsquareR : (ω : ℝ) ^ 2 - (a : ℝ) ^ 2 = 1 := by exact_mod_cast hsquare
  have hsumR : (ω : ℝ) + (a : ℝ) = (m : ℝ) := by exact_mod_cast hsum
  have halowerR : 3 * (m : ℝ) / 8 ≤ (a : ℝ) := by
    change 3 * (m : ℝ) / 8 ≤ (rationalHardFamilyA m : ℝ)
    have hc : ((3 * (m : ℚ) / 8 : ℚ) : ℝ) ≤ (rationalHardFamilyA m : ℝ) :=
      (Rat.cast_le (K := ℝ)).mpr halower
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using hc
  have hν : Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2) = 1 := by
    rw [hsquareR, Real.sqrt_one]
  have hκ : ((ω : ℝ) + (a : ℝ)) /
      Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2) = (m : ℝ) := by
    rw [hν, div_one, hsumR]
  have hsin : (1 / 2 : ℝ) ≤ Real.sin 1 := by
    have h := Real.sin_gt_sub_cube (x := (1 : ℝ)) (by norm_num : (0 : ℝ) < 1)
    norm_num at h
    linarith
  let d : ℝ := (a : ℝ) * Real.sin 1
  have hd : 0 ≤ d := mul_nonneg haR.le (by linarith)
  have hhalf : (a : ℝ) / 2 ≤ d := by
    have h := mul_le_mul_of_nonneg_left hsin haR.le
    change (a : ℝ) / 2 ≤ (a : ℝ) * Real.sin 1
    nlinarith [h]
  have hsqrt : d ≤ Real.sqrt (1 + d ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg d])
  have hR : 3 * (m : ℝ) / 8 ≤ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d := by
    unfold Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius
    rw [abs_of_nonneg hd]
    linarith
  have hg := structured_lchs_success I P Q (a : ℝ) (ω : ℝ) 1 1
    hPh hQh hP hQ hPQ haR haωR (by norm_num) (by nlinarith [hsquareR])
  have hcondition : conditionNumber (physicalEvolutionEquiv P Q (a : ℝ) (ω : ℝ) 1) =
      (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d) ^ 2 := by
    simpa only [one_mul, div_one] using hg.2.2.2.1
  refine ⟨ha, haω, hν, hκ, hR, ?_⟩
  rw [hcondition]
  have hsquared := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * (m : ℝ) / 8) hR 2
  nlinarith [hsquared]

private theorem hard_x_hermitian : PauliX.IsHermitian :=
  permMatrix_conjTranspose Bool.not_not

private theorem hard_x_square : PauliX * PauliX = (1 : Matrix Bool Bool ℂ) :=
  permMatrix_mul_self Bool.not_not

private theorem hard_xz_anticommute : PauliX * PauliZ = -(PauliZ * PauliX) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, PauliZ, Matrix.mul_apply, Fintype.sum_bool]

/-- A concrete one-qubit family needs no supplied Hermitian or anticommutation
certificate and already has quadratic actual physical conditioning at time one. -/
theorem rational_hard_family_pauli (m : ℕ) (hm : 2 ≤ m) :
    9 * (m : ℝ) ^ 2 / 64 ≤
      conditionNumber
        (physicalEvolutionEquiv PauliX PauliZ
          (rationalHardFamilyA m : ℝ) (rationalHardFamilyOmega m : ℝ) 1) := by
  have h := rational_hard_family_physical Bool PauliX PauliZ m hm
    hard_x_hermitian pauliZ_conjTranspose hard_x_square pauliZ_mul_self hard_xz_anticommute
  exact h.2.2.2.2.2

/-- Complete rational fixed-time physical family and its concrete Pauli consumer. -/
theorem rational_hard_family : RationalHardFamilySpecification := by
  constructor
  · intro I _ _ _ P Q m hm hPh hQh hP hQ hPQ
    exact rational_hard_family_physical I P Q m hm hPh hQh hP hQ hPQ
  · intro m hm
    exact rational_hard_family_pauli m hm

end QuantumAlgorithmResearch.TrotterDissipation
