import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseAECost
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.PauliClifford.PauliAlgebra

/-!
The original boundary Y has the explicit primitive Z/(2h0) whenever the
actual first transverse field is nonzero. Its signed-time endpoint formula
is derived from the physical Generator commutator, Frozen's actual
conjugation derivative and interval FTC. Neither an inverse of L nor a
condition on other fields/bonds or a spectral-gap premise is used.

The same actual sparse array and finite integer-root envelope then give a
conditional bound on ArrayAE.weight and its actual guarded counter size.
No constructor or unconditional original-input correctness interface is
changed. This is the existing commutator-primitive principle applied to this
finite input, not a new fast-forwarding principle or a CPU/compiler theorem.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPrimitiveNorm

open Matrix MeasureTheory

open BoundaryMajoranaAlgebra BoundaryMajoranaLinear BoundaryMajoranaIntegral
open BoundaryMajoranaSparseGenerator (Input n field fieldsReal bondsReal)
open scoped Classical BigOperators Interval Matrix.Norms.L2Operator

noncomputable local instance (n : ℕ) :
    ENormedAddMonoid (Matrix (Reg n) (Reg n) ℂ) :=
  NormedAddGroup.toENormedAddMonoid

theorem boundary_z (n : ℕ) (hn : 0 < n) :
    gamma ((⟨0,hn⟩ : Fin n),false) = FilteredEvolution.PauliChain.single n .Z 0 := by
  change pauliWordOp n (word (⟨0,hn⟩ : Fin n) false) =
    pauliWordOp n (FilteredEvolution.PauliChain.singleWord n .Z 0)
  apply congrArg (pauliWordOp n)
  funext i
  have hlt : ¬i < (⟨0,hn⟩ : Fin n) := by change ¬i.val < 0; omega
  by_cases hi : i.val = 0
  · have he : i = (⟨0,hn⟩ : Fin n) := Fin.ext hi
    subst i
    simp [word,FilteredEvolution.PauliChain.singleWord]
  · have he : i ≠ (⟨0,hn⟩ : Fin n) := fun h => hi (congrArg Fin.val h)
    simp [word,hlt,he,hi,FilteredEvolution.PauliChain.singleWord]

/-- Full physical commutator, including every spectator and every ZZ bond. -/
theorem boundary_commutator (n : ℕ) (hn : 0 < n) (h J : ℕ → ℝ) :
    Complex.I • pfComm (FilteredEvolution.PauliChain.full n h J)
        (FilteredEvolution.PauliChain.single n .Z 0) =
      (2*h 0) • PaidLocalY.localTarget n := by
  have hrow :
      (fun u => BoundaryMajoranaGenerator.K n h J ((⟨0,hn⟩ : Fin n),false) u) =
        (2*h 0) • boundarySeed n hn := by
    funext u
    rcases u with ⟨k,b⟩
    cases b
    · simp [BoundaryMajoranaGenerator.K_aa,boundarySeed]
    · simp [BoundaryMajoranaGenerator.K_ab,boundarySeed,Pi.single_apply,
        Prod.mk.injEq,eq_comm]
  have hc := BoundaryMajoranaGenerator.full_commutator_observable n h J
    (((⟨0,hn⟩ : Fin n),false) : MajoranaIndex n)
  rw [boundary_z n hn,hrow] at hc
  have hs : observable ((2*h 0) • boundarySeed n hn) =
      (2*h 0) • PaidLocalY.localTarget n := by
    change observableCLM n ((2*h 0) • boundarySeed n hn) = _
    rw [map_smul,observableCLM_apply,observable_boundarySeed]
  exact hc.trans hs

/-- Actual physical Heisenberg derivative in the positive-i convention. -/
theorem boundary_z_hasDerivAt (n : ℕ) (hn : 0 < n) (h J : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun s =>
      (FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
        (FilteredEvolution.PauliChain.full_hermitian n h J)).flow s
          (FilteredEvolution.PauliChain.single n .Z 0))
      ((2*h 0) •
        (FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
          (FilteredEvolution.PauliChain.full_hermitian n h J)).flow t
            (PaidLocalY.localTarget n)) t := by
  let H := FilteredEvolution.PauliChain.full n h J
  let D := FilteredEvolution.hamiltonianDynamics H
    (FilteredEvolution.PauliChain.full_hermitian n h J)
  have hc : pfComm (Complex.I • H) (FilteredEvolution.PauliChain.single n .Z 0) =
      (2*h 0) • PaidLocalY.localTarget n := by
    calc
      _ = Complex.I • pfComm H (FilteredEvolution.PauliChain.single n .Z 0) := by
        simp only [pfComm,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
      _ = _ := boundary_commutator n hn h J
  have hd := pfConjExp_hasDerivAt (Complex.I • H)
    (FilteredEvolution.PauliChain.single n .Z 0) t
  rw [hc] at hd
  change HasDerivAt (fun s => D.flow s (FilteredEvolution.PauliChain.single n .Z 0))
    (D.flow t ((2*h 0) • PaidLocalY.localTarget n)) t at hd
  simpa only [map_smul] using hd

/-- No division: the true signed-time identity holds even when h0=0. -/
theorem scaled_timeIntegral_eq_endpoint (n : ℕ) (hn : 0 < n) (h J : ℕ → ℝ) (T : ℝ) :
    (2*h 0) •
      (FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
        (FilteredEvolution.PauliChain.full_hermitian n h J)).timeIntegral T
          (PaidLocalY.localTarget n) =
      (FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
        (FilteredEvolution.PauliChain.full_hermitian n h J)).flow T
          (FilteredEvolution.PauliChain.single n .Z 0) -
        FilteredEvolution.PauliChain.single n .Z 0 := by
  let D := FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
    (FilteredEvolution.PauliChain.full_hermitian n h J)
  have hi : IntervalIntegrable (fun t => (2*h 0) • D.flow t (PaidLocalY.localTarget n))
      volume 0 T :=
    ((continuous_const : Continuous (fun _ : ℝ => (2*h 0 : ℝ))).smul
      (D.continuous_orbit (PaidLocalY.localTarget n))).intervalIntegrable 0 T
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => boundary_z_hasDerivAt n hn h J t) hi
  change (∫ t in (0 : ℝ)..T, (2*h 0) • D.flow t (PaidLocalY.localTarget n)) =
    D.flow T (FilteredEvolution.PauliChain.single n .Z 0)-
      D.flow 0 (FilteredEvolution.PauliChain.single n .Z 0) at he
  rw [intervalIntegral.integral_smul,D.flow_zero] at he
  exact he

/-- Genuine full-H/Y0 Bochner integral; T is an arbitrary signed real time. -/
theorem timeIntegral_eq_endpoint (n : ℕ) (hn : 0 < n) (h J : ℕ → ℝ)
    (T : ℝ) (hh : h 0 ≠ 0) :
    (FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
      (FilteredEvolution.PauliChain.full_hermitian n h J)).timeIntegral T
        (PaidLocalY.localTarget n) =
      (2*h 0)⁻¹ •
        ((FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
          (FilteredEvolution.PauliChain.full_hermitian n h J)).flow T
            (FilteredEvolution.PauliChain.single n .Z 0) -
          FilteredEvolution.PauliChain.single n .Z 0) := by
  have hc : 2*h 0 ≠ 0 := mul_ne_zero (by norm_num) hh
  have he := congrArg (fun B : Matrix (Reg n) (Reg n) ℂ => (2*h 0)⁻¹ • B)
    (scaled_timeIntegral_eq_endpoint n hn h J T)
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using he

/-- No inverse-generator norm and no other nonzero coefficient premise. -/
theorem timeIntegral_norm_le_field (n : ℕ) (hn : 0 < n) (h J : ℕ → ℝ)
    (T : ℝ) (hh : h 0 ≠ 0) :
    ‖(FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
      (FilteredEvolution.PauliChain.full_hermitian n h J)).timeIntegral T
        (PaidLocalY.localTarget n)‖ ≤ 1/|h 0| := by
  let D := FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full n h J)
    (FilteredEvolution.PauliChain.full_hermitian n h J)
  let Z := FilteredEvolution.PauliChain.single n .Z 0
  have hZ : ‖Z‖ = 1 := FilteredEvolution.PauliChain.single_norm n .Z 0
  have hb : ‖D.flow T Z-Z‖ ≤ 2 := by
    calc
      _ ≤ ‖D.flow T Z‖+‖Z‖ := norm_sub_le _ _
      _ ≤ ‖Z‖+‖Z‖ := add_le_add (D.norm_le T Z) le_rfl
      _ = 2 := by rw [hZ]; norm_num
  have he := congrArg norm (scaled_timeIntegral_eq_endpoint n hn h J T)
  have hs : (2*|h 0|)*‖D.timeIntegral T (PaidLocalY.localTarget n)‖ = ‖D.flow T Z-Z‖ := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)] using he
  change ‖D.timeIntegral T (PaidLocalY.localTarget n)‖ ≤ _
  apply (le_div_iff₀ (abs_pos.mpr hh)).mpr
  nlinarith

theorem originalIntegral_eq_endpoint (x : Input) (T : ℚ) (hn : 0 < n x)
    (hh : field x 0 ≠ 0) :
    BoundaryMajoranaOriginalReadout.originalIntegral x T =
      (2*fieldsReal x 0)⁻¹ •
        ((FilteredEvolution.hamiltonianDynamics
          (FilteredEvolution.PauliChain.full (n x) (fieldsReal x) (bondsReal x))
          (FilteredEvolution.PauliChain.full_hermitian (n x) (fieldsReal x) (bondsReal x))).flow
            (T : ℝ) (FilteredEvolution.PauliChain.single (n x) .Z 0) -
          FilteredEvolution.PauliChain.single (n x) .Z 0) := by
  have hr : fieldsReal x 0 ≠ 0 := by
    change (field x 0 : ℝ) ≠ 0
    exact_mod_cast hh
  exact timeIntegral_eq_endpoint (n x) hn (fieldsReal x) (bondsReal x) (T : ℝ) hr

theorem originalIntegral_norm_le_field (x : Input) (T : ℚ) (hn : 0 < n x)
    (hh : field x 0 ≠ 0) :
    ‖BoundaryMajoranaOriginalReadout.originalIntegral x T‖ ≤ 1/|(field x 0 : ℝ)| := by
  have hr : fieldsReal x 0 ≠ 0 := by
    change (field x 0 : ℝ) ≠ 0
    exact_mod_cast hh
  exact timeIntegral_norm_le_field (n x) hn (fieldsReal x) (bondsReal x) (T : ℝ) hr

theorem originalIntegral_norm_le_min (x : Input) (T : ℚ) (hn : 0 < n x)
    (hh : field x 0 ≠ 0) :
    ‖BoundaryMajoranaOriginalReadout.originalIntegral x T‖ ≤
      min |(T : ℝ)| (1/|(field x 0 : ℝ)|) :=
  le_min (BoundaryMajoranaAECost.originalIntegral_norm x T hn)
    (originalIntegral_norm_le_field x T hn hh)

/-- The actual sparse array, compared to the original integral before
the separately generated integer-root envelope error is added. -/
theorem arrayObservable_norm_le_field (x : Input) (T eps : ℚ)
    (heps : 0 < eps) (hn : 0 < n x) (hh : field x 0 ≠ 0) :
    ‖observable (BoundaryMajoranaArrayNorm.arrayCoefficients
      (BoundaryMajoranaSparseData.tailInput x T eps))‖ ≤
        1/|(field x 0 : ℝ)|+(eps : ℝ)/16 := by
  let A := observable (BoundaryMajoranaArrayNorm.arrayCoefficients
    (BoundaryMajoranaSparseData.tailInput x T eps))
  let K := BoundaryMajoranaOriginalReadout.originalIntegral x T
  have he : ‖A-K‖ ≤ (eps : ℝ)/16 :=
    BoundaryMajoranaSparseAccuracy.observable_integral_error x T eps heps hn
  calc
    ‖A‖ = ‖(A-K)+K‖ := by congr 1; abel
    _ ≤ ‖A-K‖+‖K‖ := norm_add_le _ _
    _ ≤ (eps : ℝ)/16+1/|(field x 0 : ℝ)| :=
      add_le_add he (originalIntegral_norm_le_field x T hn hh)
    _ = _ := add_comm _ _

theorem weight_le_field (x : Input) (T eps : ℚ) (heps : 0 < eps)
    (hn : 0 < n x) (hh : field x 0 ≠ 0) :
    (BoundaryMajoranaArrayAE.weight (BoundaryMajoranaSparseData.tailInput x T eps) eps : ℝ) ≤
      1/|(field x 0 : ℝ)|+(eps : ℝ)/8 := by
  let y := BoundaryMajoranaSparseData.tailInput x T eps
  let A := observable (BoundaryMajoranaArrayNorm.arrayCoefficients y)
  have hu := BoundaryMajoranaPrecision.upper_error y.v eps heps
  rw [← BoundaryMajoranaArrayNorm.actual_observable_norm y] at hu
  have ha : ‖A‖ ≤ 1/|(field x 0 : ℝ)|+(eps : ℝ)/16 :=
    arrayObservable_norm_le_field x T eps heps hn hh
  change (BoundaryMajoranaPrecision.upper y.v eps : ℝ) ≤ _
  change (BoundaryMajoranaPrecision.upper y.v eps : ℝ)-‖A‖ ≤ (eps : ℝ)/16 at hu
  linarith

theorem weight_le_field_rat (x : Input) (T eps : ℚ) (heps : 0 < eps)
    (hn : 0 < n x) (hh : field x 0 ≠ 0) :
    BoundaryMajoranaArrayAE.weight (BoundaryMajoranaSparseData.tailInput x T eps) eps ≤
      1/|field x 0|+eps/8 := by
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_add,Rat.cast_abs,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
    weight_le_field x T eps heps hn hh

/-- Both eps/16 contributions concern this same sparse packet. -/
theorem weight_le_min_rat (x : Input) (T eps : ℚ) (heps : 0 < eps)
    (hn : 0 < n x) (hh : field x 0 ≠ 0) :
    BoundaryMajoranaArrayAE.weight (BoundaryMajoranaSparseData.tailInput x T eps) eps ≤
      min |T| (1/|field x 0|)+eps/8 := by
  have ht := BoundaryMajoranaSparseAECost.weight_le_abs_time_rat x T eps heps hn
  have hf := weight_le_field_rat x T eps heps hn hh
  have hm : BoundaryMajoranaArrayAE.weight (BoundaryMajoranaSparseData.tailInput x T eps) eps-
      eps/8 ≤ min |T| (1/|field x 0|) := le_min (by linarith) (by linarith)
  linarith

theorem weight_le_min_real (x : Input) (T eps : ℚ) (heps : 0 < eps)
    (hn : 0 < n x) (hh : field x 0 ≠ 0) :
    (BoundaryMajoranaArrayAE.weight (BoundaryMajoranaSparseData.tailInput x T eps) eps : ℝ) ≤
      min |(T : ℝ)| (1/|(field x 0 : ℝ)|)+(eps : ℝ)/8 := by
  have he := (Rat.cast_le (K := ℝ)).mpr (weight_le_min_rat x T eps heps hn hh)
  push_cast at he
  exact he

/-- Existing actual max-one counter guard and numerical upper bound are
retained even when the produced sparse array has zero mass. -/
theorem grid_power_bound_rat (x : Input) (T eps : ℚ) (heps : 0 < eps)
    (hn : 0 < n x) (hh : field x 0 ≠ 0) :
    (2 : ℚ)^(BoundaryMajoranaArrayAE.gridBits
      (BoundaryMajoranaSparseData.tailInput x T eps) eps) ≤
        36+256*min |T| (1/|field x 0|)/eps := by
  let y := BoundaryMajoranaSparseData.tailInput x T eps
  let B : ℚ := min |T| (1/|field x 0|)
  have hc := BoundaryMajoranaAECost.counter_power_bound_rat
    (BoundaryMajoranaArrayAE.weight y eps) eps (BoundaryMajoranaArrayAE.weight_nonneg y eps) heps
  have hw := weight_le_min_rat x T eps heps hn hh
  have hr := div_le_div_of_nonneg_right hw heps.le
  have hcancel : (B+eps/8)/eps = B/eps+1/8 := by
    field_simp [ne_of_gt heps]
  change BoundaryMajoranaArrayAE.weight y eps/eps ≤ (B+eps/8)/eps at hr
  rw [hcancel] at hr
  have hs := mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℚ) ≤ 256)
  change (2 : ℚ)^(BoundaryMajoranaArrayAE.gridBits y eps) ≤ _ at hc
  calc
    _ ≤ 4+256*BoundaryMajoranaArrayAE.weight y eps/eps := hc
    _ = 4+256*(BoundaryMajoranaArrayAE.weight y eps/eps) := by ring
    _ ≤ 4+256*(B/eps+1/8) := add_le_add le_rfl hs
    _ = _ := by dsimp only [B]; ring

theorem grid_size_bound_rat (x : Input) (T eps : ℚ) (heps : 0 < eps)
    (hn : 0 < n x) (hh : field x 0 ≠ 0) :
    ((2^(BoundaryMajoranaArrayAE.gridBits
      (BoundaryMajoranaSparseData.tailInput x T eps) eps) : ℕ) : ℚ) ≤
        36+256*min |T| (1/|field x 0|)/eps := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using grid_power_bound_rat x T eps heps hn hh

theorem grid_power_bound_real (x : Input) (T eps : ℚ) (heps : 0 < eps)
    (hn : 0 < n x) (hh : field x 0 ≠ 0) :
    (2 : ℝ)^(BoundaryMajoranaArrayAE.gridBits
      (BoundaryMajoranaSparseData.tailInput x T eps) eps) ≤
        36+256*min |(T : ℝ)| (1/|(field x 0 : ℝ)|)/(eps : ℝ) := by
  have he := (Rat.cast_le (K := ℝ)).mpr (grid_power_bound_rat x T eps heps hn hh)
  push_cast at he
  exact he

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPrimitiveNorm
