module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerProtocol
public import Qatlib.Foundations.PPTMatrix.OperatorCones.ForMathlib.SingularValueDecomposition
public import Qatlib.Foundations.PureStateMath.BornBridge.RelabelOperatorNorm
public import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Transport a hard preparation pair through the physical singular frame -/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

open Matrix
open scoped Classical Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Foundations.PPTMatrix.OperatorCones.ManuscriptSVD

/-- Move a designated pair of indices to the first summand, and retain all other data indices. -/
def g14TwoAxes {I : Type*} [DecidableEq I] (lo hi : I) (hne : lo ≠ hi) :
    Fin 2 ⊕ {i : I // i ≠ lo ∧ i ≠ hi} ≃ I where
  toFun := Sum.elim (![lo, hi]) Subtype.val
  invFun i := if h₁ : i = lo then .inl 0 else if h₂ : i = hi then .inl 1 else
    .inr ⟨i, h₁, h₂⟩
  left_inv
    | .inl i => by fin_cases i <;> simp [Ne.symm hne]
    | .inr i => by simp [i.property.1, i.property.2]
  right_inv i := by
    by_cases h₁ : i = lo
    · simp [h₁]
    · by_cases h₂ : i = hi <;> simp [h₁, h₂, Ne.symm hne]

/-- A block sum of two unitary matrices is unitary on their full direct sum. -/
theorem g14BlockUnitary {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) (hB : B ∈ Matrix.unitaryGroup J ℂ) :
    Matrix.fromBlocks A 0 0 B ∈ Matrix.unitaryGroup (I ⊕ J) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [show A * Aᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hA,
    show B * Bᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hB, Matrix.fromBlocks_one]

/-- Completing both signs on the complementary block shows that padding a unitary by zero
has norm at most one. -/
theorem g14ZeroPaddedUnitary_norm_le {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖Matrix.fromBlocks A 0 0 (0 : Matrix J J ℂ)‖ ≤ 1 := by
  let B := Matrix.fromBlocks A 0 0 (1 : Matrix J J ℂ)
  let C := Matrix.fromBlocks A 0 0 (-1 : Matrix J J ℂ)
  have hB : B ∈ Matrix.unitaryGroup (Fin 2 ⊕ J) ℂ :=
    g14BlockUnitary A 1 hA (Submonoid.one_mem _)
  have hC : C ∈ Matrix.unitaryGroup (Fin 2 ⊕ J) ℂ := by
    refine g14BlockUnitary A (-1) hA ?_
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp
  have he : (2 : ℂ) • Matrix.fromBlocks A 0 0 (0 : Matrix J J ℂ) = B + C := by
    ext i j
    cases i <;> cases j <;> simp [B, C, Matrix.fromBlocks]
    ring
  have hn := norm_add_le B C
  rw [← he, norm_smul, CStarRing.norm_of_mem_unitary hB,
    CStarRing.norm_of_mem_unitary hC, show ‖(2 : ℂ)‖ = 2 by norm_num] at hn
  linarith

/-- Extend each hard rotation by the identity outside the two chosen input directions. -/
noncomputable def g14PlaneOn {I : Type*} [DecidableEq I]
    (lo hi : I) (hne : lo ≠ hi) (χ : ℝ) (side : Bool) : Matrix I I ℂ :=
  relabelGate (g14TwoAxes lo hi hne)
    (Matrix.fromBlocks (g14Completion χ side) 0 0 1)

/-- The full-space preparation rotation is unitary, including on its unused directions. -/
theorem g14PlaneOn_unitary {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I) (hne : lo ≠ hi) (χ : ℝ) (side : Bool) :
    g14PlaneOn lo hi hne χ side ∈ Matrix.unitaryGroup I ℂ :=
  (relabelGate_mem_unitaryGroup _ _).2
    (g14BlockUnitary _ _ (g14Completion_unitary χ side) (Submonoid.one_mem _))

/-- The physical input-space rotations have the same distance upper bound as their two
active singular directions. -/
theorem g14PlaneOn_distance {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I) (hne : lo ≠ hi) {χ : ℝ} (hχ : 0 < χ) :
    ‖g14PlaneOn lo hi hne χ true - g14PlaneOn lo hi hne χ false‖ ≤ 2 / χ := by
  rw [g14PlaneOn, g14PlaneOn, l2_norm_relabelGate_sub]
  let J := {i : I // i ≠ lo ∧ i ≠ hi}
  have he :
      Matrix.fromBlocks (g14Completion χ true) 0 0 (1 : Matrix J J ℂ) -
          Matrix.fromBlocks (g14Completion χ false) 0 0 (1 : Matrix J J ℂ) =
        ((2 * g14Sin χ : ℝ) : ℂ) • Matrix.fromBlocks (planeRotation 0 1) 0 0
          (0 : Matrix J J ℂ) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.fromBlocks, g14Completion, planeRotation, Complex.ofReal_mul] <;> ring
      | inr j => simp [Matrix.fromBlocks]
    | inr i => cases j <;> simp [Matrix.fromBlocks]
  rw [he, norm_smul]
  have hs : 0 ≤ g14Sin χ := by unfold g14Sin; positivity
  have hr : χ ≤ Real.sqrt (1 + χ ^ 2) := by
    apply (Real.le_sqrt hχ.le (by positivity)).2
    linarith
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) hs)]
  calc
    _ ≤ 2 * g14Sin χ * 1 := mul_le_mul_of_nonneg_left
      (g14ZeroPaddedUnitary_norm_le _ (planeRotation_unitary (by norm_num))) (by positivity)
    _ = 2 / Real.sqrt (1 + χ ^ 2) := by simp [g14Sin, div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hχ hr

/-- The spectral condition number of an invertible filter on its physical register. -/
noncomputable def g14Condition {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℂ) : ℝ :=
  ‖K‖ * ‖K⁻¹‖

/-- The two extrema can be placed on distinct axes even if every singular value is equal. -/
private theorem g14ExtremalAxes {I : Type*} [Fintype I] [Nontrivial I] (s : I → ℝ) :
    ∃ lo hi, lo ≠ hi ∧ (∀ i, s lo ≤ s i) ∧ ∀ i, s i ≤ s hi := by
  obtain ⟨lo, _, hlo⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
  obtain ⟨hi, _, hhi⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  by_cases he : lo = hi
  · subst hi
    obtain ⟨j, hj⟩ := exists_ne lo
    refine ⟨lo, j, Ne.symm hj, fun i => hlo i (Finset.mem_univ _), fun i => ?_⟩
    exact (hhi i (Finset.mem_univ _)).trans (hlo j (Finset.mem_univ _))
  · exact ⟨lo, hi, he, fun i => hlo i (Finset.mem_univ _), fun i => hhi i (Finset.mem_univ _)⟩

/-- The operator norm of a diagonal with nonnegative real entries is attained on a largest
entry. This uses the Euclidean operator norm, including for the inverse diagonal below. -/
private theorem g14DiagonalNorm {I : Type*} [Fintype I] [DecidableEq I]
    (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) (hi : I) (hhi : ∀ i, s i ≤ s hi) :
    ‖Matrix.diagonal (fun i => (s i : ℂ))‖ = s hi := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (hs hi)).mpr fun i => ?_) ?_
  · simpa [Complex.norm_real, Real.norm_of_nonneg (hs i)] using hhi i
  · simpa [Complex.norm_real, Real.norm_of_nonneg (hs hi)] using
      (norm_le_pi_norm (fun i => (s i : ℂ)) hi)

/-- Every invertible finite-dimensional filter has a singular frame with positive gains
whose extremal ratio is exactly the physical condition number. -/
theorem g14PhysicalSingularFrame {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]
    (K : Matrix I I ℂ) (hK : IsUnit K) :
    ∃ (L R : Matrix I I ℂ) (s : I → ℝ) (lo hi : I),
      L ∈ Matrix.unitaryGroup I ℂ ∧ R ∈ Matrix.unitaryGroup I ℂ ∧ lo ≠ hi ∧
      (∀ i, 0 < s i) ∧ (∀ i, s lo ≤ s i) ∧ (∀ i, s i ≤ s hi) ∧
      K = L * Matrix.diagonal (fun i => (s i : ℂ)) * Rᴴ ∧ g14Condition K = s hi / s lo := by
  obtain ⟨L, R, s, hL, hR, hs, hframe⟩ := exists_square_svd K
  obtain ⟨lo, hi, hne, hlo, hhi⟩ := g14ExtremalAxes s
  let D : Matrix I I ℂ := Matrix.diagonal (fun i => (s i : ℂ))
  let J : Matrix I I ℂ := Matrix.diagonal (fun i => (s i : ℂ)⁻¹)
  have hframe' : K = L * D * Rᴴ := hframe
  have hdetK := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det K).mp hK)
  have hdetD : D.det ≠ 0 := by
    intro h
    apply hdetK
    rw [hframe', Matrix.det_mul, Matrix.det_mul, h, mul_zero, zero_mul]
  have hspos (i : I) : 0 < s i := by
    apply lt_of_le_of_ne (hs i)
    intro he
    apply hdetD
    unfold D
    rw [Matrix.det_diagonal]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [← he]
  have hLL : Lᴴ * L = 1 := Matrix.mem_unitaryGroup_iff'.mp hL
  have hRR : R * Rᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hR
  have hJD : J * D = 1 := by
    unfold J D
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (by exact_mod_cast (hspos i).ne')
  have hinv : K⁻¹ = R * J * Lᴴ := by
    apply Matrix.inv_eq_left_inv
    rw [hframe']
    calc
      (R * J * Lᴴ) * (L * D * Rᴴ) = R * (J * ((Lᴴ * L) * D)) * Rᴴ := by
        noncomm_ring
      _ = 1 := by rw [hLL, one_mul, hJD, mul_one, hRR]
  have hLH : Lᴴ ∈ Matrix.unitaryGroup I ℂ :=
    Qatlib.Foundations.QueryWordCore.Circuit.conjTranspose_mem_unitaryGroup hL
  have hRH : Rᴴ ∈ Matrix.unitaryGroup I ℂ :=
    Qatlib.Foundations.QueryWordCore.Circuit.conjTranspose_mem_unitaryGroup hR
  have hDnorm : ‖D‖ = s hi := g14DiagonalNorm s hs hi hhi
  have hJnorm : ‖J‖ = (s lo)⁻¹ := by
    have hj : (fun i => (s i : ℂ)⁻¹) = (fun i => ((s i)⁻¹ : ℝ) : I → ℂ) := by
      funext i
      simp
    unfold J
    rw [hj]
    exact g14DiagonalNorm (fun i => (s i)⁻¹) (fun i => inv_nonneg.mpr (hs i)) lo
      (fun i => inv_le_inv₀ (hspos i) (hspos lo) |>.mpr (hlo i))
  refine ⟨L, R, s, lo, hi, hL, hR, hne, hspos, hlo, hhi, hframe, ?_⟩
  rw [g14Condition, hinv, hframe', CStarRing.norm_mul_mem_unitary _ hRH,
    CStarRing.norm_mem_unitary_mul _ hL, CStarRing.norm_mul_mem_unitary _ hLH,
    CStarRing.norm_mem_unitary_mul _ hR, hDnorm, hJnorm]
  rfl

/-- A real vector supported on two designated axes of the computational basis. -/
def g14AxisState {I : Type*} [DecidableEq I] (lo hi : I) (a b : ℝ) : QState I :=
  fun i => if i = lo then (a : ℂ) else if i = hi then (b : ℂ) else 0

/-- The chosen two-axis amplitudes are exactly the first column of the extended rotation. -/
theorem g14PlaneOn_source {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I) (hne : lo ≠ hi) (χ : ℝ) (side : Bool) :
    ApplyGate (g14PlaneOn lo hi hne χ side) (Ket lo) =
      g14AxisState lo hi (g14Cos χ) (if side then g14Sin χ else -g14Sin χ) := by
  let e := g14TwoAxes lo hi hne
  have he : e.symm lo = .inl 0 := e.symm_apply_eq.mpr rfl
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  have hcol (T : Matrix I I ℂ) (i k : I) : ApplyGate T (Ket k) i = T i k := by
    simp [ApplyGate, Matrix.mulVec, dotProduct,
      Qatlib.Foundations.PureStateMath.ket_apply, mul_ite]
  rw [hcol]
  change Matrix.fromBlocks (g14Completion χ side) 0 0 1 (e.symm (e j)) (e.symm lo) =
    g14AxisState lo hi (g14Cos χ) (if side then g14Sin χ else -g14Sin χ) (e j)
  rw [e.symm_apply_apply, he]
  cases j with
  | inl j =>
    fin_cases j <;> cases side <;>
      simp [e, g14TwoAxes, Matrix.fromBlocks, g14Completion, planeRotation, g14AxisState,
        Ne.symm hne]
  | inr j =>
    simp [e, g14TwoAxes, Matrix.fromBlocks, g14AxisState, j.property.1, j.property.2]

/-- Inner products of vectors on the selected axes reduce to the two real coordinates. -/
theorem g14AxisState_inner {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I) (hne : lo ≠ hi) (a b c d : ℝ) :
    Inner (g14AxisState lo hi a b) (g14AxisState lo hi c d) = ((a*c+b*d : ℝ) : ℂ) := by
  rw [inner_apply]
  have h (i : I) : (starRingEnd ℂ) (g14AxisState lo hi a b i) *
      g14AxisState lo hi c d i =
      (if i = lo then ((a*c : ℝ) : ℂ) else 0) +
      (if i = hi then ((b*d : ℝ) : ℂ) else 0) := by
    by_cases h₁ : i = lo
    · subst i
      simp [g14AxisState, hne]
    · by_cases h₂ : i = hi <;> simp [g14AxisState, h₁, h₂, Ne.symm hne]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Complex.ofReal_add]

/-- A diagonal filter multiplies the two amplitudes by the corresponding gains. -/
theorem g14AxisState_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (lo hi : I) (s : I → ℝ) (a b : ℝ) :
    ApplyGate (Matrix.diagonal fun i => (s i : ℂ)) (g14AxisState lo hi a b) =
      g14AxisState lo hi (s lo * a) (s hi * b) := by
  funext i
  simp only [ApplyGate, Matrix.mulVec_diagonal]
  by_cases h₁ : i = lo
  · subst i
    simp [g14AxisState]
  · by_cases h₂ : i = hi
    · subst i
      simp [g14AxisState, h₁]
    · simp [g14AxisState, h₁, h₂]

/-- Hard preparations exist for the actual invertible filter and the specified source
column. Both complete operators are unitary, their distance is inverse-conditioned,
and the exact filtered states are positive multiples of orthogonal normalized rays. -/
theorem g14PhysicalHardPair {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]
    (K : Matrix I I ℂ) (hK : IsUnit K) (source : I) :
    ∃ (prepare : Bool → Matrix I I ℂ) (ray : Bool → QState I) (r : ℝ),
      1 ≤ g14Condition K ∧ 0 < r ∧
      (∀ b, prepare b ∈ Matrix.unitaryGroup I ℂ) ∧
      (∀ b, Normalized (ray b)) ∧ Inner (ray true) (ray false) = 0 ∧
      (∀ b, ApplyGate K (ApplyGate (prepare b) (Ket source)) = (r : ℂ) • ray b) ∧
      ‖prepare true - prepare false‖ ≤ 2 / g14Condition K := by
  obtain ⟨L, R, s, lo, hi, hL, hR, hne, hpos, hlo, _, hKsvd, hχ⟩ :=
    g14PhysicalSingularFrame K hK
  let χ := g14Condition K
  have hχ' : χ = s hi / s lo := hχ
  have hχ1 : 1 ≤ χ := by rw [hχ', le_div_iff₀ (hpos lo), one_mul]; exact hlo hi
  have hχp : 0 < χ := by linarith
  let M : Matrix I I ℂ := permMatrix (Equiv.swap source lo)
  let prepare (b : Bool) := R * g14PlaneOn lo hi hne χ b * M
  let z : ℝ := 1 / Real.sqrt 2
  let axis (b : Bool) := g14AxisState lo hi z (if b then z else -z)
  let ray (b : Bool) := ApplyGate L (axis b)
  let r := s lo * g14Cos χ / z
  have hz : 0 < z := by dsimp [z]; positivity
  have hz2 : z ^ 2 = 1/2 := by
    dsimp [z]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have ha (b : Bool) : Normalized (axis b) := by
    apply (normalized_iff_inner_self _).mpr
    change Inner (g14AxisState lo hi z _) (g14AxisState lo hi z _) = 1
    rw [g14AxisState_inner lo hi hne]
    have hh : z*z + z*z = 1 := by nlinarith [hz2]
    have hh' : ((z*z + z*z : ℝ) : ℂ) = 1 := by exact_mod_cast hh
    cases b <;> simpa using hh'
  have hor : Inner (ray true) (ray false) = 0 := by
    change Inner (ApplyGate L (axis true)) (ApplyGate L (axis false)) = 0
    rw [inner_applyGate hL]
    simp [axis, g14AxisState_inner lo hi hne]
  have hp : 0 < r := div_pos (mul_pos (hpos lo) (div_pos hχp (by positivity))) hz
  have hswap : Function.Involutive (Equiv.swap source lo) := by
    intro i
    simp
  have hM : M ∈ Matrix.unitaryGroup I ℂ := permMatrix_unitary hswap
  have hMket : ApplyGate M (Ket source) = Ket lo := by
    simpa [M] using applyGate_permMatrix_ket hswap source
  have hRinv : Rᴴ * R = 1 := Matrix.mem_unitaryGroup_iff'.mp hR
  have hRcancel :
      K * R = L * Matrix.diagonal (fun i => (s i : ℂ)) := by
    rw [hKsvd, mul_assoc, mul_assoc, hRinv, mul_one]
  refine ⟨prepare, ray, r, hχ1, hp,
    (fun b => Submonoid.mul_mem _ (Submonoid.mul_mem _ hR (g14PlaneOn_unitary lo hi hne χ b)) hM),
    (fun b => normalized_applyGate hL (ha b)), hor, ?_, ?_⟩
  · intro b
    have he (b : Bool) :
        ApplyGate (Matrix.diagonal fun i => (s i : ℂ))
          (g14AxisState lo hi (g14Cos χ) (if b then g14Sin χ else -g14Sin χ)) =
        (r : ℂ) • axis b := by
      have hsc : s hi * g14Sin χ = s lo * g14Cos χ := by
        unfold g14Sin g14Cos
        rw [hχ']
        field_simp [(hpos lo).ne']
      have hr : r * z = s lo * g14Cos χ := by dsimp [r]; exact div_mul_cancel₀ _ hz.ne'
      rw [g14AxisState_diagonal]
      funext i
      change g14AxisState lo hi (s lo * g14Cos χ)
          (s hi * (if b then g14Sin χ else -g14Sin χ)) i =
        (r : ℂ) * g14AxisState lo hi z (if b then z else -z) i
      by_cases h₁ : i = lo
      · simp [g14AxisState, h₁, ← Complex.ofReal_mul, hr]
      · by_cases h₂ : i = hi
        · cases b <;> simp [g14AxisState, h₂, Ne.symm hne, ← Complex.ofReal_mul, hr, hsc, mul_neg]
        · simp [g14AxisState, h₁, h₂]
    change K *ᵥ ((R * g14PlaneOn lo hi hne χ b * M) *ᵥ Ket source) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ K R, hRcancel,
      ← Matrix.mulVec_mulVec]
    change ApplyGate L (ApplyGate (Matrix.diagonal fun i => (s i : ℂ))
      (ApplyGate (g14PlaneOn lo hi hne χ b) (ApplyGate M (Ket source)))) = _
    rw [hMket, g14PlaneOn_source, he]
    exact Matrix.mulVec_smul _ _ _
  · change ‖R * g14PlaneOn lo hi hne χ true * M - R * g14PlaneOn lo hi hne χ false * M‖ ≤ _
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, CStarRing.norm_mul_mem_unitary _ hM,
      CStarRing.norm_mem_unitary_mul _ hR]
    exact g14PlaneOn_distance lo hi hne hχp

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower
