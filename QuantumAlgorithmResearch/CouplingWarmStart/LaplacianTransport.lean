import QuantumAlgorithmResearch.CouplingWarmStart.OperatorWarm
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.Basic
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring

/-!
# Centered Laplacian transport for the prescribed coupling

The forward pair kernel is distinct from the weighted-adjoint quantum channel.
Every transport identity below uses the literal original `C` and its powers.
Generic adjoint-positivity helpers remain private.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

variable {N : ℕ}

noncomputable section

/-- A private proof helper: the full complex trace adjoint of a CP map is
positive. Neither trace preservation, density normalization nor a Kraus witness
is supplied by the caller. No actual coupling conclusion is an input. -/
private theorem positive_trace_adjoint {N : ℕ}
    (T : Operator N →ₗ[ℂ] Operator N) (hT : CompletelyPositive T)
    (U : Operator N → Operator N)
    (hpair : ∀ A B : Operator N, Matrix.trace (T A * B)=Matrix.trace (A * U B))
    (B : Operator N) (hB : B.PosSemidef) : (U B).PosSemidef := by
  obtain ⟨n,K,hK,_⟩ := (clause2_conj2 T).mp hT
  have he : U B = ∑ k : Fin n, (K k)ᴴ * B * K k := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro A
    calc
      Matrix.trace (U B * A) = Matrix.trace (A * U B) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (T A * B) := (hpair A B).symm
      _ = Matrix.trace ((∑ k : Fin n, K k * A * (K k)ᴴ) * B) := by rw [hK A]
      _ = ∑ k : Fin n, Matrix.trace (((K k)ᴴ * B * K k) * A) := by
        rw [Finset.sum_mul,Matrix.trace_sum]
        apply Finset.sum_congr rfl
        intro k _
        simpa only [Matrix.mul_assoc] using
          Matrix.trace_mul_cycle (K k) A ((K k)ᴴ * B)
      _ = Matrix.trace ((∑ k : Fin n, (K k)ᴴ * B * K k) * A) := by
        rw [Finset.sum_mul,Matrix.trace_sum]
  rw [he]
  exact Matrix.posSemidef_sum Finset.univ (fun k _ => hB.conjTranspose_mul_mul_same (K k))


/-- The literal forward action on matrix coordinates, not the quantum lift. -/
def couplingForward (C : CouplingMatrix N) : Operator N →ₗ[ℂ] Operator N where
  toFun A a b := ∑ q : PairState N, (C (a, b) q : ℂ) * A q.1 q.2
  map_add' A B := by ext a b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' z A := by
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (C _ _ : ℂ) z, ← Finset.mul_sum]

/-- Entrywise stationary congruence by the positive diagonal square root. -/
def couplingWeight (π : Fin N → ℝ) (A : Operator N) : Operator N :=
  fun i j => stationaryWeight π i j * A i j

/-- The inverse congruence; positive stationary weights are required in laws. -/
def couplingUnweight (π : Fin N → ℝ) (A : Operator N) : Operator N :=
  fun i j => A i j / stationaryWeight π i j

/-- The weighted forward map paired with the prescribed lift. -/
def couplingWeightedForward (π : Fin N → ℝ) (C : CouplingMatrix N)
    (A : Operator N) : Operator N :=
  couplingUnweight π (couplingForward C (couplingWeight π A))

@[simp] theorem couplingForward_apply (C : CouplingMatrix N) (A : Operator N)
    (a b : Fin N) :
    couplingForward C A a b = ∑ q : PairState N, (C (a, b) q : ℂ) * A q.1 q.2 := rfl

private theorem weight_symm (π : Fin N → ℝ) (i j : Fin N) :
    stationaryWeight π i j = stationaryWeight π j i := by
  exact mul_comm _ _

theorem couplingWeight_unweight (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (A : Operator N) : couplingWeight π (couplingUnweight π A) = A := by
  ext i j
  exact mul_div_cancel₀ _ (stationaryWeight_ne_zero π hπ i j)

theorem couplingUnweight_weight (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (A : Operator N) : couplingUnweight π (couplingWeight π A) = A := by
  ext i j
  exact mul_div_cancel_left₀ _ (stationaryWeight_ne_zero π hπ i j)

theorem couplingWeight_eq_congruence (π : Fin N → ℝ) (A : Operator N) :
    couplingWeight π A =
      Matrix.diagonal (stationaryAmplitude π) * A *
        (Matrix.diagonal (stationaryAmplitude π))ᴴ := by
  ext i j
  simp [couplingWeight, stationaryWeight, stationaryAmplitude, mul_assoc, mul_comm]

theorem couplingUnweight_eq_congruence (π : Fin N → ℝ) (A : Operator N) :
    couplingUnweight π A =
      Matrix.diagonal (fun i => (stationaryAmplitude π i)⁻¹) * A *
        (Matrix.diagonal (fun i => (stationaryAmplitude π i)⁻¹))ᴴ := by
  ext i j
  simp [couplingUnweight, stationaryWeight, stationaryAmplitude, div_eq_mul_inv,
    _root_.mul_inv_rev, mul_assoc, mul_comm]

theorem couplingWeight_positive (π : Fin N → ℝ) (A : Operator N)
    (hA : A.PosSemidef) : (couplingWeight π A).PosSemidef := by
  rw [couplingWeight_eq_congruence]
  exact hA.mul_mul_conjTranspose_same _

theorem couplingUnweight_positive (π : Fin N → ℝ) (A : Operator N)
    (hA : A.PosSemidef) : (couplingUnweight π A).PosSemidef := by
  rw [couplingUnweight_eq_congruence]
  exact hA.mul_mul_conjTranspose_same _

theorem couplingForward_one : couplingForward (1 : CouplingMatrix N) = LinearMap.id := by
  ext A i j
  simp only [couplingForward_apply, Matrix.one_apply, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, LinearMap.id_apply]

theorem couplingForward_mul (C D : CouplingMatrix N) :
    couplingForward (C * D) = (couplingForward C).comp (couplingForward D) := by
  ext A i j
  simp only [couplingForward_apply, LinearMap.comp_apply, Matrix.mul_apply,
    Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem couplingForward_pow (C : CouplingMatrix N) (m : ℕ) :
    couplingForward C ^ m = couplingForward (C ^ m) := by
  induction m with
  | zero =>
      change (1 : Operator N →ₗ[ℂ] Operator N) = couplingForward (1 : CouplingMatrix N)
      simpa only [Module.End.one_eq_id] using (couplingForward_one (N := N)).symm
  | succ m ih => rw [pow_succ', ih, pow_succ', couplingForward_mul]; rfl

/-- Plain trace duality retains the exchange symmetry of the literal source. -/
theorem couplingLift_forward_trace (π : Fin N → ℝ) (C : CouplingMatrix N)
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (A B : Operator N) :
    Matrix.trace (couplingLift π C A * B) =
      Matrix.trace (A * couplingWeightedForward π C B) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, couplingLift_apply,
    couplingWeightedForward, couplingUnweight, couplingForward_apply, couplingWeight,
    Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hswap b a i j, weight_symm π b a, weight_symm π j i]
  ring

/-- CP of the original lift implies positivity of its actual trace adjoint. -/
theorem couplingWeightedForward_positive (π : Fin N → ℝ) (C : CouplingMatrix N)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (A : Operator N) (hA : A.PosSemidef) :
    (couplingWeightedForward π C A).PosSemidef :=
  positive_trace_adjoint (couplingLift π C) hCP (couplingWeightedForward π C)
    (couplingLift_forward_trace π C hswap) A hA

/-- The forward pair action is positive by the original quantum CP hypothesis,
not by classical entrywise nonnegativity alone. -/
theorem couplingForward_positive (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (A : Operator N) (hA : A.PosSemidef) : (couplingForward C A).PosSemidef := by
  have h := couplingWeightedForward_positive π C hCP hswap (couplingUnweight π A)
    (couplingUnweight_positive π A hA)
  have hw := couplingWeight_positive π _ h
  simpa only [couplingWeightedForward, couplingWeight_unweight π hπ] using hw

/-- The initial centered stationary Laplacian as an actual positive congruence. -/
def stationaryLaplacian (π : Fin N → ℝ) : Operator N :=
  couplingWeight π (1 - qsampleMatrix π)

/-- The genuine forward transport of the initial Laplacian. -/
def couplingLaplacian (π : Fin N → ℝ) (C : CouplingMatrix N) (m : ℕ) : Operator N :=
  (couplingForward C ^ m) (stationaryLaplacian π)

/-- The actual stationary average of the original coupling's survival. -/
def stationaryMeanSurvival (π : Fin N → ℝ) (C : CouplingMatrix N) (m : ℕ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, π i * π j * survival C m i j

private theorem weight_square (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i) (i j : Fin N) :
    stationaryWeight π i j * stationaryWeight π i j = (π i : ℂ) * (π j : ℂ) := by
  calc
    _ = stationaryWeight π i i * stationaryWeight π j j := by
      unfold stationaryWeight
      ring
    _ = _ := by rw [stationaryWeight_diag π hπ, stationaryWeight_diag π hπ]

theorem stationaryLaplacian_apply (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (i j : Fin N) :
    stationaryLaplacian π i j = (if i = j then (π i : ℂ) else 0) -
      (π i : ℂ) * (π j : ℂ) := by
  change stationaryWeight π i j * ((if i = j then 1 else 0) - stationaryWeight π i j) = _
  rw [mul_sub, weight_square π hπ]
  by_cases h : i = j
  · subst j; simp [stationaryWeight_diag π hπ]
  · simp [h]

theorem stationaryLaplacian_row_zero (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hπSum : ∑ i, π i = 1) (i : Fin N) :
    ∑ j, stationaryLaplacian π i j = 0 := by
  simp [stationaryLaplacian_apply π hπ, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Complex.ofReal_sum, hπSum]

theorem stationaryLaplacian_positive (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hπSum : ∑ i, π i = 1) : (stationaryLaplacian π).PosSemidef := by
  have hv := stationaryAmplitude_normalized π hπ hπSum
  have hp := isOrthogonalProjector_compl (isOrthogonalProjector_outerProduct hv)
  have hpos := Matrix.posSemidef_conjTranspose_mul_self (1 - outerProduct (stationaryAmplitude π))
  rw [show (1 - outerProduct (stationaryAmplitude π))ᴴ =
    1 - outerProduct (stationaryAmplitude π) from hp.2, hp.1] at hpos
  rw [← qsampleMatrix_eq_outerProduct] at hpos
  exact couplingWeight_positive π _ hpos

@[simp] theorem couplingLaplacian_zero (π : Fin N → ℝ) (C : CouplingMatrix N) :
    couplingLaplacian π C 0 = stationaryLaplacian π := rfl

@[simp] theorem couplingLaplacian_succ (π : Fin N → ℝ) (C : CouplingMatrix N)
    (m : ℕ) : couplingLaplacian π C (m + 1) =
      couplingForward C (couplingLaplacian π C m) := by
  simp only [couplingLaplacian, pow_succ', Module.End.mul_apply]

theorem couplingLaplacian_eq_forward_pow (π : Fin N → ℝ) (C : CouplingMatrix N)
    (m : ℕ) : couplingLaplacian π C m = couplingForward (C ^ m) (stationaryLaplacian π) := by
  rw [couplingLaplacian, couplingForward_pow]

theorem couplingLaplacian_positive (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1) (C : CouplingMatrix N)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i)) (m : ℕ) :
    (couplingLaplacian π C m).PosSemidef := by
  induction m with
  | zero => exact stationaryLaplacian_positive π (fun i => (hπ i).le) hπSum
  | succ m ih =>
      rw [couplingLaplacian_succ]
      exact couplingForward_positive π hπ C hCP hswap _ ih

/-- The first marginal acts on actual row sums, including complex matrices. -/
theorem couplingForward_row_sum (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (A : Operator N) (a : Fin N) :
    ∑ b, couplingForward C A a b = ∑ i, (P a i : ℂ) * (∑ j, A i j) := by
  simp only [couplingForward_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, hmarginal]
  rw [Finset.mul_sum]

theorem couplingLaplacian_row_zero (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hπSum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ)
    (C : CouplingMatrix N)
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (m : ℕ) (a : Fin N) : ∑ b, couplingLaplacian π C m a b = 0 := by
  induction m generalizing a with
  | zero => exact stationaryLaplacian_row_zero π hπ hπSum a
  | succ m ih =>
      rw [couplingLaplacian_succ, couplingForward_row_sum P C hmarginal]
      simp only [ih, mul_zero, Finset.sum_const_zero]

theorem couplingWeightedForward_iterate (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N) (m : ℕ) (B : Operator N) :
    (couplingWeightedForward π C)^[m] B =
      couplingUnweight π ((couplingForward C ^ m) (couplingWeight π B)) := by
  induction m with
  | zero => simp [couplingUnweight_weight π hπ]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [couplingWeightedForward, couplingWeight_unweight π hπ,
        pow_succ', Module.End.mul_apply]

/-- All-step trace pairing is proved for arbitrary complex inputs and tests. -/
theorem couplingIterate_forward_trace (π : Fin N → ℝ) (C : CouplingMatrix N)
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (m : ℕ) (A B : Operator N) :
    Matrix.trace (couplingIterate π C m A * B) =
      Matrix.trace (A * (couplingWeightedForward π C)^[m] B) := by
  induction m generalizing B with
  | zero => rfl
  | succ m ih =>
      rw [couplingIterate_succ, couplingLift_forward_trace π C hswap, ih,
        Function.iterate_succ_apply]

private theorem unweight_trace_swap (π : Fin N → ℝ) (A B : Operator N) :
    Matrix.trace (A * couplingUnweight π B) =
      Matrix.trace (couplingUnweight π A * B) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, couplingUnweight]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [weight_symm π j i]
  ring

/-- The real original iterate is paired with its constructed forward Laplacian.
No density, diagonal-input, output, positivity or convergence premise is used. -/
theorem coupling_laplacian_trace_duality (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (C : CouplingMatrix N)
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (m : ℕ) (A : Operator N) :
    Matrix.trace ((1 - qsampleMatrix π) * couplingIterate π C m A) =
      Matrix.trace (couplingUnweight π A * couplingLaplacian π C m) := by
  rw [Matrix.trace_mul_comm, couplingIterate_forward_trace π C hswap,
    couplingWeightedForward_iterate π hπ, unweight_trace_swap]
  rfl

/-- Orthogonal centering on the uniform vector. No qsample preparation is used. -/
def couplingCentering (N : ℕ) : Operator N :=
  (1 : Operator N) - Matrix.of (fun (_ _ : Fin N) => (N : ℂ)⁻¹)

theorem couplingCentering_hermitian (N : ℕ) :
    (couplingCentering N).IsHermitian := by
  change (couplingCentering N)ᴴ = couplingCentering N
  ext i j
  simp [couplingCentering, Matrix.conjTranspose_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.of_apply, eq_comm]

theorem couplingLaplacian_mul_centering (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hπSum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (m : ℕ) : couplingLaplacian π C m * couplingCentering N =
      couplingLaplacian π C m := by
  have hz : couplingLaplacian π C m *
      Matrix.of (fun (_ _ : Fin N) => (N : ℂ)⁻¹) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, ← Finset.sum_mul, Matrix.zero_apply]
    rw [couplingLaplacian_row_zero π hπ hπSum P C hmarginal, zero_mul]
  rw [couplingCentering, Matrix.mul_sub, Matrix.mul_one, hz, sub_zero]

theorem couplingCentering_mul_laplacian (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i)) (m : ℕ) :
    couplingCentering N * couplingLaplacian π C m =
      couplingLaplacian π C m := by
  have hL := couplingLaplacian_positive π hπ hπSum C hCP hswap m
  have hr := couplingLaplacian_mul_centering π (fun i => (hπ i).le) hπSum P C hmarginal m
  have hl := congrArg Matrix.conjTranspose hr
  have hLh : (couplingLaplacian π C m)ᴴ = couplingLaplacian π C m := hL.isHermitian
  have hPh : (couplingCentering N)ᴴ = couplingCentering N := couplingCentering_hermitian N
  simpa only [Matrix.conjTranspose_mul, hLh, hPh] using hl

theorem couplingLaplacian_centered (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i)) (m : ℕ) :
    couplingCentering N * couplingLaplacian π C m * couplingCentering N =
      couplingLaplacian π C m := by
  rw [couplingCentering_mul_laplacian π hπ hπSum P C hmarginal hCP hswap,
    couplingLaplacian_mul_centering π (fun i => (hπ i).le) hπSum P C hmarginal]

private theorem stationary_target_overlap (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N)) (m : ℕ) :
    Matrix.trace (qsampleMatrix π * couplingIterate π C m (stationaryDiagonal π)) =
      1 - (stationaryMeanSurvival π C m : ℂ) := by
  have he : Matrix.trace (qsampleMatrix π *
      couplingIterate π C m (stationaryDiagonal π)) =
      ∑ i : Fin N, ∑ j : Fin N, ((π i * π j * (1 - survival C m i j) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, qsampleMatrix,
      iterate_stationaryDiagonal_survival π hπ C hC]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [weight_symm π j i, ← mul_assoc, weight_square π (fun i => (hπ i).le)]
    push_cast
    ring
  have hprod : (∑ i : Fin N, ∑ j : Fin N, π i * π j) = 1 := by
    simp_rw [← Finset.mul_sum, hπSum, mul_one]
    exact hπSum
  have hreal : (∑ i : Fin N, ∑ j : Fin N, π i * π j * (1 - survival C m i j)) =
      1 - stationaryMeanSurvival π C m := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hprod, stationaryMeanSurvival]
  rw [he]
  simp_rw [← Complex.ofReal_sum]
  exact_mod_cast hreal

/-- The constructed positive Laplacian has exactly the original weighted
survival mass, obtained from the actual source iterate rather than assumed. -/
theorem couplingLaplacian_trace (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0) (m : ℕ) :
    Matrix.trace (couplingLaplacian π C m) = (stationaryMeanSurvival π C m : ℂ) := by
  have hp := coupling_laplacian_trace_duality π hπ C hswap m (stationaryDiagonal π)
  have hd : couplingUnweight π (stationaryDiagonal π) = 1 := by
    ext i j
    simp [couplingUnweight, stationaryDiagonal_div_weight π hπ, Matrix.one_apply]
  rw [hd, Matrix.one_mul] at hp
  rw [← hp, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
    (couplingIterate_preservesDensity π hπ C hCP hstat m (stationaryDiagonal π)
      (stationaryDiagonal_density π (fun i => (hπ i).le) hπSum)).2,
    stationary_target_overlap π hπ hπSum C hC m]
  ring

/-- The full centered inverse-stationary congruence, including coherences. -/
def couplingCenteredInput (π : Fin N → ℝ) (A : Operator N) : Operator N :=
  couplingCentering N * couplingUnweight π A * couplingCentering N

theorem couplingCenteredInput_trace_laplacian (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (m : ℕ) (A : Operator N) :
    Matrix.trace (couplingCenteredInput π A * couplingLaplacian π C m) =
      Matrix.trace (couplingUnweight π A * couplingLaplacian π C m) := by
  unfold couplingCenteredInput
  calc
    _ = Matrix.trace (couplingCentering N * couplingUnweight π A *
        (couplingCentering N * couplingLaplacian π C m)) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace ((couplingCentering N * couplingLaplacian π C m) *
        couplingCentering N * couplingUnweight π A) := Matrix.trace_mul_cycle _ _ _
    _ = Matrix.trace (couplingLaplacian π C m * couplingUnweight π A) := by
      rw [couplingLaplacian_centered π hπ hπSum P C hmarginal hCP hswap]
    _ = _ := Matrix.trace_mul_comm _ _

private theorem positive_trace_product (A B : Operator N)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (Matrix.trace (A * B)).re := by
  have hs : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hp := (hB.mul_mul_conjTranspose_same (CFC.sqrt A)).trace_nonneg
  rw [hs, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self A hA.nonneg] at hp
  exact (Complex.nonneg_iff.mp hp).1

/-- A centered full-matrix certificate bounds the original channel's actual
projection error. Positivity, centering and survival trace are all derived. -/
theorem centered_coupling_projection_bound (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (ρ : Operator N) (κ : ℝ)
    (hcenter : ((κ : ℂ) • couplingCentering N - couplingCenteredInput π ρ).PosSemidef)
    (m : ℕ) :
    (Matrix.trace ((1 - qsampleMatrix π) * couplingIterate π C m ρ)).re ≤
      κ * stationaryMeanSurvival π C m := by
  have hp := positive_trace_product _ _ hcenter
    (couplingLaplacian_positive π hπ hπSum C hCP hswap m)
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    couplingCentering_mul_laplacian π hπ hπSum P C hmarginal hCP hswap,
    couplingCenteredInput_trace_laplacian π hπ hπSum P C hmarginal hCP hswap,
    couplingLaplacian_trace π hπ hπSum C hC hCP hswap hstat] at hp
  simp only [smul_eq_mul, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hp
  rw [coupling_laplacian_trace_duality π hπ C hswap]
  linarith

/-- The centered certificate controls full half trace distance for any density
input, not merely its populations or its overlap with the pure target. -/
theorem centered_coupling_trace_bound (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπSum : ∑ i, π i = 1) (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (κ : ℝ)
    (hcenter : ((κ : ℂ) • couplingCentering N - couplingCenteredInput π ρ).PosSemidef)
    (m : ℕ) :
    Matrix.traceNorm (couplingIterate π C m ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (κ * stationaryMeanSurvival π C m) := by
  have hp := centered_coupling_projection_bound π hπ hπSum P C hC hmarginal hCP
    hswap hstat ρ κ hcenter m
  have hσ := couplingIterate_preservesDensity π hπ C hCP hstat m ρ hρ
  exact (coupling_qsample_trace_le_leakage π (fun i => (hπ i).le) hπSum _ hσ).trans
    (Real.sqrt_le_sqrt hp)

/-- A classical worst-pair envelope bounds the actual weighted mean. Computing
or enumerating the stationary table is not a premise of an implementation. -/
theorem stationaryMeanSurvival_le (π : Fin N → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (hπSum : ∑ i, π i = 1) (C : CouplingMatrix N) (m : ℕ) (s : ℝ)
    (hsurvival : ∀ i j, survival C m i j ≤ s) : stationaryMeanSurvival π C m ≤ s := by
  calc
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, π i * π j * s := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hsurvival i j) (mul_nonneg (hπ i) (hπ j))
    _ = s := by
      have hprod : (∑ i : Fin N, ∑ j : Fin N, π i * π j) = 1 := by
        simp_rw [← Finset.mul_sum, hπSum, mul_one]
        exact hπSum
      simp only [← Finset.sum_mul]
      rw [hprod, one_mul]

/-- The initial-sensitive centered certificate consumes the same classical
survival envelope as the original coupling, with no output convergence premise. -/
theorem centered_coupling_trace_bound_of_survival
    (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (hπSum : ∑ i, π i = 1)
    (P : Matrix (Fin N) (Fin N) ℝ) (C : CouplingMatrix N)
    (hC : C ∈ Matrix.colStochastic ℝ (PairState N))
    (hmarginal : ∀ a i j : Fin N, ∑ b, C (a, b) (i, j) = P a i)
    (hCP : CompletelyPositive (couplingLift π C))
    (hswap : ∀ a b i j : Fin N, C (a, b) (i, j) = C (b, a) (j, i))
    (hstat : ∀ a b : Fin N, ∑ i : Fin N, π i * C (a, b) (i, i) =
      if a = b then π a else 0)
    (ρ : Operator N) (hρ : IsDensityOperator ρ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hcenter : ((κ : ℂ) • couplingCentering N - couplingCenteredInput π ρ).PosSemidef)
    (m : ℕ) (s : ℝ) (hsurvival : ∀ i j, survival C m i j ≤ s) :
    Matrix.traceNorm (couplingIterate π C m ρ - qsampleMatrix π) / 2 ≤
      Real.sqrt (κ * s) :=
  (centered_coupling_trace_bound π hπ hπSum P C hC hmarginal hCP hswap hstat
    ρ hρ κ hcenter m).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (stationaryMeanSurvival_le π (fun i => (hπ i).le) hπSum C m s hsurvival) hκ))

end

end QuantumAlgorithmResearch.CouplingWarmStart
