import QuantumAlgorithmResearch.CouplingWarmStart.LaplacianTransport
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MbqcFlow.FlowDecision
/-!
# Nonorthogonal coordinates for the centered subspace

The columns are e_j-e_last, with Gram I+J rather than I.  Factoring the actual
orthogonal centering matrix through this frame proves both directions of the
PSD certificate equivalence, including the empty frame at k=0.
-/
set_option autoImplicit false
open Matrix
open QuantumAlgorithmResearch.CouplingWarmStart
open scoped BigOperators ComplexOrder MatrixOrder
namespace QuantumAlgorithmResearch.CouplingWarmStart

/-- Literal nonorthogonal basis of the all-ones orthogonal complement. -/
def couplingDifferenceFrame (k : ℕ) : Matrix (Fin (k+1)) (Fin k) ℂ :=
  Matrix.of (fun i j => if i = Fin.castSucc j then 1 else if i = Fin.last k then -1 else 0)

private theorem difference_castSucc (k : ℕ) (i j : Fin k) :
    couplingDifferenceFrame k (Fin.castSucc i) j = if i = j then 1 else 0 := by
  simp [couplingDifferenceFrame]

private theorem difference_last (k : ℕ) (j : Fin k) :
    couplingDifferenceFrame k (Fin.last k) j = -1 := by
  have hj : Fin.last k ≠ Fin.castSucc j := (Fin.castSucc_ne_last j).symm
  simp [couplingDifferenceFrame, hj]

private theorem difference_column_sum (k : ℕ) (j : Fin k) :
    ∑ i, couplingDifferenceFrame k i j = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [difference_castSucc, difference_last]

theorem couplingDifferenceFrame_gram (k : ℕ) :
    (couplingDifferenceFrame k)ᴴ * couplingDifferenceFrame k =
      (1 : Matrix (Fin k) (Fin k) ℂ) + Matrix.of (fun _ _ => (1 : ℂ)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fin.sum_univ_castSucc]
  simp [difference_castSucc, difference_last, Matrix.one_apply, eq_comm]

theorem couplingDifferenceFrame_centered (k : ℕ) :
    couplingCentering (k+1) * couplingDifferenceFrame k = couplingDifferenceFrame k := by
  rw [couplingCentering, Matrix.sub_mul, Matrix.one_mul]
  have hz : Matrix.of (fun (_ _ : Fin (k+1)) => ((k+1 : ℕ) : ℂ)⁻¹) *
      couplingDifferenceFrame k = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, ← Finset.mul_sum,
      difference_column_sum, mul_zero, Matrix.zero_apply]
  rw [hz, sub_zero]

private theorem centering_column_sum (k : ℕ) (j : Fin (k+1)) :
    ∑ i, couplingCentering (k+1) i j = 0 := by
  simp only [couplingCentering, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [mul_inv_cancel₀ hn, sub_self]

/-- The first k rows of the orthogonal centering matrix. -/
noncomputable def couplingDifferenceCoordinates (k : ℕ) : Matrix (Fin k) (Fin (k+1)) ℂ :=
  Matrix.of (fun i j => couplingCentering (k+1) (Fin.castSucc i) j)

theorem couplingDifferenceFrame_coordinates (k : ℕ) :
    couplingDifferenceFrame k * couplingDifferenceCoordinates k = couplingCentering (k+1) := by
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i
  · have hs := centering_column_sum k j
    rw [Fin.sum_univ_castSucc] at hs
    simp only [Matrix.mul_apply, difference_last, couplingDifferenceCoordinates,
      Matrix.of_apply, neg_one_mul, Finset.sum_neg_distrib]
    linear_combination -hs
  · simp [Matrix.mul_apply, difference_castSucc, couplingDifferenceCoordinates]

private theorem supported_psd_iff (k : ℕ) (K : Operator (k+1)) :
    (couplingCentering (k+1) * K * couplingCentering (k+1)).PosSemidef ↔
      ((couplingDifferenceFrame k)ᴴ * K * couplingDifferenceFrame k).PosSemidef := by
  have hPH := couplingDifferenceFrame_centered k
  have hHB := couplingDifferenceFrame_coordinates k
  have hP : (couplingCentering (k+1))ᴴ = couplingCentering (k+1) :=
    couplingCentering_hermitian (k+1)
  have hHP : (couplingDifferenceFrame k)ᴴ * couplingCentering (k+1) =
      (couplingDifferenceFrame k)ᴴ := by
    have h := congrArg Matrix.conjTranspose hPH
    simpa only [Matrix.conjTranspose_mul, hP] using h
  constructor
  · intro h
    have hp := h.conjTranspose_mul_mul_same (couplingDifferenceFrame k)
    have he : (couplingDifferenceFrame k)ᴴ *
        (couplingCentering (k+1) * K * couplingCentering (k+1)) *
          couplingDifferenceFrame k =
        (couplingDifferenceFrame k)ᴴ * K * couplingDifferenceFrame k := by
      calc
        _ = ((couplingDifferenceFrame k)ᴴ * couplingCentering (k+1)) * K *
            (couplingCentering (k+1) * couplingDifferenceFrame k) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hHP, hPH]
    rw [he] at hp
    exact hp
  · intro h
    have hp := h.conjTranspose_mul_mul_same (couplingDifferenceCoordinates k)
    have he : (couplingDifferenceCoordinates k)ᴴ *
        ((couplingDifferenceFrame k)ᴴ * K * couplingDifferenceFrame k) *
          couplingDifferenceCoordinates k =
        couplingCentering (k+1) * K * couplingCentering (k+1) := by
      calc
        _ = (couplingDifferenceFrame k * couplingDifferenceCoordinates k)ᴴ * K *
            (couplingDifferenceFrame k * couplingDifferenceCoordinates k) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hHB, hP]
    rw [he] at hp
    exact hp

/-- Raw centered certificate equivalence; R need not be Hermitian or positive,
and kappa need not be nonnegative. The nonorthogonal Gram is retained. -/
theorem couplingDifferenceFrame_psd_iff (k : ℕ) (R : Operator (k+1)) (κ : ℝ) :
    (((κ : ℂ) • couplingCentering (k+1)) -
      couplingCentering (k+1) * R * couplingCentering (k+1)).PosSemidef ↔
      ((couplingDifferenceFrame k)ᴴ * (((κ : ℂ) • (1 : Operator (k+1))) - R) *
        couplingDifferenceFrame k).PosSemidef := by
  have hPP : couplingCentering (k+1) * couplingCentering (k+1) =
      couplingCentering (k+1) := by
    calc
      _ = couplingCentering (k+1) *
          (couplingDifferenceFrame k * couplingDifferenceCoordinates k) := by
        rw [couplingDifferenceFrame_coordinates]
      _ = (couplingCentering (k+1) * couplingDifferenceFrame k) *
          couplingDifferenceCoordinates k := by rw [Matrix.mul_assoc]
      _ = _ := by rw [couplingDifferenceFrame_centered, couplingDifferenceFrame_coordinates]
  have he : couplingCentering (k+1) * (((κ : ℂ) • (1 : Operator (k+1))) - R) *
      couplingCentering (k+1) =
      (κ : ℂ) • couplingCentering (k+1) -
        couplingCentering (k+1) * R * couplingCentering (k+1) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul,
      Matrix.smul_mul, hPP]
  rw [← he]
  exact supported_psd_iff k _

end QuantumAlgorithmResearch.CouplingWarmStart
