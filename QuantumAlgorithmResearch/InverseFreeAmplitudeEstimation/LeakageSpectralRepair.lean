import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.HermitianFunctionStability
import Qatlib.Foundations.PureStateMath.MixedState
import Mathlib.LinearAlgebra.Matrix.PosDef
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.WalkSearch.Spectral

/-!
# Total two-dimensional leakage repair

The noisy Hermitian matrix is clipped on its actual complete spectrum. All
records give a positive repair and an invertible square root. Stability uses
the Frobenius cross-spectrum theorem, without a commutation hypothesis.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator

noncomputable def leakageClip (delta x : ℝ) : ℝ := min (max x 0) (delta^2)

noncomputable def leakageRepair (delta : ℝ) (T : Operator 2) (hT : T.IsHermitian) :
    Operator 2 := hermitianFunction T hT (fun x => (leakageClip delta x : ℂ))

noncomputable def leakageRoot (delta : ℝ) (T : Operator 2) (hT : T.IsHermitian) :
    Operator 2 := hermitianFunction T hT (fun x => (Real.sqrt (1-leakageClip delta x) : ℂ))

theorem leakageClip_nonneg (delta x : ℝ) : 0 ≤ leakageClip delta x :=
  le_min (le_max_right _ _) (sq_nonneg _)

theorem leakageClip_le (delta x : ℝ) : leakageClip delta x ≤ delta^2 := min_le_right _ _

theorem leakageClip_eq (delta x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ delta^2) :
    leakageClip delta x = x := by
  simp only [leakageClip, max_eq_left hx, min_eq_left hx']

theorem leakageClip_lipschitz (delta x y : ℝ) :
    |leakageClip delta x-leakageClip delta y| ≤ |x-y| := by
  have hp := le_abs_self (x-y)
  have hn := neg_le_abs (x-y)
  unfold leakageClip
  simp only [min_def, max_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

private theorem delta_sq_small (delta : ℝ) (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) :
    delta^2 < 1 := by nlinarith

private theorem leakage_root_scalar_bounds (delta x : ℝ)
    (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) :
    0 < Real.sqrt (1-leakageClip delta x) ∧
    Real.sqrt (1-leakageClip delta x) ≤ 1 ∧
    |Real.sqrt (1-leakageClip delta x)-1| ≤ delta^2 := by
  have hc0 := leakageClip_nonneg delta x
  have hc := leakageClip_le delta x
  have hd1 := delta_sq_small delta hd0 hd
  have hpos : 0 < 1-leakageClip delta x := by linarith
  have hspos := Real.sqrt_pos.mpr hpos
  have hsq := Real.sq_sqrt hpos.le
  have hsle : Real.sqrt (1-leakageClip delta x) ≤ 1 := by
    nlinarith [Real.sqrt_nonneg (1-leakageClip delta x)]
  refine ⟨hspos, hsle, ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hsle)]
  nlinarith [mul_nonneg hspos.le (sub_nonneg.mpr hsle)]

private theorem leakage_root_scalar_lipschitz (delta x y : ℝ)
    (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) :
    |Real.sqrt (1-leakageClip delta x)-Real.sqrt (1-leakageClip delta y)| ≤
      (1/(2*Real.sqrt (1-delta^2)))*|x-y| := by
  have hd1 := delta_sq_small delta hd0 hd
  have hs : 0 < Real.sqrt (1-delta^2) := Real.sqrt_pos.mpr (by linarith)
  have ha0 : 0 ≤ 1-leakageClip delta x := by
    have h := leakageClip_le delta x
    linarith
  have hb0 : 0 ≤ 1-leakageClip delta y := by
    have h := leakageClip_le delta y
    linarith
  have ha := Real.sq_sqrt ha0
  have hb := Real.sq_sqrt hb0
  have hax : Real.sqrt (1-delta^2) ≤ Real.sqrt (1-leakageClip delta x) :=
    Real.sqrt_le_sqrt (by linarith [leakageClip_le delta x])
  have hby : Real.sqrt (1-delta^2) ≤ Real.sqrt (1-leakageClip delta y) :=
    Real.sqrt_le_sqrt (by linarith [leakageClip_le delta y])
  have he : (Real.sqrt (1-leakageClip delta x)-Real.sqrt (1-leakageClip delta y))*
      (Real.sqrt (1-leakageClip delta x)+Real.sqrt (1-leakageClip delta y)) =
      leakageClip delta y-leakageClip delta x := by nlinarith
  have heabs := congrArg abs he
  rw [abs_mul, abs_of_nonneg (by linarith :
    0 ≤ Real.sqrt (1-leakageClip delta x)+Real.sqrt (1-leakageClip delta y)),
    abs_sub_comm (leakageClip delta y)] at heabs
  have hprod :
      |Real.sqrt (1-leakageClip delta x)-Real.sqrt (1-leakageClip delta y)| *
        (2*Real.sqrt (1-delta^2)) ≤ |x-y| := by
    calc
      _ ≤ |Real.sqrt (1-leakageClip delta x)-Real.sqrt (1-leakageClip delta y)| *
          (Real.sqrt (1-leakageClip delta x)+Real.sqrt (1-leakageClip delta y)) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |leakageClip delta x-leakageClip delta y| := heabs
      _ ≤ |x-y| := leakageClip_lipschitz delta x y
  have hdiv := (le_div_iff₀ (by positivity : 0 < 2*Real.sqrt (1-delta^2))).mpr hprod
  simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hdiv

private theorem two_spectral_mul
    (b : OrthonormalBasis (Fin (Fintype.card (Fin 2))) ℂ (EuclideanSpace ℂ (Fin 2)))
    (f g : Fin (Fintype.card (Fin 2)) → ℂ) :
    spectralDiagonal b f * spectralDiagonal b g = spectralDiagonal b (fun i => f i*g i) := by
  unfold spectralDiagonal
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (basisColumns b)ᴴ (basisColumns b),
    basisColumns_adjoint_mul, Matrix.one_mul, ← Matrix.mul_assoc (diagonal f) (diagonal g),
    Matrix.diagonal_mul_diagonal]

private theorem two_real_spectral_psd
    (b : OrthonormalBasis (Fin (Fintype.card (Fin 2))) ℂ (EuclideanSpace ℂ (Fin 2)))
    (f : Fin (Fintype.card (Fin 2)) → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (spectralDiagonal b (fun i => (f i : ℂ))).PosSemidef := by
  exact (Matrix.PosSemidef.diagonal (fun i => RCLike.ofReal_nonneg.mpr (hf i))).mul_mul_conjTranspose_same (basisColumns b)

theorem leakageRepair_eq_self (E : Operator 2) (hE : E.IsHermitian) (delta : ℝ)
    (hlo : ∀ i, 0 ≤ orderedHermitianValues hE i)
    (hhi : ∀ i, orderedHermitianValues hE i ≤ delta^2) :
    leakageRepair delta E hE = E := by
  conv_rhs => rw [orderedHermitian_diagonal hE]
  unfold leakageRepair hermitianFunction
  congr 1
  funext i
  dsimp only
  rw [leakageClip_eq delta _ (hlo i) (hhi i)]

theorem leakageRepair_posSemidef (T : Operator 2) (hT : T.IsHermitian) (delta : ℝ) :
    (leakageRepair delta T hT).PosSemidef :=
  two_real_spectral_psd _ _ (fun _ => leakageClip_nonneg delta _)

theorem leakageRepair_upper_posSemidef (T : Operator 2) (hT : T.IsHermitian) (delta : ℝ) :
    (((delta^2 : ℝ) : ℂ) • (1 : Operator 2)-leakageRepair delta T hT).PosSemidef := by
  rw [← spectralDiagonal_const (orderedHermitianBasis hT) ((delta^2 : ℝ) : ℂ)]
  change (spectralDiagonal _ _-spectralDiagonal _ _).PosSemidef
  rw [spectralDiagonal_sub]
  simp only [← Complex.ofReal_sub]
  exact two_real_spectral_psd _ _ (fun i => sub_nonneg.mpr (leakageClip_le delta _))

theorem leakageRoot_posSemidef (T : Operator 2) (hT : T.IsHermitian) (delta : ℝ) :
    (leakageRoot delta T hT).PosSemidef :=
  two_real_spectral_psd _ _ (fun _ => Real.sqrt_nonneg _)

theorem leakageRoot_mul_self (T : Operator 2) (hT : T.IsHermitian) (delta : ℝ)
    (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) :
    leakageRoot delta T hT * leakageRoot delta T hT = 1-leakageRepair delta T hT := by
  have hc : spectralDiagonal (orderedHermitianBasis hT) (fun _ => (1 : ℂ)) =
      (1 : Operator 2) := by simpa only [one_smul] using spectralDiagonal_const (orderedHermitianBasis hT) 1
  change spectralDiagonal _ _ * spectralDiagonal _ _ = 1-spectralDiagonal _ _
  rw [two_spectral_mul, ← hc, spectralDiagonal_sub]
  congr 1
  funext i
  have hp : 0 ≤ 1-leakageClip delta (orderedHermitianValues hT i) := by
    have hd1 := delta_sq_small delta hd0 hd
    linarith [leakageClip_le delta (orderedHermitianValues hT i)]
  dsimp only
  exact_mod_cast (show Real.sqrt (1-leakageClip delta (orderedHermitianValues hT i))*
      Real.sqrt (1-leakageClip delta (orderedHermitianValues hT i)) =
        1-leakageClip delta (orderedHermitianValues hT i) from by
    nlinarith [Real.sq_sqrt hp])

theorem leakageRoot_isUnit (T : Operator 2) (hT : T.IsHermitian) (delta : ℝ)
    (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) : IsUnit (leakageRoot delta T hT) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨spectralDiagonal (orderedHermitianBasis hT)
    (fun i => ((Real.sqrt (1-leakageClip delta (orderedHermitianValues hT i)) : ℂ))⁻¹), ?_⟩
  change spectralDiagonal _ _ * spectralDiagonal _ _ = 1
  rw [two_spectral_mul]
  have he (i : Fin (Fintype.card (Fin 2))) :
      (Real.sqrt (1-leakageClip delta (orderedHermitianValues hT i)) : ℂ) ≠ 0 := by
    exact_mod_cast (leakage_root_scalar_bounds delta _ hd0 hd).1.ne'
  simp only [mul_inv_cancel₀ (he _)]
  simpa only [one_smul] using spectralDiagonal_const (orderedHermitianBasis hT) 1

theorem leakageRoot_near_one (T : Operator 2) (hT : T.IsHermitian) (delta : ℝ)
    (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) : ‖leakageRoot delta T hT-1‖ ≤ delta^2 := by
  have hc : spectralDiagonal (orderedHermitianBasis hT) (fun _ => (1 : ℂ)) =
      (1 : Operator 2) := by simpa only [one_smul] using spectralDiagonal_const (orderedHermitianBasis hT) 1
  change ‖spectralDiagonal _ _-1‖ ≤ _
  rw [← hc]
  apply spectralDiagonal_error_le _ _ _ (sq_nonneg delta)
  intro i
  simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    using (leakage_root_scalar_bounds delta (orderedHermitianValues hT i) hd0 hd).2.2

theorem leakageRepair_frobenius_stability (E T : Operator 2) (hE : E.IsHermitian)
    (hT : T.IsHermitian) (delta : ℝ)
    (hlo : ∀ i, 0 ≤ orderedHermitianValues hE i)
    (hhi : ∀ i, orderedHermitianValues hE i ≤ delta^2) :
    spectralFrobenius (leakageRepair delta T hT-E) ≤ spectralFrobenius (T-E) := by
  have hs := hermitian_spectral_function_frobenius_stability (Fin 2) T E hT hE
    (fun x => (leakageClip delta x : ℂ)) 1 (by norm_num) (fun i j => by
      simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul] using
        leakageClip_lipschitz delta (orderedHermitianValues hT i) (orderedHermitianValues hE j))
  change spectralFrobenius (leakageRepair delta T hT-leakageRepair delta E hE) ≤ _ at hs
  simpa only [leakageRepair_eq_self E hE delta hlo hhi, one_mul] using hs

theorem leakageRoot_operator_stability (E T : Operator 2) (hE : E.IsHermitian)
    (hT : T.IsHermitian) (delta : ℝ) (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64) :
    ‖leakageRoot delta T hT-leakageRoot delta E hE‖ ≤
      (1/(2*Real.sqrt (1-delta^2)))*spectralFrobenius (T-E) := by
  apply (spectral_operator_norm_le_frobenius _).trans
  exact hermitian_spectral_function_frobenius_stability (Fin 2) T E hT hE
    (fun x => (Real.sqrt (1-leakageClip delta x) : ℂ)) (1/(2*Real.sqrt (1-delta^2)))
    (by positivity) (fun i j => by
      simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
        leakage_root_scalar_lipschitz delta (orderedHermitianValues hT i)
          (orderedHermitianValues hE j) hd0 hd)

/-- All nine frozen guarantees come from total spectral functions of the noisy
matrix. The true leakage spectrum is supplied separately by original calibration. -/
theorem leakage_repair_sqrt_stability
    (E T : Operator 2) (hE : E.IsHermitian) (hT : T.IsHermitian)
    (delta : ℝ) (hd0 : 0 ≤ delta) (hd : delta ≤ 1/64)
    (hlo : ∀ i, 0 ≤ orderedHermitianValues hE i)
    (hhi : ∀ i, orderedHermitianValues hE i ≤ delta^2) :
    leakageRepair delta E hE = E ∧
    (leakageRepair delta T hT).PosSemidef ∧
    (((delta^2 : ℝ) : ℂ) • (1 : Operator 2)-leakageRepair delta T hT).PosSemidef ∧
    (leakageRoot delta T hT).PosSemidef ∧
    leakageRoot delta T hT * leakageRoot delta T hT = 1-leakageRepair delta T hT ∧
    IsUnit (leakageRoot delta T hT) ∧
    ‖leakageRoot delta T hT-1‖ ≤ delta^2 ∧
    spectralFrobenius (leakageRepair delta T hT-E) ≤ spectralFrobenius (T-E) ∧
    ‖leakageRoot delta T hT-leakageRoot delta E hE‖ ≤
      (1/(2*Real.sqrt (1-delta^2)))*spectralFrobenius (T-E) :=
  ⟨leakageRepair_eq_self E hE delta hlo hhi, leakageRepair_posSemidef T hT delta,
    leakageRepair_upper_posSemidef T hT delta, leakageRoot_posSemidef T hT delta,
    leakageRoot_mul_self T hT delta hd0 hd, leakageRoot_isUnit T hT delta hd0 hd,
    leakageRoot_near_one T hT delta hd0 hd, leakageRepair_frobenius_stability E T hE hT delta hlo hhi,
    leakageRoot_operator_stability E T hE hT delta hd0 hd⟩

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
