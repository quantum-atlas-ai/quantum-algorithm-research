import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassCoordinateData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicReducedBridge
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicTensor
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore

/-! Explicit inverse between the original reduced nodal synthesis and complete
mass-Fourier coefficient coordinates. The analysis map is a contraction. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem mc_weight_mass_sqrts (M : ℕ) [NeZero M] (i : Fin M × Fin M) :
    q1MassCoordinateWeight2D M i =
      (M:ℝ)*Real.sqrt (q1PeriodicMassSymbol M i.1)*
        Real.sqrt (q1PeriodicMassSymbol M i.2) := by
  have hM : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  have ha : 0≤2+q1PeriodicCos M i.1 := by
    have h := Real.neg_one_le_cos (q1PeriodicAngle M i.1)
    change -1≤q1PeriodicCos M i.1 at h
    linarith
  have hb : 0≤2+q1PeriodicCos M i.2 := by
    have h := Real.neg_one_le_cos (q1PeriodicAngle M i.2)
    change -1≤q1PeriodicCos M i.2 at h
    linarith
  have hp := mul_nonneg ha hb
  have hm₁ := q1_periodic_mass_symbol_pos M i.1
  have hm₂ := q1_periodic_mass_symbol_pos M i.2
  have hq : 0≤q1MassCoordinateWeight2D M i := by unfold q1MassCoordinateWeight2D; positivity
  have hr : 0≤(M:ℝ)*Real.sqrt (q1PeriodicMassSymbol M i.1)*
      Real.sqrt (q1PeriodicMassSymbol M i.2) := by positivity
  apply (sq_eq_sq₀ hq hr).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hm₁.le,Real.sq_sqrt hm₂.le]
  simp only [q1MassCoordinateWeight2D,div_pow,Real.sq_sqrt hp]
  unfold q1PeriodicMassSymbol
  field_simp

private theorem mc_weight_pos (M : ℕ) [NeZero M] (i : Fin M × Fin M) :
    0<q1MassCoordinateWeight2D M i := by
  have hM : 0<(M:ℝ) := by exact_mod_cast NeZero.pos M
  have h₁ := Real.sqrt_pos.mpr (q1_periodic_mass_symbol_pos M i.1)
  have h₂ := Real.sqrt_pos.mpr (q1_periodic_mass_symbol_pos M i.2)
  rw [mc_weight_mass_sqrts]
  positivity

private theorem mc_weight_ne (M : ℕ) [NeZero M] (i : Fin M × Fin M) :
    (q1MassCoordinateWeight2D M i:ℂ)≠0 := by
  exact_mod_cast (ne_of_gt (mc_weight_pos M i))

private theorem mc_reciprocal_weight (M : ℕ) [NeZero M] (i : Fin M × Fin M) :
    (1/(M:ℂ))*(Real.sqrt (q1PeriodicMassSymbol M i.1):ℂ)⁻¹*
      (Real.sqrt (q1PeriodicMassSymbol M i.2):ℂ)⁻¹ =
        (q1MassCoordinateWeight2D M i:ℂ)⁻¹ := by
  have h : (q1MassCoordinateWeight2D M i:ℂ) =
      (M:ℂ)*(Real.sqrt (q1PeriodicMassSymbol M i.1):ℂ)*
        (Real.sqrt (q1PeriodicMassSymbol M i.2):ℂ) := by
    exact_mod_cast mc_weight_mass_sqrts M i
  rw [h]
  simp only [_root_.mul_inv_rev,one_div]
  ring

private theorem mc_fourier_unitary (M : ℕ) [NeZero M] :
    (q1MassCoordinateFourier2D M)ᴴ*q1MassCoordinateFourier2D M=1 ∧
    q1MassCoordinateFourier2D M*(q1MassCoordinateFourier2D M)ᴴ=1 := by
  have h := q1_grid_fourier_unitary M
  constructor <;> simp only [q1MassCoordinateFourier2D,Matrix.conjTranspose_kronecker,
    ←Matrix.mul_kronecker_mul,h.1,h.2,Matrix.one_kronecker_one]

private theorem mc_original_frame (M : ℕ) [NeZero M] :
    q1PeriodicReducedFrame2D M =
      q1MassCoordinateFourier2D M *
        Matrix.diagonal (fun i => (q1MassCoordinateWeight2D M i:ℂ)⁻¹) := by
  let d : Fin M × Fin M → ℂ := fun i =>
    (Real.sqrt (q1PeriodicMassSymbol M i.1):ℂ)⁻¹*
      (Real.sqrt (q1PeriodicMassSymbol M i.2):ℂ)⁻¹
  have hD : q1PeriodicNormalizer M ⊗ₖ q1PeriodicNormalizer M=Matrix.diagonal d := by
    ext ⟨i,j⟩ ⟨r,s⟩
    unfold q1PeriodicNormalizer d
    simp only [Matrix.kroneckerMap_apply,Matrix.diagonal_apply,Prod.mk.injEq]
    by_cases hi : i=r <;> by_cases hj : j=s <;> simp [hi,hj]
  have hF : q1PeriodicFrame2D M=q1MassCoordinateFourier2D M*Matrix.diagonal d := by
    unfold q1PeriodicFrame2D q1PeriodicFrame q1MassCoordinateFourier2D
    rw [←hD,Matrix.mul_kronecker_mul]
  rw [q1PeriodicReducedFrame2D,hF,←Matrix.mul_smul]
  congr 1
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,ite_true,d]
    push_cast
    simpa only [mul_assoc] using mc_reciprocal_weight M i
  · simp [hij]

private theorem mc_diag_inverse (M : ℕ) [NeZero M] :
    Matrix.diagonal (fun i => (q1MassCoordinateWeight2D M i:ℂ))*
        Matrix.diagonal (fun i => (q1MassCoordinateWeight2D M i:ℂ)⁻¹)=1 ∧
    Matrix.diagonal (fun i => (q1MassCoordinateWeight2D M i:ℂ)⁻¹)*
        Matrix.diagonal (fun i => (q1MassCoordinateWeight2D M i:ℂ))=1 := by
  constructor <;> rw [Matrix.diagonal_mul_diagonal] <;> ext i j
  · simp only [Matrix.diagonal_apply,Matrix.one_apply,mul_inv_cancel₀ (mc_weight_ne M i)]
  · simp only [Matrix.diagonal_apply,Matrix.one_apply,inv_mul_cancel₀ (mc_weight_ne M i)]

private theorem mc_analysis_inverse (M : ℕ) [NeZero M] :
    q1MassCoordinateAnalysis2D M*q1PeriodicReducedFrame2D M=1 ∧
    q1PeriodicReducedFrame2D M*q1MassCoordinateAnalysis2D M=1 := by
  rw [q1MassCoordinateAnalysis2D,mc_original_frame]
  constructor
  · calc
      _ = Matrix.diagonal (fun i => (q1MassCoordinateWeight2D M i:ℂ))*
          ((q1MassCoordinateFourier2D M)ᴴ*q1MassCoordinateFourier2D M)*
            Matrix.diagonal (fun i => (q1MassCoordinateWeight2D M i:ℂ)⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(mc_fourier_unitary M).1,Matrix.mul_one,(mc_diag_inverse M).1]
  · calc
      _ = q1MassCoordinateFourier2D M*
          (Matrix.diagonal (fun i => (q1MassCoordinateWeight2D M i:ℂ)⁻¹)*
            Matrix.diagonal (fun i => (q1MassCoordinateWeight2D M i:ℂ)))*
              (q1MassCoordinateFourier2D M)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(mc_diag_inverse M).2,Matrix.mul_one,(mc_fourier_unitary M).2]


private theorem mc_weight_bounds (M : ℕ) (i : Fin M × Fin M) :
    (1/3:ℝ)≤q1MassCoordinateWeight2D M i ∧ q1MassCoordinateWeight2D M i≤1 := by
  have ha : 1≤2+q1PeriodicCos M i.1 ∧ 2+q1PeriodicCos M i.1≤3 := by
    have hl := Real.neg_one_le_cos (q1PeriodicAngle M i.1)
    have hh := Real.cos_le_one (q1PeriodicAngle M i.1)
    change -1≤q1PeriodicCos M i.1 at hl
    change q1PeriodicCos M i.1≤1 at hh
    constructor <;> linarith
  have hb : 1≤2+q1PeriodicCos M i.2 ∧ 2+q1PeriodicCos M i.2≤3 := by
    have hl := Real.neg_one_le_cos (q1PeriodicAngle M i.2)
    have hh := Real.cos_le_one (q1PeriodicAngle M i.2)
    change -1≤q1PeriodicCos M i.2 at hl
    change q1PeriodicCos M i.2≤1 at hh
    constructor <;> linarith
  have hlo : (1:ℝ)≤(2+q1PeriodicCos M i.1)*(2+q1PeriodicCos M i.2) := by
    simpa only [one_mul] using mul_le_mul ha.1 hb.1 (by norm_num : (0:ℝ)≤1)
      (by linarith : (0:ℝ)≤2+q1PeriodicCos M i.1)
  have hhi : (2+q1PeriodicCos M i.1)*(2+q1PeriodicCos M i.2)≤(9:ℝ) := by
    simpa only [show (3:ℝ)*3=9 by norm_num] using mul_le_mul ha.2 hb.2
      (by linarith : (0:ℝ)≤2+q1PeriodicCos M i.2) (by norm_num : (0:ℝ)≤3)
  have hslo : 1≤Real.sqrt ((2+q1PeriodicCos M i.1)*(2+q1PeriodicCos M i.2)) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlo
  have hshi : Real.sqrt ((2+q1PeriodicCos M i.1)*(2+q1PeriodicCos M i.2))≤3 := by
    calc
      _ ≤ Real.sqrt 9 := Real.sqrt_le_sqrt hhi
      _ = 3 := by norm_num
  constructor <;> unfold q1MassCoordinateWeight2D <;> linarith

private theorem mc_alias_cos (N : ℕ) [NeZero N] (e : Fin 2) (k : Fin N) :
    q1PeriodicCos (2*N) (q1AliasIndex N e k)=q1NodalSignedCos (q1AliasCos N k) e := by
  fin_cases e <;> simp [q1NodalSignedCos,q1_alias_cos_low,q1_alias_cos_high]

private theorem mc_alias_weight (N : ℕ) [NeZero N] (a : Q1AliasCoords N) :
    q1MassCoordinateWeight2D (2*N) (q1NodalAliasIndex2D N a)=
      q1MassAmplitude N a.2 a.1 := by
  change Real.sqrt ((2+q1PeriodicCos (2*N) (q1AliasIndex N a.1.1 a.2.1))*
    (2+q1PeriodicCos (2*N) (q1AliasIndex N a.1.2 a.2.2)))/3=_
  rw [mc_alias_cos,mc_alias_cos]
  rfl

private theorem mc_analysis_norm (M : ℕ) [NeZero M] :
    ‖q1MassCoordinateAnalysis2D M‖≤1 := by
  have hd : ‖Matrix.diagonal (fun i => (q1MassCoordinateWeight2D M i:ℂ))‖≤1 := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
    intro i
    rw [Complex.norm_real,Real.norm_of_nonneg (le_trans (by norm_num) (mc_weight_bounds M i).1)]
    exact (mc_weight_bounds M i).2
  have hq : ‖(q1MassCoordinateFourier2D M)ᴴ‖≤1 := isometry_norm_le (by
    change ((q1MassCoordinateFourier2D M)ᴴ)ᴴ*(q1MassCoordinateFourier2D M)ᴴ=1
    simpa only [Matrix.conjTranspose_conjTranspose] using (mc_fourier_unitary M).2)
  calc
    _ ≤ ‖Matrix.diagonal (fun i => (q1MassCoordinateWeight2D M i:ℂ))‖*
        ‖(q1MassCoordinateFourier2D M)ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1*1 := mul_le_mul hd hq (norm_nonneg _) (by norm_num)
    _ = 1 := one_mul _

private theorem mc_energy (N : ℕ) [NeZero N] :
    q1PeriodicEnergy2D (2*N)=
      (q1PeriodicReducedFrame2D (2*N))ᴴ*q1NodalNewNodeFineStiffness N*
        q1PeriodicReducedFrame2D (2*N) := by
  have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  unfold q1PeriodicReducedFrame2D q1NodalNewNodeFineStiffness
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hs : star (((1/((2*N:ℕ):ℝ)):ℝ):ℂ)=(((1/((2*N:ℕ):ℝ)):ℝ):ℂ) := by simp
  rw [hs]
  have hc : (((1/((2*N:ℕ):ℝ)):ℝ):ℂ)*
      (((2*N:ℕ):ℂ)^2)*(((1/((2*N:ℕ):ℝ)):ℝ):ℂ)=(1:ℂ) := by
    push_cast
    field_simp [hN]
  rw [←mul_assoc,hc,one_smul]
  exact (q1_periodic_tensor_stiffness (2*N)).symm

/-- The original reduced synthesis has the explicit inverse contraction T,
with unchanged complete mass-Fourier labels and original physical energy. -/
theorem q1_mass_coordinate_inverse_bridge :
  ∀ (N : ℕ) [NeZero N],
    (∀ i : Fin (2*N) × Fin (2*N),
      (1/3:ℝ) ≤ q1MassCoordinateWeight2D (2*N) i ∧
      q1MassCoordinateWeight2D (2*N) i ≤ 1) ∧
    (∀ a : Q1AliasCoords N,
      q1MassCoordinateWeight2D (2*N) (q1NodalAliasIndex2D N a) =
        q1MassAmplitude N a.2 a.1) ∧
    q1PeriodicReducedFrame2D (2*N) =
      q1MassCoordinateFourier2D (2*N) *
        Matrix.diagonal (fun i => (q1MassCoordinateWeight2D (2*N) i : ℂ)⁻¹) ∧
    q1MassCoordinateAnalysis2D (2*N)*q1PeriodicReducedFrame2D (2*N)=1 ∧
    q1PeriodicReducedFrame2D (2*N)*q1MassCoordinateAnalysis2D (2*N)=1 ∧
    ‖q1MassCoordinateAnalysis2D (2*N)‖≤1 ∧
    q1PeriodicEnergy2D (2*N) =
      (q1PeriodicReducedFrame2D (2*N))ᴴ*q1NodalNewNodeFineStiffness N*
        q1PeriodicReducedFrame2D (2*N) := by
  intro N _
  haveI : NeZero (2*N) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne N)⟩
  exact ⟨mc_weight_bounds (2*N),mc_alias_weight N,mc_original_frame (2*N),
    (mc_analysis_inverse (2*N)).1,(mc_analysis_inverse (2*N)).2,
    mc_analysis_norm (2*N),mc_energy N⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
