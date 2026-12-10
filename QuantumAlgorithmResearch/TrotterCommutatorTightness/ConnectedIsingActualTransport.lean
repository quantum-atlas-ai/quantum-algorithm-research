import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingRelativeTransport
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingRealWordBounds
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Quantitative all-r transport for the actual original relative real word. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix Qatlib
open scoped BigOperators Matrix.Norms.L2Operator

theorem actual_ising_all_r_transport (n : ℕ) (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    ‖relativeRealWord n 1 t r-1-(t^5/(r : ℝ)^4) • isingFifthCoefficient n‖ ≤
      1420*|t|^6/(r : ℝ)^4 := by
  let H := fieldMatrix n+bondMatrix n
  let xs := realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1
  let h := t/(r : ℝ)
  let f := realParticleComplexification n
  let W := f (realExpProduct xs h)
  let U := f (NormedSpace.exp (h • H))
  let J := f (NormedSpace.exp ((-t) • H))
  let C := f (isingFifthCoefficient n)
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hstep : |h| ≤ 1/60000 := by
    dsimp [h]
    rw [abs_div,abs_of_pos hrR]
    exact (div_le_self (abs_nonneg t) hr1).trans ht
  have htotal : (r : ℝ)*|h| = |t| := by
    dsimp [h]
    rw [abs_div,abs_of_pos hrR,mul_div_cancel₀ _ hrR.ne']
  have hH : IsSkew H := isSkew_add (fieldMatrix_skew n) (bondMatrix_skew n)
  have hxs : ∀ K ∈ xs, IsSkew K := by
    apply realSuzukiGenerators_skew
    intro K hK
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hK
    rcases hK with rfl | rfl
    · exact fieldMatrix_skew n
    · exact bondMatrix_skew n
  have hW : ‖W‖ ≤ 1 := by
    rw [realParticleComplexification_norm]
    exact realExpProduct_norm_le_one xs h hxs
  have hU : ‖U‖ ≤ 1 := by
    rw [realParticleComplexification_norm]
    exact real_exp_norm_le_one H h hH
  have hJ : ‖J‖ ≤ 1 := by
    rw [realParticleComplexification_norm]
    exact real_exp_norm_le_one H (-t) hH
  have hJU : J*U^r=1 := by
    change f (NormedSpace.exp ((-t) • H))*f (NormedSpace.exp (h • H))^r=1
    rw [realParticleComplexification_exp,realParticleComplexification_exp,map_smul,map_smul]
    rw [pf_segment_ideal_pow (f H) t r hr]
    change NormedSpace.exp ((-t) • f H)*NormedSpace.exp (t • f H)=1
    rw [neg_smul]
    have he := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
      (Commute.refl (t • f H)).neg_left
      (by simp [NormedSpace.expSeries_radius_eq_top])
      (by simp [NormedSpace.expSeries_radius_eq_top])
    simpa only [neg_add_cancel,NormedSpace.exp_zero] using he.symm
  have hC : ‖C‖ ≤ 9/2 := by
    rw [realParticleComplexification_norm]
    exact isingFifthCoefficient_norm_le_nine_halves n
  have hrem : ‖W-U-h^5 • C‖ ≤ 1400*|h|^6 := by
    have he := actual_ising_sixth_remainder n h hstep
    rw [←realParticleComplexification_norm] at he
    simpa only [map_sub,map_smul] using he
  have hfsub (X : SingleParticle n) : ‖f X-1‖ = ‖X-1‖ := by
    have he : f (X-1)=f X-1 := by simp
    rw [←he,realParticleComplexification_norm]
  have hinc : ‖W-1‖+‖U-1‖ ≤ 14*|h| := by
    rw [hfsub,hfsub]
    exact actual_ising_step_increment n h hstep
  have hJinc : ‖J-1‖ ≤ (40/9 : ℝ)*(r : ℝ)*|h| := by
    rw [hfsub]
    have he := actual_ising_inverse_increment n t ht
    calc
      _ ≤ (40/9 : ℝ)*|t| := he
      _ = _ := by rw [mul_assoc,htotal]
  have he := relative_power_sixth_small W U J C h r hr hW hU hJ hJU hC hrem hinc hJinc
  have hscale : (r : ℝ)*h^5=t^5/(r : ℝ)^4 := by
    dsimp [h]
    field_simp
  have hscale6 : (r : ℝ)^2*|h|^6=|t|^6/(r : ℝ)^4 := by
    dsimp [h]
    rw [abs_div,abs_of_pos hrR,div_pow]
    field_simp
  rw [hscale] at he
  rw [relativeRealWord_eq_grouped]
  change ‖NormedSpace.exp ((-t) • H)*realExpProduct xs h^r-1-
    (t^5/(r : ℝ)^4) • isingFifthCoefficient n‖ ≤ _
  rw [←realParticleComplexification_norm]
  simp only [map_sub,map_mul,map_pow,map_smul,map_one]
  calc
    _ ≤ 1420*(r : ℝ)^2*|h|^6 := he
    _ = 1420*((r : ℝ)^2*|h|^6) := by ring
    _ = _ := by rw [hscale6]; ring

#print axioms actual_ising_all_r_transport
end TrotterConnectedIsingResearch
