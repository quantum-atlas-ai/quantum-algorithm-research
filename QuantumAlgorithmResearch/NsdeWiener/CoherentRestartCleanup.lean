module

public import QuantumAlgorithmResearch.NsdeWiener.CoherentPathOutputError
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

import Mathlib.Data.Fintype.BigOperators

/-!

# Joint path and history errors after coherent uncomputation

The inverse numerical solver removes the computed history without increasing
the weighted error of the separately prepared physical register.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- Inverting a conditional solver transfers the joint path and record
error budget to the cleaned state. The orthogonality premise is the
direct-sum identity for the numerical result register before inversion. -/
public theorem coherent_restart_cleanup_squared_error_le
    {Z H E V : Type*} [Fintype Z] [Fintype H] [DecidableEq (Z × H)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    (p : Z → ℝ) (q : Z → H → ℝ) (run : Z → E ≃ₗᵢ[ℝ] E)
    (decorated clean : Z → E) (estimate target : Z → H → V)
    (good : Finset (Z × H)) (eta delta : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hq : ∀ z h, 0 ≤ q z h)
    (hpMass : ∑ z, p z = 1) (hqMass : ∀ z, ∑ h, q z h = 1)
    (hEstimate : ∀ z h, ‖estimate z h‖ ≤ 1)
    (hTarget : ∀ z h, ‖target z h‖ ≤ 1)
    (hGood : ∀ i ∈ good, ‖estimate i.1 i.2 - target i.1 i.2‖ ≤ eta)
    (hBad : (∑ i : Z × H, if i ∈ good then 0 else p i.1 * q i.1 i.2) ≤ delta)
    (hOrth : ∀ z, ‖decorated z - run z (clean z)‖ ^ 2 =
      ∑ h, q z h * ‖estimate z h - target z h‖ ^ 2) :
    (∑ z, p z * ‖(run z).symm (decorated z) - clean z‖ ^ 2) ≤ eta ^ 2 + 4 * delta := by
  let w (i : Z × H) := p i.1 * q i.1 i.2
  have hw (i : Z × H) : 0 ≤ w i := mul_nonneg (hp i.1) (hq i.1 i.2)
  have hwMass : ∑ i, w i = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w, ← Finset.mul_sum, hqMass, mul_one, hpMass]
  have hWeighted := coherent_path_squared_error_le w good
    (fun i => estimate i.1 i.2) (fun i => target i.1 i.2) eta delta hw hwMass
    (fun i => hEstimate i.1 i.2) (fun i => hTarget i.1 i.2) hGood hBad
  have hInvert (z : Z) :
      ‖(run z).symm (decorated z) - clean z‖ ^ 2 =
        ∑ h, q z h * ‖estimate z h - target z h‖ ^ 2 := by
    have hNorm : ‖(run z).symm (decorated z) - clean z‖ =
        ‖decorated z - run z (clean z)‖ := by
      calc
        _ = ‖run z ((run z).symm (decorated z) - clean z)‖ := ((run z).norm_map _).symm
        _ = _ := by rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
    rw [hNorm, hOrth z]
  calc
    _ = ∑ z, p z * ∑ h, q z h * ‖estimate z h - target z h‖ ^ 2 := by
      simp only [hInvert]
    _ = ∑ i : Z × H, w i * ‖estimate i.1 i.2 - target i.1 i.2‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      simp only [Finset.mul_sum, w, mul_assoc]
    _ ≤ _ := hWeighted

end QuantumAlgorithmResearch.NsdeWiener
