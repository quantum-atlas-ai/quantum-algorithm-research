import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRootSafeModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterScans
set_option backward.isDefEq.respectTransparency false
/-! The paid target word, rather than an uncharged parallel selector, feeds
all of the old retained run. No second finite producer is executed. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem strict_root_safe_target_value (u t : ℕ) :
    (strictRootSafeTargetRun u t).value=t+strictRootSafeGuard u := by
  simp only [strictRootSafeTargetRun,gaussianScanNatAdd,gaussian_scan_nat_half_value,strictRootSafeGuard]

theorem strict_root_safe_target_charge (u t : ℕ) :
    (strictRootSafeTargetRun u t).charge≤64*(u+t+4)^2 := by
  have size_le (n : ℕ) : n.size≤n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hu := size_le u
  have ht := size_le t
  have hu1 := size_le (u+1)
  have hh := size_le ((u+1)/2)
  have hr := size_le (t+(u+1)/2)
  have hh1 : (u+1)/2≤u+1 := Nat.div_le_self _ _
  dsimp only [strictRootSafeTargetRun,gaussianScanNatAdd,gaussianScanNatHalf]
  have hshift : (u+1).shiftRight 1=(u+1)/2 := gaussian_scan_nat_half_value (u+1)
  rw [hshift]
  norm_num only [show (1:ℕ).size=1 by decide]
  nlinarith only [hu,ht,hu1,hh,hr,hh1]

theorem strict_root_safe_output_eq (d u t : ℕ) (input : GaussianDyadicArray d) :
    (strictRootSafeRun d u t input).previous.output=
      (strictFiniteRetainedRun d u (t+strictRootSafeGuard u) input).output := by
  dsimp only [strictRootSafeRun]
  rw [strict_root_safe_target_value]

theorem strict_root_safe_charge_eq (d u t : ℕ) (input : GaussianDyadicArray d) :
    (strictRootSafeRun d u t input).charge=(strictRootSafeTargetRun u t).charge+
      (strictFiniteRetainedRun d u (t+strictRootSafeGuard u) input).ledger.retainedCharge := by
  dsimp only [strictRootSafeRun]
  rw [strict_root_safe_target_value]

/-- G538: complete child preservation and this target's own charge. -/
theorem strict_root_safe_plan_certificate (d u t : ℕ) (input : GaussianDyadicArray d) :
    let T := t+strictRootSafeGuard u
    let r := strictRootSafeRun d u t input
    r.target.value=T ∧ r.target.charge≤64*(u+t+4)^2 ∧
    HEq r.previous (strictFiniteRetainedRun d u T input) ∧
    r.previous.output=(strictFiniteRetainedRun d u T input).output ∧
    r.charge=r.target.charge+r.previous.ledger.retainedCharge := by
  refine ⟨strict_root_safe_target_value u t,strict_root_safe_target_charge u t,?_,strict_root_safe_output_eq d u t input,rfl⟩
  change HEq (strictFiniteRetainedRun d u (strictRootSafeTargetRun u t).value input)
    (strictFiniteRetainedRun d u (t+strictRootSafeGuard u) input)
  rw [strict_root_safe_target_value]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
