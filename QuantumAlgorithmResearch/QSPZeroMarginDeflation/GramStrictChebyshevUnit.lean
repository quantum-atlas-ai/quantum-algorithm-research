module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramStrictChebyshevOptimal
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralDegreeBound
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false

/-! At unit promised margin the original input is identically zero. Its
original zero-floor normalized profile is constant even at the totalized origin. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

/-- G528: no finite-radius obstruction when delta=1; no division by 1-delta. -/
theorem gram_strict_cheb_unit_margin (d : ℕ) (p : Fin (d+1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1-(1:ℝ)) :
    (∀ i : Fin (d+1), p i=0) ∧
    (∀ ζ : ℂ, gramCauchyAnnulusProfile p 0 ζ = (1/2:ℂ)) ∧
    AnalyticOnNhd ℂ (fun ζ => Complex.log (gramCauchyAnnulusProfile p 0 ζ)) Set.univ := by
  have hp : ∀ i : Fin (d+1), p i=0 := by
    intro i
    by_contra hi
    have hn : 0<‖p i‖ := norm_pos_iff.mpr hi
    have hc := general_floor_input_coefficient_bound_of_bound d p (‖p i‖/2) (by positivity)
      (fun z hz => (hP z hz).trans (by linarith)) i
    linarith
  have he : p = fun _ => 0 := funext hp
  have hscale : generalFloorScale p = 2 := by rw [he]; simp [generalFloorScale]
  have hprofile : generalFloorProfile p 0 = fun i => if i.val=0 then (1/2:ℂ) else 0 := by
    funext i
    rw [generalFloorProfile,hscale,he]
    simp [gramOuter,genTrace]
    split_ifs <;> norm_num
  have hv : ∀ ζ : ℂ, gramCauchyAnnulusProfile p 0 ζ = (1/2:ℂ) := by
    intro ζ
    unfold gramCauchyAnnulusProfile
    rw [hprofile,complex_laurent_dc]
  refine ⟨hp,hv,?_⟩
  have hf : (fun ζ => Complex.log (gramCauchyAnnulusProfile p 0 ζ)) = fun _ : ℂ => Complex.log (1/2:ℂ) := by
    funext ζ
    rw [hv]
  rw [hf]
  exact analyticOnNhd_const

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
