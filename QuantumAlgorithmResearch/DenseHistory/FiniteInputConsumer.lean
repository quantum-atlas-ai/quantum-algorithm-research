import QuantumAlgorithmResearch.DenseHistory.InputClockParameters
set_option backward.isDefEq.respectTransparency false
/-! The original physical integral is transported to one common finite-input
clock. Only the original Hamiltonian has the observable Bohr-gap promise. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Matrix Set
open scoped BigOperators Interval Matrix.Norms.L2Operator ComplexOrder

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

namespace Clock

theorem coreWindow_cast (T ε Δ α : ℚ) :
    (coreWindow T ε Δ:ℝ) = (4*(clockParameters T ε Δ α).m:ℝ)/(Δ:ℝ) := by
  simp only [coreWindow, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
  rfl

theorem coreScale_eq (T ε Δ α : ℚ) :
    coreScale T ε Δ = rationalNormalizer (clockParameters T ε Δ α).m
      (clockParameters T ε Δ α).d := rfl

end Clock

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A rounded normalization controls the exact Hamiltonian only after adding its error. -/
theorem common_normalization (K L : Matrix I I ℂ) (α κ : ℝ)
    (hα : ‖L‖ ≤ α) (hκ : ‖K-L‖ ≤ κ) : ‖K‖ ≤ α+κ := by
  calc
    _ ≤ ‖K-L‖+‖L‖ := by simpa only [sub_add_cancel] using norm_add_le (K-L) L
    _ ≤ κ+α := add_le_add hκ hα
    _ = _ := add_comm _ _

/-- The supplied state is a genuine density matrix; no preparation or readout circuit is inferred. -/
theorem hamiltonian_finite_input_clock_budget
    (H K L : Matrix I I ℂ) (hH : H.IsHermitian) (hK : K.IsHermitian) (hL : L.IsHermitian)
    (O P ρ σ : Matrix I I ℂ) (hO1 : ‖O‖ ≤ 1)
    (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1)
    (hσ : σ.PosSemidef) (htσ : Matrix.trace σ = 1)
    (T ε Δ αhat : ℚ) (hT : 0 ≤ T) (hε : 0 < ε) (hΔ : 0 < Δ)
    (hαhat : ‖L‖ ≤ (αhat:ℝ))
    (hκH : ‖K-L‖ ≤ (Clock.hamiltonianTolerance T ε Δ:ℝ))
    (hκO : ‖O-P‖ ≤ (Clock.readoutTolerance T ε Δ:ℝ))
    (hκρ : Matrix.traceNorm (ρ-σ) ≤ (Clock.readoutTolerance T ε Δ:ℝ))
    (ζ : ℝ) (hζ : 0 ≤ ζ) (hgap : ObservableBohrGap H hH O Δ)
    (hloc : ∀ t, |t| ≤ (T:ℝ)+(Clock.coreWindow T ε Δ:ℝ) →
      ‖(hamiltonianDynamics H hH).flow t O-(hamiltonianDynamics K hK).flow t O‖ ≤ ζ) :
    let α := αhat+Clock.hamiltonianTolerance T ε Δ
    let p := Clock.clockParameters T ε Δ α
    let S : ℝ := Clock.coreWindow T ε Δ
    |(∫ t in (0:ℝ)..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics L hL) (2^p.bits) p.m p.d
        (Clock.rationalNormalizer p.m p.d) T S P*σ)).re| ≤
      (ε:ℝ)/4+((T:ℝ)+2*S)*ζ := by
  let α := αhat+Clock.hamiltonianTolerance T ε Δ
  let p := Clock.clockParameters T ε Δ α
  let S : ℝ := Clock.coreWindow T ε Δ
  let g : ℝ := Clock.coreScale T ε Δ
  have hs := Clock.clockParameters_spec T ε Δ α hT hε hΔ
  have hS : 0 ≤ S := (Rat.cast_nonneg (K := ℝ)).mpr (Clock.coreWindow_pos T ε Δ hT hε hΔ).le
  have hg : 0 ≤ g := (Rat.cast_nonneg (K := ℝ)).mpr (Clock.coreScale_pos T ε Δ hT hε hΔ).le
  have hT' : (0:ℝ) ≤ T := (Rat.cast_nonneg (K := ℝ)).mpr hT
  have hε' : (0:ℝ) < ε := (Rat.cast_pos (K := ℝ)).mpr hε
  have hκ := Clock.inputTolerances_pos T ε Δ hT hε hΔ
  have hκH0 : (0:ℝ) ≤ Clock.hamiltonianTolerance T ε Δ := (Rat.cast_nonneg (K := ℝ)).mpr hκ.1.le
  have hκO0 : (0:ℝ) ≤ Clock.readoutTolerance T ε Δ := (Rat.cast_nonneg (K := ℝ)).mpr hκ.2.le
  have hα : ‖K‖ ≤ (α:ℝ) := by
    simpa only [α, Rat.cast_add] using common_normalization K L αhat
      (Clock.hamiltonianTolerance T ε Δ) hαhat hκH
  have hb := hamiltonian_generated_clock_budget H K hH hK O ρ hρ htρ T ε Δ α
    hT hε hΔ hα ζ hζ hgap (by simpa only [← Clock.coreWindow_cast T ε Δ α] using hloc)
  simp only [← Clock.coreWindow_cast T ε Δ α] at hb
  have hi := polynomialClock_input_error K L O P ρ σ hK hL hσ htσ
    (2^p.bits) p.m p.d hs.2.2.1 hs.2.1 g T S
    (Clock.hamiltonianTolerance T ε Δ) (Clock.readoutTolerance T ε Δ)
    (Clock.readoutTolerance T ε Δ) hg hT' hS hκH hκO hκρ
  have hbudget := congrArg (fun x : ℚ => (x:ℝ)) (Clock.inputTolerances_budget T ε Δ hT hε hΔ)
  push_cast at hbudget
  have hi' :
      |(Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK) (2^p.bits) p.m p.d g T S O*ρ)).re-
        (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics L hL) (2^p.bits) p.m p.d g T S P*σ)).re| ≤
        (ε:ℝ)/16 := by
    apply hi.trans
    calc
      _ ≤ 4*g*S*((T:ℝ)+S)*(Clock.hamiltonianTolerance T ε Δ:ℝ)+
          g*((T:ℝ)+2*S)*(Clock.readoutTolerance T ε Δ:ℝ)+
          g*((T:ℝ)+2*S)*(Clock.readoutTolerance T ε Δ:ℝ) := by
        simpa only [mul_one] using (show
          4*g*S*((T:ℝ)+S)*(Clock.hamiltonianTolerance T ε Δ:ℝ)*‖O‖+
            g*((T:ℝ)+2*S)*(Clock.readoutTolerance T ε Δ:ℝ)+
            g*((T:ℝ)+2*S)*‖O‖*(Clock.readoutTolerance T ε Δ:ℝ) ≤
          4*g*S*((T:ℝ)+S)*(Clock.hamiltonianTolerance T ε Δ:ℝ)*1+
            g*((T:ℝ)+2*S)*(Clock.readoutTolerance T ε Δ:ℝ)+
            g*((T:ℝ)+2*S)*1*(Clock.readoutTolerance T ε Δ:ℝ) by gcongr)
      _ = _ := hbudget
  have htriangle := abs_sub_le
    (∫ t in (0:ℝ)..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t O*ρ)).re)
    (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics K hK) (2^p.bits) p.m p.d g T S O*ρ)).re
    (Matrix.trace (Clock.polynomialClock (hamiltonianDynamics L hL) (2^p.bits) p.m p.d g T S P*σ)).re
  have hcore : g = (Clock.rationalNormalizer p.m p.d:ℝ) := rfl
  rw [hcore] at hi' htriangle
  dsimp only at hb ⊢
  change _ ≤ 3*(ε:ℝ)/16*‖O‖+((T:ℝ)+2*S)*ζ at hb
  have ho := mul_le_mul_of_nonneg_left hO1 (show 0 ≤ 3*(ε:ℝ)/16 by positivity)
  linarith

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
