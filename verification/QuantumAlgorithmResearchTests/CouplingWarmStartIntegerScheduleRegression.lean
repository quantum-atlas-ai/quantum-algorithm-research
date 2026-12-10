import QuantumAlgorithmResearch.CouplingWarmStart.IntegerSchedule
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

open Qatlib QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

/-! Independent integer-schedule consumers. Python accepts only n>=1,
u,v>0, positive slack, and 0<epsNum/epsDen<1. The mathematical API below
extends to every positive numerator/denominator; this is not a claim that
Python accepts the extended domain. Python's bit-length implementation and
Lean's canonical ceilDiv/clog share the least-exponent specification; no
statement-by-statement Python interpreter correspondence is proved here.
Native selectors/coins, hardware interpretation and costs remain separate.
-/
namespace IndependentIntegerPhysicalAudit

/-- Strict lower boundary from the full least-exponent characterization. -/
theorem raw_ratio_exponent_minimal (a b k : ℕ) (hb : 0 < b)
    (hk : k < Nat.clog 2 (a ⌈/⌉ b)) : b * 2 ^ k < a := by
  by_contra h
  have hle : controllerCeilLog2Ratio a b ≤ k :=
    (controllerCeilLog2Ratio_le_iff a b k hb).mpr (by omega)
  change Nat.clog 2 (a ⌈/⌉ b) ≤ k at hle
  omega

example : controllerCeilLog2Ratio 8 2 = 2 := by
  norm_num [controllerCeilLog2Ratio, Nat.ceilDiv_eq_add_pred_div]
example : controllerCeilLog2Ratio 9 2 = 3 := by
  norm_num [controllerCeilLog2Ratio, Nat.ceilDiv_eq_add_pred_div]
example : Nat.clog 2 (9 / 2) = 2 := by norm_num
example : controllerCeilLog2Ratio 6 7 = 0 := by
  norm_num [controllerCeilLog2Ratio, Nat.ceilDiv_eq_add_pred_div]
example : controllerCeilLog2Ratio 7 7 = 0 := by
  norm_num [controllerCeilLog2Ratio, Nat.ceilDiv_eq_add_pred_div]
example : controllerCeilLog2Ratio 8 7 = 1 := by
  norm_num [controllerCeilLog2Ratio, Nat.ceilDiv_eq_add_pred_div]

/-- Zero degree must use u+v, unlike the incorrect saturated (Delta-1). -/
example : hcIntegerSlack 0 1 1 = 2 := by decide
example : (1 : ℕ) - (0 - 1) * 1 = 1 := by decide
example : hcIntegerStages 1 0 1 1 1 2 = 3 := by
  norm_num [hcIntegerStages, hcIntegerBlock, hcIntegerSlack,
    controllerCeilLog2Ratio, Nat.ceilDiv_eq_add_pred_div]
example : hcIntegerPrecision 1 0 1 1 1 2 = 8 := by
  norm_num [hcIntegerPrecision, hcIntegerStages, hcIntegerBlock, hcIntegerSlack,
    controllerCeilLog2Ratio, Nat.ceilDiv_eq_add_pred_div]

/-- Just inside the strict contraction boundary: nu=1, block=7, ell=3. -/
example : hcIntegerSlack 3 2 5 = 1 := by decide
example : hcIntegerStages 1 3 2 5 1 2 = 21 := by
  norm_num [hcIntegerStages, hcIntegerBlock, hcIntegerSlack,
    controllerCeilLog2Ratio, Nat.ceilDiv_eq_add_pred_div]
example : hcIntegerPrecision 1 3 2 5 1 2 = 11 := by
  norm_num [hcIntegerPrecision, hcIntegerStages, hcIntegerBlock, hcIntegerSlack,
    controllerCeilLog2Ratio, Nat.ceilDiv_eq_add_pred_div]
example : ¬ (2 * 1 < 1 + 1 : Prop) := by decide

/-- The mathematical API also permits a zero stage count at eps>=4n.
Python rejects that error-budget domain, as documented above. -/
example : hcIntegerStages 1 0 1 1 4 1 = 0 := by
  norm_num [hcIntegerStages, hcIntegerBlock, hcIntegerSlack,
    controllerCeilLog2Ratio, Nat.ceilDiv_eq_add_pred_div]

/-- Full original-target consumer with literal integer expressions, not the
old real-log budget. The only paid error input is loading against the exact
classical empty-start law at this same literal number of steps. -/
theorem raw_physical_factory_integer_budget {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ w, G.degree w ≤ Δ)
    (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (hslack : Δ*u < u+v)
    (hnum : 0 < epsNum) (hden : 0 < epsDen)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1)
    (ηload : ℝ)
    (hload : Matrix.traceNorm (ρ - hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun
      (fun _ => hcMarginal G e (hcFugacityProbability ((u : ℝ)/v)))
      (classicalPointMass (e.symm (hcEmpty G)))
      (((n*(u+v)) ⌈/⌉ (u+v-Δ*u)) * Nat.clog 2 ((4*n*epsDen) ⌈/⌉ epsNum)))))/2 ≤ ηload) :
    let k := ((n*(u+v)) ⌈/⌉ (u+v-Δ*u)) * Nat.clog 2 ((4*n*epsDen) ⌈/⌉ epsNum)
    let h := max 3 (Nat.clog 2 ((32*k*epsDen) ⌈/⌉ epsNum))
    Matrix.traceNorm
      ((hcFullRun (fun _ => hcFactoryChannel G hn h (factoryRationalThresholds u (u+v) h)
        (4*h)) k).map ρ - outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤
      9*((epsNum : ℝ)/epsDen)/16 + ηload := by
  exact hcPhysicalFactory_integer_budget G e Δ u v epsNum epsDen hdeg
    hn hu hv hslack hnum hden ρ hρ htρ ηload hload

end IndependentIntegerPhysicalAudit
