import QuantumAlgorithmResearch.CouplingWarmStart.FactoryPrecision
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Log
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-! Finite integer schedules for the actual rational-fugacity source.
The real exponential is used only in the proof, never by the scheduler. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

/-- Least nonnegative binary exponent covering a rational ratio. The natural
ceil division and natural ceil logarithm are both executable integer programs. -/
def controllerCeilLog2Ratio (a b : ℕ) : ℕ := Nat.clog 2 (a ⌈/⌉ b)

/-- This characterizes the returned integer uniquely, including exact powers
of two and ratios at most one. -/
theorem controllerCeilLog2Ratio_le_iff (a b k : ℕ) (hb : 0 < b) :
    controllerCeilLog2Ratio a b ≤ k ↔ a ≤ b * 2^k := by
  rw [controllerCeilLog2Ratio, Nat.clog_le_iff_le_pow (by decide),
    ceilDiv_le_iff_le_mul hb]

/-- Signed-free version of v-(Δ-1)u; at Δ=0 its value is u+v. -/
def hcIntegerSlack (Δ u v : ℕ) : ℕ := u+v-Δ*u

/-- The integer block length used by both stages. -/
def hcIntegerBlock (n Δ u v : ℕ) : ℕ := (n*(u+v)) ⌈/⌉ hcIntegerSlack Δ u v

/-- The controller's actual number of updates in each stage. -/
def hcIntegerStages (n Δ u v epsNum epsDen : ℕ) : ℕ :=
  hcIntegerBlock n Δ u v * controllerCeilLog2Ratio (4*n*epsDen) epsNum

/-- Precision chosen by integer arithmetic for the actual number of calls. -/
def hcIntegerPrecision (n Δ u v epsNum epsDen : ℕ) : ℕ :=
  max 3 (controllerCeilLog2Ratio (32*hcIntegerStages n Δ u v epsNum epsDen*epsDen) epsNum)

private theorem integer_exp_block (a : ℝ) (ha : 1 ≤ a) (ell : ℕ) :
    Real.exp (-a * (ell : ℝ)) ≤ (1/2 : ℝ)^ell := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have he' : Real.exp (-a) ≤ (1/2 : ℝ) := by
    calc
      _ ≤ Real.exp (-(1 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
      _ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) he
  rw [mul_comm (-a), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he' ell

/-- The original low-fugacity contraction rate, with the exact integer slack. -/
theorem hcIntegerSlack_rate (n Δ u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hslack : Δ*u < u+v) :
    (1-(Δ : ℝ)*hcFugacityProbability ((u : ℝ)/v))/(n : ℝ) =
      (hcIntegerSlack Δ u v : ℝ) / ((n : ℝ)*((u+v : ℕ) : ℝ)) := by
  rw [hcFugacityProbability_nat_ratio u v hu hv]
  have hs : ((u+v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : u+v ≠ 0)
  rw [hcIntegerSlack, Nat.cast_sub hslack.le, Nat.cast_mul]
  field_simp

/-- No tail certificate is an input: the literal integer schedule attains the
original graph-source exponential tail. -/
theorem hcIntegerStages_tail (n Δ u v epsNum epsDen : ℕ)
    (hn : 0 < n) (hu : 0 < u) (hv : 0 < v)
    (hslack : Δ*u < u+v) (hnum : 0 < epsNum) (hden : 0 < epsDen) :
    (n : ℝ)*Real.exp
      (-((1-(Δ : ℝ)*hcFugacityProbability ((u : ℝ)/v))/(n : ℝ))*
        (hcIntegerStages n Δ u v epsNum epsDen : ℝ)) ≤
      ((epsNum : ℝ)/epsDen)/4 := by
  have hν : 0 < hcIntegerSlack Δ u v := Nat.sub_pos_of_lt hslack
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdR : (0 : ℝ) < epsDen := by exact_mod_cast hden
  have hsR : (0 : ℝ) < ((u+v : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < u+v)
  have hb : n*(u+v) ≤ hcIntegerSlack Δ u v * hcIntegerBlock n Δ u v :=
    (ceilDiv_le_iff_le_mul hν).mp le_rfl
  have hbR : (n : ℝ)*((u+v : ℕ) : ℝ) ≤
      (hcIntegerSlack Δ u v : ℝ)*(hcIntegerBlock n Δ u v : ℝ) := by exact_mod_cast hb
  have hab : 1 ≤ (hcIntegerSlack Δ u v : ℝ)/((n : ℝ)*((u+v : ℕ) : ℝ))*
      (hcIntegerBlock n Δ u v : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hnR hsR)]
    simpa using hbR
  let ell := controllerCeilLog2Ratio (4*n*epsDen) epsNum
  have hl : 4*n*epsDen ≤ epsNum*2^ell :=
    (controllerCeilLog2Ratio_le_iff _ _ _ hnum).mp le_rfl
  have hlR : 4*(n : ℝ)*(epsDen : ℝ) ≤ (epsNum : ℝ)*(2 : ℝ)^ell := by exact_mod_cast hl
  have htail : (n : ℝ)*(1/2 : ℝ)^ell ≤ ((epsNum : ℝ)/epsDen)/4 := by
    rw [div_div, _root_.one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hcIntegerSlack_rate n Δ u v hu hv hslack]
  change (n : ℝ)*Real.exp (-_ * ((hcIntegerBlock n Δ u v * ell : ℕ) : ℝ)) ≤ _
  rw [Nat.cast_mul]
  have he := integer_exp_block
    ((hcIntegerSlack Δ u v : ℝ)/((n : ℝ)*((u+v : ℕ) : ℝ)) *
      (hcIntegerBlock n Δ u v : ℝ)) hab ell
  calc
    _ = (n : ℝ)*Real.exp
        (-((hcIntegerSlack Δ u v : ℝ)/((n : ℝ)*((u+v : ℕ) : ℝ))*
          (hcIntegerBlock n Δ u v : ℝ))*(ell : ℝ)) := by congr 2; ring
    _ ≤ (n : ℝ)*(1/2 : ℝ)^ell := mul_le_mul_of_nonneg_left he hnR.le
    _ ≤ _ := htail

/-- The precision is at least three and pays for the proved 2/M source error
at the actual integer number of quantum calls. -/
theorem hcIntegerPrecision_error (n Δ u v epsNum epsDen : ℕ)
    (hnum : 0 < epsNum) (hden : 0 < epsDen) :
    3 ≤ hcIntegerPrecision n Δ u v epsNum epsDen ∧
    (hcIntegerStages n Δ u v epsNum epsDen : ℝ) *
      (2 / (2 ^ hcIntegerPrecision n Δ u v epsNum epsDen : ℝ)) ≤
        ((epsNum : ℝ)/epsDen)/16 := by
  constructor
  · exact le_max_left _ _
  · have hb : 32*hcIntegerStages n Δ u v epsNum epsDen*epsDen ≤
        epsNum*2^hcIntegerPrecision n Δ u v epsNum epsDen :=
      (controllerCeilLog2Ratio_le_iff _ _ _ hnum).mp (le_max_right _ _)
    have hbR : 32*(hcIntegerStages n Δ u v epsNum epsDen : ℝ)*epsDen ≤
        (epsNum : ℝ)*2^hcIntegerPrecision n Δ u v epsNum epsDen := by exact_mod_cast hb
    have hdR : (0 : ℝ) < epsDen := by exact_mod_cast hden
    rw [div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- Actual paid preheat and the original quantum source, both at the finite
integer stage length. No mixing or exponential-tail conclusion is assumed. -/
theorem hc_paid_preheat_integer_budget {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ w, G.degree w ≤ Δ)
    (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (hslack : Δ*u < u+v)
    (hnum : 0 < epsNum) (hden : 0 < epsDen) (x : Fin N) :
    let lam := (u : ℝ)/v
    let k := hcIntegerStages n Δ u v epsNum epsDen
    Matrix.traceNorm
      (couplingIterate (hcGibbsCode G e lam) (hcCoupling G e (hcFugacityProbability lam)) k
        (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun (fun _ => hcMarginal G e (hcFugacityProbability lam))
          (classicalPointMass x) k)) - qsampleMatrix (hcGibbsCode G e lam))/2 ≤
      ((epsNum : ℝ)/epsDen)/2 := by
  have hlam : 0 < (u : ℝ)/v := div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)
  have hb := hc_paid_preheat_exp G e ((u : ℝ)/v) hlam Δ hdeg hn x
    (hcIntegerStages n Δ u v epsNum epsDen) (hcIntegerStages n Δ u v epsNum epsDen)
  have ht := hcIntegerStages_tail n Δ u v epsNum epsDen hn hu hv hslack hnum hden
  dsimp only
  linarith

/-- The same integer ideal guarantee on the actual n-bit register, initialized
by the paid classical preheat from the empty legal configuration. -/
theorem hcPhysical_preheat_integer_budget {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ w, G.degree w ≤ Δ)
    (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (hslack : Δ*u < u+v)
    (hnum : 0 < epsNum) (hden : 0 < epsDen) :
    let lam := (u : ℝ)/v
    let hlam : 0 < lam := div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)
    let k := hcIntegerStages n Δ u v epsNum epsDen
    Matrix.traceNorm
      ((hcFullRun (fun _ => hcPhysicalChannel G lam hlam hn) k).map
        (hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun
          (fun _ => hcMarginal G e (hcFugacityProbability lam))
          (classicalPointMass (e.symm (hcEmpty G))) k))) -
        outerProduct (hcRegisterQsample G lam))/2 ≤ ((epsNum : ℝ)/epsDen)/2 := by
  dsimp only
  rw [← hcEmbed_qsample G e _, hcPhysicalRun_source, hcEmbed_halfTrace]
  exact hc_paid_preheat_integer_budget G e Δ u v epsNum epsDen hdeg hn hu hv hslack hnum hden _

/-- Original physical target with the actual integer factory and integer
precision. Loading error is paid explicitly; finite classical coins/selectors,
native measurement interpretation and total resources remain separate bridges. -/
theorem hcPhysicalFactory_integer_budget {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ w, G.degree w ≤ Δ)
    (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (hslack : Δ*u < u+v)
    (hnum : 0 < epsNum) (hden : 0 < epsDen)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ = 1)
    (ηload : ℝ)
    (hload : Matrix.traceNorm (ρ - hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun
      (fun _ => hcMarginal G e (hcFugacityProbability ((u : ℝ)/v)))
      (classicalPointMass (e.symm (hcEmpty G)))
      (hcIntegerStages n Δ u v epsNum epsDen))))/2 ≤ ηload) :
    let k := hcIntegerStages n Δ u v epsNum epsDen
    let h := hcIntegerPrecision n Δ u v epsNum epsDen
    Matrix.traceNorm
      ((hcFullRun (fun _ => hcFactoryChannel G hn h (factoryRationalThresholds u (u+v) h)
        (4*h)) k).map ρ - outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤
      9*((epsNum : ℝ)/epsDen)/16 + ηload := by
  let lam := (u : ℝ)/v
  have hlam : 0 < lam := div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)
  let k := hcIntegerStages n Δ u v epsNum epsDen
  let h := hcIntegerPrecision n Δ u v epsNum epsDen
  let μ := classicalRun (fun _ => hcMarginal G e (hcFugacityProbability lam))
    (classicalPointMass (e.symm (hcEmpty G))) k
  have hp := classicalPointMass_probability (e.symm (hcEmpty G))
  have hμ := classicalRun_probability _ (fun _ => grandMarginal_column_stochastic (hcSeedProbability (hcFugacityProbability lam))
    (hcEncodedUpdate G e) (hcSeedProbability_nonneg _ (hcFugacityProbability_pos lam hlam).le
      (hcFugacityProbability_lt_one lam hlam).le) (hcSeedProbability_sum _ hn)) _ hp.1 hp.2 k
  have hμD := Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal_density μ hμ.1 hμ.2
  have hσ : (hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal μ)).PosSemidef :=
    hμD.1.mul_mul_conjTranspose_same (hcCodeJ G e)
  have hprec := hcIntegerPrecision_error n Δ u v epsNum epsDen hnum hden
  have hb := hcFullRun_loaded_error (hcPhysicalChannel G lam hlam hn)
    (fun _ => hcFactoryChannel G hn h (factoryRationalThresholds u (u+v) h) (4*h))
    (2/(2^h : ℝ)) ηload (((epsNum : ℝ)/epsDen)/2) k ρ
    (hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal μ)) (outerProduct (hcRegisterQsample G lam))
    hρ htρ hσ hload (by
      intro j hj X hX htX
      simpa only [hcFullRun_succ_apply, hcFullRun_zero_apply, Nat.cast_one, one_mul] using
        hcRationalFactoryRun_fugacity_error G hn u v h hu hv hprec.1 1 X hX htX)
    (hcPhysical_preheat_integer_budget G e Δ u v epsNum epsDen hdeg hn hu hv hslack hnum hden)
  dsimp only
  change Matrix.traceNorm (_ - _)/2 ≤ _ at hb
  linarith only [hb, hprec.2]

end QuantumAlgorithmResearch.CouplingWarmStart
