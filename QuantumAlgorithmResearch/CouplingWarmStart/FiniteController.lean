import QuantumAlgorithmResearch.CouplingWarmStart.FinitePreheat
import QuantumAlgorithmResearch.CouplingWarmStart.FiniteSelectionChannel
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-! The bounded fair-bit classical preheat and selector/factory quantum calls
consume the actual integer schedule at the original physical target. NativeGraph
and NativeReference give separate native/joint execution consumers; total host
costs and general input-family obligations remain open. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Both the environment and the vertex choice come from actual bounded
program laws; no free uniform selector or exact Bernoulli source is used. -/
noncomputable def hcFiniteQuantumChannel {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0 < n) (u v h : ℕ) : CPTPMap (Reg n) (Reg n) :=
  hcSelectedChannel G hn h (factoryEnvironment h (factoryRationalThresholds u (u+v) h) (4*h))
    (factoryEnvironment_pos ..) (factoryEnvironment_trace ..)

/-- Source-level full finite controller. The only paid loading hypothesis is
against the actually executed finite classical preheat, not its ideal law.
All selector/coin/factory quantities and the ideal tail are derived internally. -/
theorem hcFiniteController_integer_budget {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ w, G.degree w ≤ Δ)
    (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (hslack : Δ*u < u+v)
    (hnum : 0 < epsNum) (hden : 0 < epsDen)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ=1)
    (ηload : ℝ)
    (hload : Matrix.traceNorm (ρ-
      hcFinitePreparedDensity G e hn u (u+v) (hcIntegerPrecision n Δ u v epsNum epsDen)
        (hcIntegerStages n Δ u v epsNum epsDen))/2 ≤ ηload) :
    let k := hcIntegerStages n Δ u v epsNum epsDen
    let h := hcIntegerPrecision n Δ u v epsNum epsDen
    Matrix.traceNorm ((hcFullRun (fun _ => hcFiniteQuantumChannel G hn u v h) k).map ρ-
      outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤
      21*((epsNum : ℝ)/epsDen)/32+ηload := by
  let k := hcIntegerStages n Δ u v epsNum epsDen
  let h := hcIntegerPrecision n Δ u v epsNum epsDen
  let lam := (u : ℝ)/v
  have hlam : 0 < lam := div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)
  let T := hcPhysicalChannel G lam hlam hn
  let σ := hcFinitePreparedDensity G e hn u (u+v) h k
  let μ0 := classicalRun (fun _ => hcMarginal G e (hcFugacityProbability lam))
    (classicalPointMass (e.symm (hcEmpty G))) k
  let σ0 := hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal μ0)
  let Q := outerProduct (hcRegisterQsample G lam)
  have hσ := hcFinitePreparedDensity_density G e hn u (u+v) h k (by omega) (by omega)
  have hp := classicalPointMass_probability (e.symm (hcEmpty G))
  have hμ0 := classicalRun_probability _ (fun _ => grandMarginal_column_stochastic
    (hcSeedProbability (hcFugacityProbability lam)) (hcEncodedUpdate G e)
    (hcSeedProbability_nonneg _ (hcFugacityProbability_pos lam hlam).le
      (hcFugacityProbability_lt_one lam hlam).le) (hcSeedProbability_sum _ hn)) _ hp.1 hp.2 k
  have hσ0 : σ0.PosSemidef := (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal_density μ0 hμ0.1 hμ0.2).1.mul_mul_conjTranspose_same
    (hcCodeJ G e)
  have hclass : Matrix.traceNorm (σ-σ0)/2 ≤ (k : ℝ)*(2/(2^h : ℝ)) := by
    have he := hcFinitePreparedDensity_error G e hn u (u+v) h k (by omega) (by omega)
    simpa only [σ, σ0, μ0, lam, hcFugacityProbability_nat_ratio u v hu hv] using he
  have hi := hcFullRun_loaded_error T (fun _ => T) 0 ((k : ℝ)*(2/(2^h : ℝ)))
    (((epsNum : ℝ)/epsDen)/2) k σ σ0 Q hσ.1 hσ.2 hσ0 hclass
    (by intros; simp) (hcPhysical_preheat_integer_budget G e Δ u v epsNum epsDen
      hdeg hn hu hv hslack hnum hden)
  simp only [mul_zero, add_zero] at hi
  have hprec := hcIntegerPrecision_error n Δ u v epsNum epsDen hnum hden
  have hg := hcFullRun_loaded_error T (fun _ => hcFiniteQuantumChannel G hn u v h)
    (3/(2^h : ℝ)) ηload ((((epsNum : ℝ)/epsDen)/2)+(k : ℝ)*(2/(2^h : ℝ))) k
    ρ σ Q hρ htρ hσ.1 hload
    (fun _ _ X hX htX => hcSelectedFactory_error G hn u v h hu hv hprec.1 X hX htX) hi
  have hpay : (k : ℝ)*(2/(2^h : ℝ))+(k : ℝ)*(3/(2^h : ℝ)) ≤
      5*((epsNum : ℝ)/epsDen)/32 := by
    calc
      _ = (5/2 : ℝ)*((k : ℝ)*(2/(2^h : ℝ))) := by ring
      _ ≤ (5/2 : ℝ)*(((epsNum : ℝ)/epsDen)/16) :=
        mul_le_mul_of_nonneg_left hprec.2 (by norm_num)
      _ = _ := by ring
  dsimp only
  change Matrix.traceNorm (_-_)/2 ≤ _ at hg
  linarith only [hg, hpay]

/-- Exact basis loading of the actual finite classical output eliminates the
last loading-error input. This is a source-level algorithm theorem, not a
native hardware/host-time or system-reference execution certificate. -/
theorem hcFiniteController_prepared_output {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ w, G.degree w ≤ Δ)
    (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (hslack : Δ*u < u+v)
    (hnum : 0 < epsNum) (hden : 0 < epsDen) :
    let k := hcIntegerStages n Δ u v epsNum epsDen
    let h := hcIntegerPrecision n Δ u v epsNum epsDen
    Matrix.traceNorm ((hcFullRun (fun _ => hcFiniteQuantumChannel G hn u v h) k).map
      (hcFinitePreparedDensity G e hn u (u+v) h k)-
      outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤ 21*((epsNum : ℝ)/epsDen)/32 := by
  dsimp only
  have hD := hcFinitePreparedDensity_density G e hn u (u+v)
    (hcIntegerPrecision n Δ u v epsNum epsDen) (hcIntegerStages n Δ u v epsNum epsDen)
    (by omega) (by omega)
  simpa only [add_zero] using hcFiniteController_integer_budget G e Δ u v epsNum epsDen hdeg
    hn hu hv hslack hnum hden _ hD.1 hD.2 0 (by simp)

end QuantumAlgorithmResearch.CouplingWarmStart
