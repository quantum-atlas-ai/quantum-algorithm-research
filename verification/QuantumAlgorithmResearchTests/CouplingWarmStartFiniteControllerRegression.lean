import QuantumAlgorithmResearch.CouplingWarmStart.FiniteController
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

open Qatlib QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

/-! Raw integer-schedule consumers of the source-level finite controller.
The equivalence e is mathematical labeling, not an implemented rank/unrank
oracle. Exact basis preparation below is an output law, not a native loading
circuit. Native compilation, system-reference execution, and full resource
accounting remain separate. The Lean API permits any positive error ratio;
Python additionally requires the ratio to be less than one. -/
namespace IndependentFiniteControllerAudit

theorem raw_full_controller {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ w, G.degree w ≤ Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ=1)
    (ηload : ℝ)
    (hload : Matrix.traceNorm (ρ - hcFinitePreparedDensity G e hn u (u+v)
      (max 3 (Nat.clog 2 ((32*(((n*(u+v)) ⌈/⌉ (u+v-Δ*u)) *
        Nat.clog 2 ((4*n*epsDen) ⌈/⌉ epsNum))*epsDen) ⌈/⌉ epsNum)))
      (((n*(u+v)) ⌈/⌉ (u+v-Δ*u)) * Nat.clog 2 ((4*n*epsDen) ⌈/⌉ epsNum)))/2 ≤ ηload) :
    let k := ((n*(u+v)) ⌈/⌉ (u+v-Δ*u)) * Nat.clog 2 ((4*n*epsDen) ⌈/⌉ epsNum)
    let h := max 3 (Nat.clog 2 ((32*k*epsDen) ⌈/⌉ epsNum))
    Matrix.traceNorm ((hcFullRun (fun _ => hcSelectedChannel G hn h
      (factoryEnvironment h (factoryRationalThresholds u (u+v) h) (4*h))
      (factoryEnvironment_pos ..) (factoryEnvironment_trace ..)) k).map ρ -
        outerProduct (hcRegisterQsample G ((u:ℝ)/v)))/2 ≤
      21*((epsNum:ℝ)/epsDen)/32+ηload := by
  exact hcFiniteController_integer_budget G e Δ u v epsNum epsDen hdeg
    hn hu hv hslack hnum hden ρ hρ htρ ηload hload

/-- No tail, environment, finite-kernel or loading-error certificate input. -/
theorem raw_prepared_controller {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ w, G.degree w ≤ Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen) :
    let k := ((n*(u+v)) ⌈/⌉ (u+v-Δ*u)) * Nat.clog 2 ((4*n*epsDen) ⌈/⌉ epsNum)
    let h := max 3 (Nat.clog 2 ((32*k*epsDen) ⌈/⌉ epsNum))
    Matrix.traceNorm ((hcFullRun (fun _ => hcSelectedChannel G hn h
      (factoryEnvironment h (factoryRationalThresholds u (u+v) h) (4*h))
      (factoryEnvironment_pos ..) (factoryEnvironment_trace ..)) k).map
      (hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun
        (fun _ => grandMarginal
          (fun s : Fin n × Bool =>
            hcSelectorProbability n hn h s.1 * hcDyadicCoinMass u (u+v) h s.2)
          (hcEncodedUpdate G e))
        (classicalPointMass (e.symm (hcEmpty G))) k))) -
      outerProduct (hcRegisterQsample G ((u:ℝ)/v)))/2 ≤
      21*((epsNum:ℝ)/epsDen)/32 := by
  exact hcFiniteController_prepared_output G e Δ u v epsNum epsDen hdeg
    hn hu hv hslack hnum hden

/-- An actual fresh joint seed, with all previous selector cost retained. -/
theorem actual_fresh_joint_law (n : ℕ) (hn : 0<n) (a d h : ℕ) (s : Fin n × Bool) :
    (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind (hcSelectorRun n hn h) (fun v =>
      (hcDyadicCoinRun a d h).map (fun z => ((v,z.1),z.2))))
      (fun z => z.1=s)).toReal =
      hcSelectorProbability n hn h s.1 * hcDyadicCoinMass a d h s.2 :=
  hcFiniteSeedRun_mass n hn a d h s

theorem fresh_joint_bit_budget (n : ℕ) (hn : 0<n) (a d h : ℕ) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.BoundedBy (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind (hcSelectorRun n hn h) (fun v =>
      (hcDyadicCoinRun a d h).map (fun z => ((v,z.1),z.2))))
      (h*Nat.clog 2 n+h) := hcFiniteSeedRun_bit_bound n hn a d h

/-- Reusing a marginally fair label as the coin generally changes this joint
law; the actual sequential bind has this exact mass. -/
theorem actual_fresh_joint_numeric :
    (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (hcFiniteSeedRun 3 (by decide) 1 2 2)
      (fun z => z.1=((0:Fin 3),true))).toReal = 3/16 := by
  rw [hcFiniteSeedRun_mass, hcFiniteSeedWeight, hcSelectorProbability_formula,
    hcDyadicCoinMass_formula _ _ _ (by decide) (by decide)]
  norm_num [hcSelectorReject, hcDyadicProbability, hcDyadicThreshold]

end IndependentFiniteControllerAudit
