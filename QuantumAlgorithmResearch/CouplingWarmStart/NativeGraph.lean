import QuantumAlgorithmResearch.CouplingWarmStart.FactoryNativeAttempt
import QuantumAlgorithmResearch.CouplingWarmStart.FiniteController
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! The actual native factory and coherent graph-update word in one finite
controller. The initialization frames describe paid preparation requirements;
they are not elementary gates or a total machine-cost certificate. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false

variable {n : ℕ}

/-- Append the actual environment, initialize the graph workspace, execute the
literal native update word, and ordinarily discard environment and all work. -/
noncomputable def hcNativeWordStep (v : Fin n) (L : List (Fin n))
    (η : Matrix (Fin 2) (Fin 2) ℂ) : MatrixMap (Reg n) (Reg n) ℂ :=
  (hcGateDiscardChannel L).map.comp
    ((MatrixMap.conj (finiteCodeWordMatrix (hcGateWidth n L.length) (hcSwapFiniteWord v L))).comp
      ((MatrixMap.conj (hcGateFrame L)).comp (hcAppendMixedEnvironment η)))

theorem hcNativeWordStep_apply (v : Fin n) (L : List (Fin n))
    (η : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Reg n) (Reg n) ℂ) :
    hcNativeWordStep v L η X =
      let U := finiteCodeWordMatrix (hcGateWidth n L.length) (hcSwapFiniteWord v L)
      let J := hcGateFrame L
      hcGateDiscard L (U * (J * (X ⊗ₖ η) * Jᴴ) * Uᴴ) := by
  simp [hcNativeWordStep,hcGateDiscardChannel_apply,MatrixMap.conj,hcAppendMixedEnvironment]

/-- All complex input/environment matrices use the same clean-work word and
ordinary discard; no density, legal-sector or successful-output premise. -/
theorem hcNativeWordStep_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u,u∈L ↔ G.Adj v u)
    (η : Matrix (Fin 2) (Fin 2) ℂ) :
    hcNativeWordStep v L η=hcMixedEnvironmentStep G v η := by
  apply LinearMap.ext
  intro X
  have he := congrArg (fun F => F * (X ⊗ₖ η) * Fᴴ)
    (hcSwapFiniteWord_intertwine G v L hmem)
  have hc :
      finiteCodeWordMatrix (hcGateWidth n L.length) (hcSwapFiniteWord v L) *
        (hcGateFrame L * (X ⊗ₖ η) * (hcGateFrame L)ᴴ) *
        (finiteCodeWordMatrix (hcGateWidth n L.length) (hcSwapFiniteWord v L))ᴴ =
      hcGateFrame L * (hcFullSwap G v * (X ⊗ₖ η) * (hcFullSwap G v)ᴴ) *
        (hcGateFrame L)ᴴ := by
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using he
  rw [hcNativeWordStep_apply]
  dsimp only
  rw [hc,hcGateDiscard_frame,hcMixedEnvironmentStep_apply]

/-- The executed selector's event mass, including its timeout, selects the
actual native graph word. Its environment is supplied by the full native retry. -/
noncomputable def hcNativeSelectedMap (hn : 0<n) (Ls : Fin n → List (Fin n))
    (selectorTrials h : ℕ) (A : Bool → ℕ) (factoryTrials : ℕ) :
    MatrixMap (Reg n) (Reg n) ℂ :=
  ∑ v : Fin n, (hcSelectorProbability n hn selectorTrials v : ℂ) •
    hcNativeWordStep v (Ls v) (factoryNativeEnvironment h A factoryTrials)

theorem hcNativeSelectedMap_eq (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0<n) (Ls : Fin n → List (Fin n))
    (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u) (selectorTrials h : ℕ)
    (A : Bool → ℕ) (hA : ∀ b,A b≤2^h) (factoryTrials : ℕ) :
    hcNativeSelectedMap hn Ls selectorTrials h A factoryTrials =
      hcSelectedMap G hn selectorTrials (factoryEnvironment h A factoryTrials) := by
  simp only [hcNativeSelectedMap,hcSelectedMap]
  simp_rw [hcNativeWordStep_eq G _ _ (hmem _),factoryNativeEnvironment_eq h A hA]

/-- This bundled map retains the actual native-word definition. CP and TP
are derived through its exact all-matrix correspondence to the source. -/
noncomputable def hcNativeFiniteQuantumChannel (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0<n) (Ls : Fin n → List (Fin n))
    (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u) (u v h : ℕ) (hd : 0<u+v) :
    CPTPMap (Reg n) (Reg n) where
  toLinearMap := hcNativeSelectedMap hn Ls h h (factoryRationalThresholds u (u+v) h) (4*h)
  cp := by
    rw [hcNativeSelectedMap_eq G hn Ls hmem h h _
      (factoryRationalThresholds_le u (u+v) h hd (by omega))]
    exact (hcFiniteQuantumChannel G hn u v h).cp
  TP := by
    rw [hcNativeSelectedMap_eq G hn Ls hmem h h _
      (factoryRationalThresholds_le u (u+v) h hd (by omega))]
    exact (hcFiniteQuantumChannel G hn u v h).TP

theorem hcNativeFiniteQuantumChannel_eq (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 0<n) (Ls : Fin n → List (Fin n))
    (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u) (u v h : ℕ) (hd : 0<u+v) :
    hcNativeFiniteQuantumChannel G hn Ls hmem u v h hd=hcFiniteQuantumChannel G hn u v h := by
  apply CPTPMap.ext
  exact hcNativeSelectedMap_eq G hn Ls hmem h h _
    (factoryRationalThresholds_le u (u+v) h hd (by omega)) (4*h)

/-- The same actual integer controller, now consuming full measured native
factories and actual graph gate words. Loading and total machine costs retain
their explicit scope; no new reference claim follows from this system bound. -/
theorem hcNativeFiniteController_integer_budget {N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v u,u∈Ls v ↔ G.Adj v u)
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ w,G.degree w≤Δ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htρ : Matrix.trace ρ=1)
    (ηload : ℝ)
    (hload : Matrix.traceNorm (ρ-
      hcFinitePreparedDensity G e hn u (u+v) (hcIntegerPrecision n Δ u v epsNum epsDen)
        (hcIntegerStages n Δ u v epsNum epsDen))/2≤ηload) :
    let k := hcIntegerStages n Δ u v epsNum epsDen
    let h := hcIntegerPrecision n Δ u v epsNum epsDen
    Matrix.traceNorm ((hcFullRun
      (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h (by omega)) k).map ρ-
      outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2≤
      21*((epsNum : ℝ)/epsDen)/32+ηload := by
  dsimp only
  simp_rw [hcNativeFiniteQuantumChannel_eq]
  exact hcFiniteController_integer_budget G e Δ u v epsNum epsDen hdeg hn hu hv hslack
    hnum hden ρ hρ htρ ηload hload

end QuantumAlgorithmResearch.CouplingWarmStart
