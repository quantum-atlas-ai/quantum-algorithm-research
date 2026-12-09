import QuantumAlgorithmResearch.CouplingWarmStart.HardCorePhysical
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs

/-! Independent full-register types and edge cases. Classical neighbor reads
are not quantum measurements. Matrix swaps are not counted as finite gate words. -/
open Qatlib QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    Function.Involutive (hcFullSwapBasis G v) := hcFullSwapBasis_involutive G v

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (q : Fin 2 → ℂ) :
    hcFullDilation G v q * hcPhysicalJ G = hcPhysicalJenv G * hcLegalDilation G v q :=
  hcFullDilation_intertwine G v q

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n)
    (q : Fin 2 → ℂ) (A : Matrix (HCConfig G) (HCConfig G) ℂ) :
    Matrix.traceRight (hcFullDilation G v q * (hcPhysicalJ G * A * (hcPhysicalJ G)ᴴ) *
      (hcFullDilation G v q)ᴴ) =
    hcPhysicalJ G * Matrix.traceRight (hcLegalDilation G v q * A * (hcLegalDilation G v q)ᴴ) *
      (hcPhysicalJ G)ᴴ := hcFullDilation_traceRight G v q A

example {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (A : Operator N) :
    hcFullAverageMap G (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability lam)) (hcEmbed G e A) =
      hcEmbed G e (couplingLift (hcGibbsCode G e lam)
        (hcCoupling G e (hcFugacityProbability lam)) A) :=
  hcFullAverage_source G e lam hlam A

example {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (A B : Operator N) :
    Matrix.traceNorm (hcEmbed G e A-hcEmbed G e B)/2 = Matrix.traceNorm (A-B)/2 :=
  hcEmbed_halfTrace G e A B

example {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (hn : 0 < n)
    (hc : 0 < 1-(Δ : ℝ)*hcFugacityProbability lam)
    (ε : ℝ) (hε : 0 < ε)
    (S : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hS : ∀ j, S j ∈ Matrix.colStochastic ℝ (Fin N))
    (U : ℕ → CPTPMap (Reg n) (Reg n)) (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htrρ : Matrix.trace ρ = 1) (ηP ηT ηload : ℝ)
    (hclassicalStep : ∀ j < hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε,
      ∀ y : Fin N, Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (fun i => S j i y)
        (fun i => hcMarginal G e (hcFugacityProbability lam) i y) ≤ ηP)
    (hquantumStep : ∀ j < hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε,
      ∀ X : Matrix (Reg n) (Reg n) ℂ, X.PosSemidef → Matrix.trace X = 1 →
        Matrix.traceNorm ((U j).map X - (hcPhysicalChannel G lam hlam hn).map X)/2 ≤ ηT)
    (hload : Matrix.traceNorm (ρ - hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal
      (classicalRun S (classicalPointMass (e.symm (hcEmpty G)))
        (hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε))))/2 ≤ ηload) :
    let k := hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε
    Matrix.traceNorm ((hcFullRun U k).map ρ -
      outerProduct (hcRegisterQsample G lam))/2 ≤
        ε/2 + (k : ℝ)*ηP + (k : ℝ)*ηT + ηload :=
  hcPhysical_implemented_at_budget G e lam hlam Δ hdeg hn hc ε hε S hS U ρ hρ htrρ
    ηP ηT ηload hclassicalStep hquantumStep hload

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u)
    (q : Fin 2 → ℂ) : hcListedFullStep L v q = hcFullStep G v q :=
  hcListedFullStep_eq G v L hmem q

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u)
    (hnd : L.Nodup) (x : Reg n) :
    hcNeighborScan x L = (hcFreeBit G v x, G.degree v) := hcNeighborScan_spec G v L hmem hnd x

example {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) :
    hcEmbed G e (qsampleMatrix (hcGibbsCode G e lam)) = outerProduct (hcRegisterQsample G lam) :=
  hcEmbed_qsample G e lam

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (lam : ℝ)
    (hlam : 0 < lam) : Qatlib.Foundations.PureStateMath.Normalized (hcRegisterQsample G lam) := hcRegisterQsample_normalized G lam hlam

namespace RegisterRegression
abbrev edgeGraph : SimpleGraph (Fin 2) := ⊤

-- Crucial illegal-sector test: an occupied blocked vertex must NOT be cleared.
example (b : Fin 2) : hcFullSwapBasis edgeGraph 0 (![true,true], b) = (![true,true], b) := by
  fin_cases b <;> decide

-- The raw classical update has a different action on this illegal state.
example : hcRawUpdate edgeGraph 0 false ![true,true] = ![false,true] := by
  funext i
  fin_cases i <;> decide

example (b : Fin 2) : hcFullSwapBasis edgeGraph 0
    (hcFullSwapBasis edgeGraph 0 (![true,true], b)) = (![true,true], b) :=
  hcFullSwapBasis_involutive edgeGraph 0 _

-- The environment is exchanged with a free site's old bit, with no measurement.
example : hcFullSwapBasis edgeGraph 0 (![true,false], 0) = (![false,false], 1) := by decide

-- Literal inclusion on full matrix units, including complex off-diagonal inputs.
example {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (v : Fin n) (i j : Fin N) :
    hcFullStep G v (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability lam))
      (hcEmbed G e (Matrix.single i j Complex.I)) =
    hcEmbed G e (couplingLift (hcGibbsCode G e lam) (hcSiteCoupling G e lam v)
      (Matrix.single i j Complex.I)) := hcFullStep_source G e lam hlam v _

example : hcNeighborScan (![true,false] : Reg 2) [0,1,0] = (false,3) := by decide

-- A zero-call full-register run does not discard arbitrary illegal coherences.
example (U : ℕ → CPTPMap (Reg 2) (Reg 2)) :
    (hcFullRun U 0).map (Matrix.single (![true,true] : Reg 2) ![false,true] Complex.I) =
      Matrix.single (![true,true] : Reg 2) ![false,true] Complex.I := rfl

example : (hcPhysicalJ (⊥ : SimpleGraph (Fin 0))).Isometry := hcPhysicalJ_isometry _

end RegisterRegression

#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcEmbed_qsample
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcFullSwapBasis_involutive
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcFullDilation_intertwine
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcFullDilation_traceRight
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcFullAverage_source
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcPhysical_implemented_at_budget
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcNeighborScan_spec
