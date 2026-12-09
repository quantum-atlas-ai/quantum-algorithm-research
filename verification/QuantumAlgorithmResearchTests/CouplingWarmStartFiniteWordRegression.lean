import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreWord
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! Actual finite tags, exact clean-work semantics and elementary-gate costs.
Environment preparation and uniform host bit-time are not certified here. -/
open Qatlib QuantumAlgorithmResearch.CouplingWarmStart Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

example (a b t : ℕ) : (finiteToffoliWord a b t).length = 15 := finiteToffoliWord_length a b t
example : finiteWordLegal 3 (finiteToffoliWord 0 1 2) = true := by decide
example : finiteWordLegal 3 (finiteToffoliWord 0 0 2) = false := by decide
example : (finiteBooleanNodeWord (Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanNode.conj (1 : Fin 3) 1)) = [.cx 1 3] := by decide

example {n : ℕ} (v : Fin n) (L : List (Fin n)) :
    finiteWordLegal (hcGateWidth n L.length) (hcSwapFiniteWord v L) = true := hcSwapFiniteWord_legal v L

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (z : Reg n × Fin 2) :
    Run (1 : Matrix (Reg (hcGateWidth n L.length)) (Reg (hcGateWidth n L.length)) ℂ)
      (finiteCodeCircuit (hcGateWidth n L.length) (hcSwapFiniteWord v L))
      (Qatlib.Foundations.PureStateMath.Ket (hcGateInput L z)) = Qatlib.Foundations.PureStateMath.Ket (hcGateInput L (hcFullSwapBasis G v z)) :=
  hcSwapFiniteWord_basis G v L hmem z

-- Matrix equality, not merely the correct distribution on classical inputs.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) :
    finiteCodeWordMatrix (hcGateWidth n L.length) (hcSwapFiniteWord v L) * hcGateFrame L =
      hcGateFrame L * hcFullSwap G v := hcSwapFiniteWord_intertwine G v L hmem

example {n : ℕ} (v : Fin n) (L : List (Fin n)) :
    QueryCount (finiteCodeCircuit (hcGateWidth n L.length) (hcSwapFiniteWord v L)) = 0 ∧
    GateCount (finiteCodeCircuit (hcGateWidth n L.length) (hcSwapFiniteWord v L)) = 19+34*L.length :=
  hcSwapFiniteWord_counts v L

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (hnd : L.Nodup) :
    (hcSwapFiniteWord v L).length = 19+34*G.degree v := hcSwapFiniteWord_degree_count G v L hmem hnd

-- Actual append/word/discard map, not a supplied source certificate.
example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u)
    (q : Fin 2 → ℂ) (A : Matrix (Reg n) (Reg n) ℂ) :
    hcWordStep v L q A = hcFullStep G v q A := hcWordStep_eq_full G v L hmem q A

example {n : ℕ} (L : List (Fin n)) (M : Matrix (Reg n × Fin 2) (Reg n × Fin 2) ℂ) :
    hcGateDiscard L (hcGateFrame L * M * (hcGateFrame L)ᴴ) = Matrix.traceRight M :=
  hcGateDiscard_frame L M

example {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (v : Fin n) (L : List (Fin n))
    (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (A : Operator N) :
    hcWordStep v L (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability lam)) (hcEmbed G e A) =
      hcEmbed G e (couplingLift (hcGibbsCode G e lam) (hcSiteCoupling G e lam v) A) :=
  hcWordStep_source G e lam hlam v L hmem A

example {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ L v ↔ G.Adj v u) (hnd : ∀ v, (L v).Nodup)
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (select : Fin m → Fin n) :
    (∑ j : Fin m, (hcSwapFiniteWord (select j) (L (select j))).length) ≤ m*(19+34*Δ) :=
  hcWord_coherent_budget G L hmem hnd Δ hdeg select

example {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (L : List (Fin n)) (hmem : ∀ u, u ∈ L ↔ G.Adj v u) (hnd : L.Nodup)
    (Δ : ℕ) (hdeg : G.degree v ≤ Δ) : hcGateWidth n L.length ≤ n+2*Δ+2 :=
  hcWord_space_bound G v L hmem hnd Δ hdeg

-- Independent full type: no legal-support hypothesis on loading or implemented calls.
example {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → List (Fin n)) (hmem : ∀ v u, u ∈ L v ↔ G.Adj v u)
    (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam)
    (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (hn : 0 < n)
    (hc : 0 < 1-(Δ : ℝ)*hcFugacityProbability lam) (ε : ℝ) (hε : 0 < ε)
    (S : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hS : ∀ j, S j ∈ Matrix.colStochastic ℝ (Fin N))
    (U : ℕ → CPTPMap (Reg n) (Reg n)) (ρ : Matrix (Reg n) (Reg n) ℂ)
    (hρ : ρ.PosSemidef) (htrρ : Matrix.trace ρ = 1) (ηP ηT ηload : ℝ)
    (hclassicalStep : ∀ j < hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε,
      ∀ y : Fin N, Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (fun i => S j i y)
        (fun i => hcMarginal G e (hcFugacityProbability lam) i y) ≤ ηP)
    (hquantumStep : ∀ j < hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε,
      ∀ X : Matrix (Reg n) (Reg n) ℂ, X.PosSemidef → Matrix.trace X = 1 →
        Matrix.traceNorm ((U j).map X - (hcCompiledPhysicalChannel G L hmem lam hlam hn).map X)/2 ≤ ηT)
    (hload : Matrix.traceNorm (ρ - hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal
      (classicalRun S (classicalPointMass (e.symm (hcEmpty G)))
        (hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε))))/2 ≤ ηload) :
    let k := hcStageBudget n ((1-(Δ : ℝ)*hcFugacityProbability lam)/(n : ℝ)) ε
    Matrix.traceNorm ((hcFullRun U k).map ρ - outerProduct (hcRegisterQsample G lam))/2 ≤
      ε/2+(k : ℝ)*ηP+(k : ℝ)*ηT+ηload :=
  hcWord_implemented_at_budget G L hmem e lam hlam Δ hdeg hn hc ε hε S hS U ρ hρ htrρ
    ηP ηT ηload hclassicalStep hquantumStep hload

namespace FiniteWordRegression
abbrev edgeGraph : SimpleGraph (Fin 2) := ⊤
private theorem neighbors : ∀ u : Fin 2, u ∈ [1] ↔ edgeGraph.Adj 0 u := by
  intro u
  fin_cases u <;> decide

example : (hcSwapFiniteWord (0 : Fin 1) []).length = 19 := by decide
example : (hcSwapFiniteWord (0 : Fin 2) [1]).length = 53 := by decide
example : (hcSwapFiniteWord (0 : Fin 2) [1,1]).length = 87 := by decide
example : ¬ ([1,1] : List (Fin 2)).Nodup := by decide

example : Run (1 : Matrix (Reg (hcGateWidth 2 1)) (Reg (hcGateWidth 2 1)) ℂ)
    (finiteCodeCircuit (hcGateWidth 2 1) (hcSwapFiniteWord (0 : Fin 2) [1]))
    (Qatlib.Foundations.PureStateMath.Ket (hcGateInput [1] (![true,false],0))) = Qatlib.Foundations.PureStateMath.Ket (hcGateInput [1] (![false,false],1)) := by
  have h := hcSwapFiniteWord_basis edgeGraph 0 [1] neighbors (![true,false],0)
  have hs : hcFullSwapBasis edgeGraph 0 (![true,false],0) = (![false,false],1) := by decide
  rw [hs] at h
  exact h

-- Even illegal blocked inputs execute the full-space identity on the source,
-- and every work qubit is clean afterwards.
example (b : Fin 2) : Run (1 : Matrix (Reg (hcGateWidth 2 1)) (Reg (hcGateWidth 2 1)) ℂ)
    (finiteCodeCircuit (hcGateWidth 2 1) (hcSwapFiniteWord (0 : Fin 2) [1]))
    (Qatlib.Foundations.PureStateMath.Ket (hcGateInput [1] (![true,true],b))) = Qatlib.Foundations.PureStateMath.Ket (hcGateInput [1] (![true,true],b)) := by
  have h := hcSwapFiniteWord_basis edgeGraph 0 [1] neighbors (![true,true],b)
  have hs : hcFullSwapBasis edgeGraph 0 (![true,true],b) = (![true,true],b) := by
    fin_cases b <;> decide
  rw [hs] at h
  exact h

-- This invalid self-neighbor cannot satisfy the graph premise. It also shows
-- why invariance of the complete computed workspace is necessary.
example : hcMiddleFredkin ([0] : List (Fin 1)) 0 (hcGateComputed [0] (![false],1)) ≠
    hcGateComputed [0] (![true],0) := by decide

-- Duplicate neighbors preserve meaning but incur their literal extra cost.
example : ∀ u : Fin 2, u ∈ [1,1] ↔ edgeGraph.Adj 0 u := by intro u; fin_cases u <;> decide

end FiniteWordRegression

#print axioms QuantumAlgorithmResearch.CouplingWarmStart.finiteToffoliWord_circuit
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.finiteFredkinWord_basis
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcSwapFiniteWord_intertwine
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcSwapFiniteWord_degree_count
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcWordStep_source
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcWord_coherent_budget
#print axioms QuantumAlgorithmResearch.CouplingWarmStart.hcWord_implemented_at_budget
