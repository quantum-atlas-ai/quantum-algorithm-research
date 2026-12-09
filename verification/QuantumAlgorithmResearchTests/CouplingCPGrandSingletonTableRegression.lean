import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonTableEndpoint
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Strict regression tests for `GrandSingletonTableEndpoint`:
literal type restatements, concrete `m = 1, R = 0, J = 0` singleton table
instantiations, and `#print axioms` checks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPGrandSingletonTable
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonTableEndpoint
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

-- 1. Literal type restatements
example {b R : ℕ}
    (imageT : TableBlock (b + R) b)
    (preT : TableBlock (b + R + 0) (b + 1)) :
    (GrandDAGScan.blockTable (J := 0) imageT preT).nodes =
      imageT.nodes + preT.nodes + 3 * b + 5 :=
  blockTable_zero_nodes imageT preT

example {m L : ℕ}
    (imageT : TableBlock (m + 0) m)
    (preT : TableBlock (m + 0 + 0) (m + 1))
    (eT : GrandDAGWord.Wires m 0 0 preT.nodes
      (GrandDAGScan.blockTable (J := 0) imageT preT).nodes ↪ Fin L) :
    let W := pureWordFromTables imageT preT eT
    finiteWordLegal L W = true ∧
      QueryCount (finiteCodeCircuit L W) = 0 ∧
      GateCount (finiteCodeCircuit L W) = W.length ∧
      5 * m ≤ W.length ∧
      W.length ≤ 30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m :=
  pureWordFromTables_resources imageT preT eT

example {m L : ℕ}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre) (t : ℕ) :
    let W := wordFromTables imageT image preT pre e himage hpre
    let Wt := repeatedWordFromTables imageT image preT pre e himage hpre t
    W = GrandSingletonWord.word image pre e ∧
    (finiteWordLegal L W = true ∧
     QueryCount (finiteCodeCircuit L W) = 0 ∧
     GateCount (finiteCodeCircuit L W) = W.length ∧
     W.length =
       (RegisteredScanFiniteSourcePlan.cleanupCodeFromTables
         imageT image preT pre e himage hpre).length + 3 * m ∧
     W.length ≤ 30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m) ∧
    stepProgramFromTables imageT image preT pre e himage hpre =
      GrandSingletonWord.stepProgram image pre e ∧
    observedWellFormed (stepProgramFromTables imageT image preT pre e himage hpre) ∧
    (stepChannelFromTables imageT image preT pre e himage hpre).map =
      (GrandSingletonWord.stepChannel image pre e).map ∧
    Wt = GrandSingletonWord.repeatedWord image pre e t ∧
    (finiteWordLegal L Wt = true ∧
     QueryCount (finiteCodeCircuit L Wt) = 0 ∧
     GateCount (finiteCodeCircuit L Wt) = t * W.length ∧
     Wt.length ≤ t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m)) ∧
    repeatedProgramFromTables imageT image preT pre e himage hpre t =
      GrandSingletonWord.repeatedProgram image pre e t ∧
    observedWellFormed (repeatedProgramFromTables imageT image preT pre e himage hpre t) ∧
    (repeatedChannelFromTables imageT image preT pre e himage hpre t).map =
      (GrandSingletonWord.repeatedChannel image pre e t).map :=
  ⟨wordFromTables_eq imageT image preT pre e himage hpre,
   wordFromTables_resources imageT image preT pre e himage hpre,
   stepProgramFromTables_eq imageT image preT pre e himage hpre,
   stepProgramFromTables_wellFormed imageT image preT pre e himage hpre,
   stepChannelFromTables_map imageT image preT pre e himage hpre,
   repeatedWordFromTables_eq imageT image preT pre e himage hpre t,
   repeatedWordFromTables_resources imageT image preT pre e himage hpre t,
   repeatedProgramFromTables_eq imageT image preT pre e himage hpre t,
   repeatedProgramFromTables_wellFormed imageT image preT pre e himage hpre t,
   repeatedChannelFromTables_map imageT image preT pre e himage hpre t⟩

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L) (a : Fin n) (t q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let E := GrandSingletonWord.inputFrame (n := n) image pre e bg ⊗ₖ (1 : Operator q)
    ApplyGate (finiteCodeWordMatrix L (wordFromTables imageT image preT pre e himage hpre))
      (Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg a)) =
      Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg
        ((GrandSingletonSource.imageEquiv G P).symm a)) ∧
    tensorLeft (labelQuantumMap (stepProgramFromTables imageT image preT pre e himage hpre))
        (E * X * E.conjTranspose) =
      E * tensorLeft (weightedMap S π) X * E.conjTranspose ∧
    tensorLeft
      (labelQuantumMap (repeatedProgramFromTables imageT image preT pre e himage hpre t))
      (GrandSingletonWord.embedReference image pre e bg X) =
      GrandSingletonWord.embedReference image pre e bg
        (((fun Y => tensorLeft (weightedMap S π) Y)^[t]) X) :=
  ⟨basis_fromTables imageT image preT pre e himage hpre G P hMatch bg a,
   raw_reference_fromTables imageT image preT pre e himage hpre G P hMatch π bg q X,
   repeatedProgram_raw_reference_fromTables imageT image preT pre e himage hpre
     G P hMatch π bg t q X⟩

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (T : Type) [Fintype T] (bg : T → Reg L)
    (amplitude : T → ℂ) (a : T → Fin n) :
    ApplyGate (finiteCodeWordMatrix L (wordFromTables imageT image preT pre e himage hpre))
      (∑ t, amplitude t • Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e (bg t) (a t))) =
      ∑ t, amplitude t • Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e (bg t)
        ((GrandSingletonSource.imageEquiv G P).symm (a t))) :=
  coherent_fromTables imageT image preT pre e himage hpre G P hMatch T bg amplitude a

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L) (t : ℕ)
    (ρ : Operator n) (hρ : IsDensityOperator ρ)
    (c u : ℝ) (hc : 0 ≤ c) (hmass : ∀ x, 1 ≤ c * π.prob x)
    (hsurv : ∀ x y, SourcePair.survival S t x y ≤ u) :
    let chan := repeatedChannelFromTables imageT image preT pre e himage hpre t
    let prog := repeatedProgramFromTables imageT image preT pre e himage hpre t
    let Y := chan.map (GrandSingletonWord.embed image pre e bg ρ)
    IsDensityOperator Y ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) / 2 ≤
        Real.sqrt (c * u) ∧
      observedWellFormed prog ∧
      ∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
        tr.queries = 0 ∧
        tr.gates = t * (wordFromTables imageT image preT pre e himage hpre).length ∧
        tr.gates ≤ t * (30 * (imageT.nodes + 2 * preT.nodes + 3 * m + 5) + 5 * m) ∧
        tr.measurements = 0 :=
  singleton_density_convergence_fromTables imageT image preT pre e himage hpre
    G P hMatch π bg t ρ hρ c u hc hmass hsurv

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (imageT : TableBlock (m + 0) m) (image : GrandDAGBlock (m + 0) (Fin m))
    (preT : TableBlock (m + 0 + 0) (m + 1)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (himage : Matches (WireEnum.fin m) imageT image)
    (hpre : Matches (WireEnum.fin (m + 1)) preT pre)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre)
    (π : StationaryLaw S) (bg : Reg L)
    (hn : n ≤ 1) (t : ℕ) (ρ : Operator n) (hρ : IsDensityOperator ρ) :
    let Y := (repeatedChannelFromTables imageT image preT pre e himage hpre t).map
      (GrandSingletonWord.embed image pre e bg ρ)
    IsDensityOperator Y ∧
      Matrix.traceNorm (Y - GrandSingletonWord.embed image pre e bg (sourceTarget π)) = 0 :=
  singleton_one_density_exact_fromTables imageT image preT pre e himage hpre
    G P hMatch π bg hn t ρ hρ

-- 2. Concrete `m = 1, R = 0, J = 0` singleton table fixture instantiations
private def sampleSingletonImage : GrandDAGBlock (1 + 0) (Fin 1) :=
  (GrandDAGBlock.input 1).select (fun _ => 0)

private def sampleSingletonImageT : TableBlock (1 + 0) 1 :=
  (TableBlock.input 1).select (fun _ => 0)

private theorem sampleSingletonImage_matches :
    Matches (WireEnum.fin 1) sampleSingletonImageT sampleSingletonImage :=
  TableBlock.matches_select (WireEnum.fin 1) (WireEnum.fin 1)
    (TableBlock.input 1) (GrandDAGBlock.input 1) (fun _ => 0)
    (TableBlock.matches_input 1)

private def sampleSingletonPre : GrandDAGScan.Preimage 1 0 0 :=
  ((GrandDAGBlock.input 1).push (.constant true)).select
    (fun i : Fin 2 => if i.val = 0 then .inr () else .inl 0)

private def sampleSingletonPreT : TableBlock (1 + 0 + 0) (1 + 1) :=
  ((TableBlock.input 1).push (.constant true)).select
    (fun j => ((WireEnum.fin 1).sum WireEnum.unit).toFin
      (if ((WireEnum.fin 2).ofFin j).val = 0 then .inr () else .inl 0))

private theorem sampleSingletonPre_matches :
    Matches (WireEnum.fin (1 + 1)) sampleSingletonPreT sampleSingletonPre :=
  TableBlock.matches_select ((WireEnum.fin 1).sum WireEnum.unit) (WireEnum.fin 2)
    ((TableBlock.input 1).push (.constant true))
    ((GrandDAGBlock.input 1).push (.constant true))
    (fun i : Fin 2 => if i.val = 0 then .inr () else .inl 0)
    (TableBlock.matches_push (WireEnum.fin 1)
      (TableBlock.input 1) (GrandDAGBlock.input 1) (.constant true)
      (TableBlock.matches_input 1))

private def sampleSingletonEmbT :
    GrandDAGWord.Wires 1 0 0 sampleSingletonPreT.nodes
      (GrandDAGScan.blockTable (J := 0) sampleSingletonImageT sampleSingletonPreT).nodes ↪
    Fin ((1 + 0 + (0 + 1)) +
      (sampleSingletonPreT.nodes +
        (GrandDAGScan.blockTable (J := 0) sampleSingletonImageT sampleSingletonPreT).nodes)) :=
  (GrandDAGWord.canonical 1 0 0 sampleSingletonPreT.nodes
    (GrandDAGScan.blockTable (J := 0) sampleSingletonImageT sampleSingletonPreT).nodes).toEmbedding

private def sampleSingletonEmb :
    GrandDAGWord.Wires 1 0 0 sampleSingletonPre.nodes
      (GrandDAGScan.block sampleSingletonImage sampleSingletonPre).nodes ↪
    Fin ((1 + 0 + (0 + 1)) +
      (sampleSingletonPre.nodes +
        (GrandDAGScan.block sampleSingletonImage sampleSingletonPre).nodes)) :=
  (GrandDAGWord.canonical 1 0 0 sampleSingletonPre.nodes
    (GrandDAGScan.block sampleSingletonImage sampleSingletonPre).nodes).toEmbedding

example :
    sampleSingletonImageT.nodes = 0 ∧
    sampleSingletonPreT.nodes = 1 ∧
    (GrandDAGScan.blockTable (J := 0) sampleSingletonImageT sampleSingletonPreT).nodes = 9 ∧
    5 ≤ (pureWordFromTables sampleSingletonImageT sampleSingletonPreT sampleSingletonEmbT).length ∧
    (pureWordFromTables sampleSingletonImageT sampleSingletonPreT sampleSingletonEmbT).length ≤ 305 ∧
    wordFromTables sampleSingletonImageT sampleSingletonImage
      sampleSingletonPreT sampleSingletonPre sampleSingletonEmb
      sampleSingletonImage_matches sampleSingletonPre_matches =
      GrandSingletonWord.word sampleSingletonImage sampleSingletonPre sampleSingletonEmb := by
  have hbnodes := blockTable_zero_nodes sampleSingletonImageT sampleSingletonPreT
  have hres := pureWordFromTables_resources sampleSingletonImageT sampleSingletonPreT sampleSingletonEmbT
  dsimp only at hres
  set W := pureWordFromTables sampleSingletonImageT sampleSingletonPreT sampleSingletonEmbT
  have hi : sampleSingletonImageT.nodes = 0 := rfl
  have hp : sampleSingletonPreT.nodes = 1 := rfl
  have hge := hres.2.2.2.1
  have hle := hres.2.2.2.2
  refine ⟨hi, hp, by omega, by omega, by omega,
    wordFromTables_eq sampleSingletonImageT sampleSingletonImage
      sampleSingletonPreT sampleSingletonPre sampleSingletonEmb
      sampleSingletonImage_matches sampleSingletonPre_matches⟩

-- 3. `#print axioms` checks
#print axioms blockTable_zero_nodes
#print axioms copyDataFromTables
#print axioms clearDataFromTables
#print axioms pureWordFromTables
#print axioms pureWordFromTables_resources
#print axioms wordFromTables
#print axioms wordFromTables_eq
#print axioms wordFromTables_resources
#print axioms stepProgramFromTables
#print axioms stepProgramFromTables_eq
#print axioms stepProgramFromTables_wellFormed
#print axioms stepChannelFromTables
#print axioms stepChannelFromTables_map
#print axioms repeatedWordFromTables
#print axioms repeatedWordFromTables_eq
#print axioms repeatedWordFromTables_resources
#print axioms repeatedProgramFromTables
#print axioms repeatedProgramFromTables_eq
#print axioms repeatedProgramFromTables_wellFormed
#print axioms repeatedChannelFromTables
#print axioms repeatedChannelFromTables_map
#print axioms basis_fromTables
#print axioms coherent_fromTables
#print axioms raw_reference_fromTables
#print axioms repeatedProgram_raw_reference_fromTables
#print axioms singleton_density_convergence_fromTables
#print axioms singleton_one_density_exact_fromTables

end Tests.CouplingCPGrandSingletonTable
