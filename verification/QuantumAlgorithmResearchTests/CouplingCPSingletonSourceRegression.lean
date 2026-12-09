import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandSingletonWord
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Original singleton-source direction and stationary-mass regressions.
The three-cycle distinguishes the inverse channel from the forward image;
the two-cycle plus fixed point excludes a global-uniformity assumption.
These source-contract examples have no mixing or machine-execution claim. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPSingletonSource
open Matrix QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandSingletonSource
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Kronecker

private noncomputable def permutationSource {n : ℕ} (e : Equiv.Perm (Fin n)) :
    CouplingSource (Fin n) where
  kernel := fun a x => if e x=a then 1 else 0
  coupling := fun a b x y => if e x=a ∧ e y=b then 1 else 0
  nonneg := by intros; split_ifs <;> norm_num
  stochastic := by intro x; simp
  marginal_left := by intro a x y; by_cases h : e x=a <;> simp [h]
  marginal_right := by intro b x y; by_cases h : e y=b <;> simp [h]
  absorbing := by
    intro a b x
    by_cases ha : e x=a <;> by_cases hb : e x=b <;> simp_all [eq_comm]
  symmetric := by intros; simp [and_comm]

private noncomputable def permutationGrand {n : ℕ} (e : Equiv.Perm (Fin n)) :
    GrandRepresentation (permutationSource e) 1 where
  probability := fun _ => 1
  nonneg := by intros; norm_num
  normalized := by simp
  image := fun _ x => e x
  coupling_eq := by intros; simp [permutationSource]

private noncomputable def permutationSlots {n : ℕ} (e : Equiv.Perm (Fin n)) :
    WeightedGrandSlots (permutationGrand e) 1 where
  lookup := fun a _ _ => some (e.symm a)
  sound := by
    intro a r j x h
    change e x=a
    rw [← Option.some.inj h]
    exact e.apply_symm_apply a
  nodup := by intros; exact Subsingleton.elim _ _
  complete_pos := by
    intro r _ x
    refine ⟨0, ?_⟩
    change some (e.symm (e x))=some x
    rw [e.symm_apply_apply]

private theorem h01 : (0 : Fin 3)≠1 := by decide
private theorem h02 : (0 : Fin 3)≠2 := by decide
private theorem h10 : (1 : Fin 3)≠0 := by decide
private theorem h12 : (1 : Fin 3)≠2 := by decide
private theorem h20 : (2 : Fin 3)≠0 := by decide
private theorem h21 : (2 : Fin 3)≠1 := by decide

private def cycle (x : Fin 3) : Fin 3 := if x=0 then 1 else if x=1 then 2 else 0
private def reverseCycle (x : Fin 3) : Fin 3 := if x=0 then 2 else if x=1 then 0 else 1
private def cycleEquiv : Equiv.Perm (Fin 3) where
  toFun := cycle
  invFun := reverseCycle
  left_inv := by intro x; fin_cases x <;> decide
  right_inv := by intro x; fin_cases x <;> decide

private noncomputable def cycleLaw : StationaryLaw (permutationSource cycleEquiv) where
  prob := fun _ => 1/3
  positive := by intro x; norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  stationary := by
    intro a
    fin_cases a <;> norm_num [permutationSource,cycleEquiv,cycle,Fin.sum_univ_succ,h01,h02,h10,h12,h20,h21]

-- This is the original kernel direction: 0 maps to 1, not to 2.
example : (permutationSource cycleEquiv).kernel 1 0=1 ∧
    (permutationSource cycleEquiv).kernel 2 0=0 := by
  norm_num [permutationSource,cycleEquiv,cycle,h01,h02,h10,h12,h20,h21]

-- The actual stationary-ratio Kraus matrix uses the inverse direction.
example : seedKraus (permutationGrand cycleEquiv) cycleLaw 0 2 0=1 ∧
    seedKraus (permutationGrand cycleEquiv) cycleLaw 0 1 0=0 := by
  constructor <;> rw [seedKraus_entry (permutationGrand cycleEquiv)
    (permutationSlots cycleEquiv) cycleLaw] <;>
    norm_num [permutationGrand,cycleEquiv,cycle,h01,h02,h10,h12,h20,h21]

example : weightedMap (permutationSource cycleEquiv) cycleLaw (Matrix.single 0 0 1)=
    Matrix.single 2 2 1 := by
  ext x y
  rw [weightedMap_entry (permutationGrand cycleEquiv) (permutationSlots cycleEquiv) cycleLaw]
  fin_cases x <;> fin_cases y <;>
    norm_num [permutationGrand,cycleEquiv,cycle,Matrix.single_apply,h01,h02,h10,h12,h20,h21]

-- An off-diagonal matrix unit detects accidental measurement/dephasing too.
example : weightedMap (permutationSource cycleEquiv) cycleLaw (Matrix.single 0 1 1)=
    Matrix.single 2 0 1 := by
  ext x y
  rw [weightedMap_entry (permutationGrand cycleEquiv) (permutationSlots cycleEquiv) cycleLaw]
  fin_cases x <;> fin_cases y <;>
    norm_num [permutationGrand,cycleEquiv,cycle,Matrix.single_apply,h01,h02,h10,h12,h20,h21]

example : weightedMap (permutationSource cycleEquiv) cycleLaw (Matrix.single 0 1 1) 1 2=0 := by
  rw [weightedMap_entry (permutationGrand cycleEquiv) (permutationSlots cycleEquiv) cycleLaw]
  norm_num [permutationGrand,cycleEquiv,cycle,Matrix.single_apply,h01,h02,h10,h12,h20,h21]

private def swapFixed (x : Fin 3) : Fin 3 := if x=0 then 1 else if x=1 then 0 else 2
private def swapFixedEquiv : Equiv.Perm (Fin 3) where
  toFun := swapFixed
  invFun := swapFixed
  left_inv := by intro x; fin_cases x <;> decide
  right_inv := by intro x; fin_cases x <;> decide

private noncomputable def unequalLaw : StationaryLaw (permutationSource swapFixedEquiv) where
  prob := fun x => if x=2 then 1/2 else 1/4
  positive := by intro x; split_ifs <;> norm_num
  normalized := by norm_num [Fin.sum_univ_succ,h02,h12]
  stationary := by
    intro a
    fin_cases a <;> norm_num [permutationSource,swapFixedEquiv,swapFixed,Fin.sum_univ_succ,h01,h02,h10,h12,h20,h21]

example : unequalLaw.prob 0=1/4 ∧ unequalLaw.prob 1=1/4 ∧
    unequalLaw.prob 2=1/2 ∧ unequalLaw.prob 0≠unequalLaw.prob 2 := by
  norm_num [unequalLaw,h02,h12]

-- Coherence between cycles with different stationary masses is retained at +1.
example : weightedMap (permutationSource swapFixedEquiv) unequalLaw (Matrix.single 0 2 1)=
    Matrix.single 1 2 1 := by
  ext x y
  rw [weightedMap_entry (permutationGrand swapFixedEquiv) (permutationSlots swapFixedEquiv) unequalLaw]
  fin_cases x <;> fin_cases y <;>
    norm_num [permutationGrand,swapFixedEquiv,swapFixed,Matrix.single_apply,h01,h02,h10,h12,h20,h21]

-- Full source signatures: no density, realness, uniform-law or mixing premise.
example {n : ℕ} {S : CouplingSource (Fin n)} (G : GrandRepresentation S 1)
    (π : StationaryLaw S) (X : Matrix (Fin n) (Fin n) ℂ) :
    weightedMap S π X=seedKraus G π 0*X*(seedKraus G π 0).conjTranspose :=
  weightedMap_conjugate G π X

example {n : ℕ} {S : CouplingSource (Fin n)} (G : GrandRepresentation S 1)
    (P : WeightedGrandSlots G 1) (π : StationaryLaw S) (ψ : Fin n → ℂ) :
    seedKraus G π 0 *ᵥ ψ=fun x => ψ (G.image 0 x) :=
  seedKraus_mulVec G P π ψ

example {n : ℕ} {S : CouplingSource (Fin n)} (G : GrandRepresentation S 1)
    (P : WeightedGrandSlots G 1) (π : StationaryLaw S) (a : Fin n) :
    seedKraus G π 0 *ᵥ Qatlib.Foundations.PureStateMath.Ket a=Qatlib.Foundations.PureStateMath.Ket ((imageEquiv G P).symm a) :=
  seedKraus_basis G P π a

-- These consumers retain the actual copy/scanner/SWAP word, its original
-- source, every physical output row, and a fixed clean auxiliary encoding.
example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre) (bg : Reg L) :
    (GrandSingletonWord.inputFrame (n:=n) image pre e bg).conjTranspose *
        GrandSingletonWord.inputFrame (n:=n) image pre e bg=1 :=
  GrandSingletonWord.inputFrame_gram image pre e bg hMatch.state_capacity

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre) (bg : Reg L) (x : Fin n) :
    ApplyGate (finiteCodeWordMatrix L (GrandSingletonWord.word image pre e))
      (Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg (G.image 0 x))) =
      Qatlib.Foundations.PureStateMath.Ket (GrandSingletonWord.inputBasis image pre e bg x) :=
  GrandSingletonWord.basis_image image pre e G P hMatch bg x

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre) (π : StationaryLaw S) (bg : Reg L) :
    relabelGate (bitVecEquiv L) (finiteCodeWordMatrix L (GrandSingletonWord.word image pre e)) *
        GrandSingletonWord.inputFrame (n:=n) image pre e bg =
      GrandSingletonWord.inputFrame (n:=n) image pre e bg * seedKraus G π 0 :=
  GrandSingletonWord.intertwine image pre e G P hMatch π bg

example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre) (π : StationaryLaw S)
    (bg : Reg L) (q : ℕ) (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let E := GrandSingletonWord.inputFrame (n:=n) image pre e bg ⊗ₖ (1 : Operator q)
    tensorLeft (labelQuantumMap (labelPrepend (N:=L) (GrandSingletonWord.word image pre e) (.halt false)))
        (E*X*E.conjTranspose) =
      E*tensorLeft (weightedMap S π) X*E.conjTranspose :=
  GrandSingletonWord.raw_reference image pre e G P hMatch π bg q X

-- In particular, the reference type is allowed to be empty.
example {n m L : ℕ} {S : CouplingSource (Fin n)}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L)
    (G : GrandRepresentation S 1) (P : WeightedGrandSlots G 1)
    (hMatch : GrandDAGScan.MatchesLookup G P.lookup image pre) (π : StationaryLaw S)
    (bg : Reg L) (X : Matrix (Fin n × Fin 0) (Fin n × Fin 0) ℂ) :
    let E := GrandSingletonWord.inputFrame (n:=n) image pre e bg ⊗ₖ (1 : Operator 0)
    tensorLeft (labelQuantumMap (labelPrepend (N:=L) (GrandSingletonWord.word image pre e) (.halt false)))
        (E*X*E.conjTranspose) =
      E*tensorLeft (weightedMap S π) X*E.conjTranspose :=
  GrandSingletonWord.raw_reference image pre e G P hMatch π bg 0 X

example {m L : ℕ}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L) :
    finiteWordLegal L (GrandSingletonWord.word image pre e)=true ∧
      QueryCount (finiteCodeCircuit L (GrandSingletonWord.word image pre e))=0 ∧
      GateCount (finiteCodeCircuit L (GrandSingletonWord.word image pre e))=
        (GrandSingletonWord.word image pre e).length ∧
      (GrandSingletonWord.word image pre e).length ≤
        30*(pre.nodes+(GrandDAGScan.block image pre).nodes)+5*m :=
  GrandSingletonWord.resources image pre e

example {m L : ℕ}
    (image : GrandDAGBlock (m+0) (Fin m)) (pre : GrandDAGScan.Preimage m 0 0)
    (e : GrandDAGWord.Wires m 0 0 pre.nodes (GrandDAGScan.block image pre).nodes ↪ Fin L) :
    ∀ ψ t, t ∈ observedTraces 1
      (labelPrepend (N:=L) (GrandSingletonWord.word image pre e) (.halt false)) ψ →
      t.queries=0 ∧ t.gates=(GrandSingletonWord.word image pre e).length ∧ t.measurements=0 :=
  GrandSingletonWord.path_resources image pre e

end Tests.CouplingCPSingletonSource
