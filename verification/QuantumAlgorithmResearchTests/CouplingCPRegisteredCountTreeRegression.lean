import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredCountTree
import QuantumAlgorithmResearchTests.CouplingCPGrandDAGScanRegression
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSource.DenseHistoryOracleWord
open Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Actual original-source four-slot array, full physical TREE and paid inverse.
The zero-probability seed 2 has positive approximate count; it is not masked.
The identity source is a zero-gate baseline, not a channel-error separation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPRegisteredCountTree
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCounts
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.CountTree
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
private noncomputable abbrev S := Tests.CouplingCPGrandDAGScan.wordFixtureSource
private noncomputable abbrev G := Tests.CouplingCPGrandDAGScan.wordFixtureGrand
private noncomputable def P : GrandSlots G 1 where
  lookup := fun a _ _ => some a
  sound := by
    intro a r j x h
    change x=a
    exact (Option.some.inj h).symm
  complete := by
    intro r x
    refine ⟨0,rfl,?_⟩
    intro j _
    exact Subsingleton.elim _ _
private noncomputable def law : StationaryLaw S where
  prob := fun _ => 1/2
  positive := by intro; norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  stationary := by
    intro a
    change (∑ x : Fin 2, (if a=x then (1 : ℝ) else 0)*(1/2))=1/2
    simp
private def pre : Preimage 1 2 0 := ⟨1, Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true), ![3,0]⟩
private theorem flag (a : Fin 2) (r : Fin 3) (j : Fin 1) :
    pre.value (sourcePreInput (b:=1) (R:=2) (J:=0) a r j) 0=(P.lookup a r j).isSome := by rfl
private theorem raw (a : Fin 2) (r : Fin 3) (j : Fin 1) (x : Fin 2)
    (h : P.lookup a r j=some x) (i : Fin 1) :
    pre.value (sourcePreInput (b:=1) (R:=2) (J:=0) a r j) i.succ=bits 1 x.val i := by
  have hx : a=x := Option.some.inj h
  subst x
  fin_cases i
  rfl
private def prob : GrandDAGBlock 2 (Fin 6) where
  nodes := 5
  graph := ((((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant false)).snoc (.constant true)).snoc
    (.neg 0)).snoc (.neg 1)).snoc (.conj 4 5)
  out := fun i => if i.val<3 then (if i.val=0 then 4 else if i.val=1 then 6 else 2)
    else if i.val=5 then 3 else 2
private def ratio : GrandDAGBlock 2 (Fin 6) where
  nodes := 2
  graph := (Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant false)).snoc (.constant true)
  out := fun i => if i.val=0 ∨ i.val=3 then 3 else 2
private noncomputable abbrev D := fields (b:=1) (B:=3) 2 3 prob ratio
private def g := Source.fourArray (B:=3) 3 pre prob ratio 4 (by decide) (by decide)
attribute [local irreducible] g Source.fourArray CountTree.word RegisteredTree.twoDepthWord

private theorem probability (r : Fin 3) : D.probability r=
    if r=0 then (3,4) else if r=1 then (0,4) else (1,4) := by
  fin_cases r <;> decide
private theorem ratios (x a : Fin 2) : D.ratio x a=(1,1) := by
  fin_cases x <;> fin_cases a <;> decide
private theorem hp (r : Fin 3) : 0<(D.probability r).2 := by rw [probability]; split_ifs <;> decide
private theorem hd (x a : Fin 2) : 0<(D.ratio x a).2 := by rw [ratios]; decide
private theorem hC (x a : Fin 2) : law.prob x/law.prob a≤1 := by norm_num [law]
private theorem hpe (r : Fin 3) : |D.probabilityValue r-G.probability r|≤1/4 := by
  change |((min (D.probability r).1 (D.probability r).2 : ℕ) : ℝ)/(D.probability r).2-(if r=0 then 1 else 0)|≤1/4
  rw [probability]
  fin_cases r <;> norm_num
private theorem hre (x a : Fin 2) : |D.ratioValue x a-law.prob x/law.prob a|≤0 := by
  change |((D.ratio x a).1 : ℝ)/(D.ratio x a).2-law.prob x/law.prob a|≤0
  rw [ratios]
  norm_num [law]

-- Positivity is derived from primitive error, not supplied as a count promise.
example (a : Fin 2) : 0<RegisteredTree.totalMass 5 (g.value (bits 1 a.val)) := by
  simpa only [g] using Source.total_positive_of_primitive (m:=1) (B:=3) (R:=2) (J:=0) G law P pre prob ratio flag raw (by decide)
    4 (by decide) (by decide) hp hd 1 (1/4) 0 (by norm_num) (by norm_num)
    (by norm_num) hC hpe hre (by norm_num) a

private theorem leaf (a : Fin 2) (r : Fin 4) :
    RegisteredTree.leafMass 5 (g.value (bits 1 a.val)) (Source.leafIndex (R:=2) (J:=0) (by decide) (r,(0 : Fin 1)))=
      if r=0 then 12 else if r=2 then 4 else 0 := by
  have h : RegisteredTree.leafMass 5 (g.value (bits 1 a.val))
      (Source.leafIndex (R:=2) (J:=0) (by decide) (r,0))=
      sourceCount (b:=1) (B:=3) (J:=0) 3 prob ratio 4 G P a (r,0) := by
    simpa only [g] using Source.value_four_count (B:=3) (R:=2) (J:=0)
      G P pre prob ratio flag raw 4 (by decide) (by decide) a (r,0)
  refine h.trans ?_
  fin_cases r <;>
    simp only [sourceCount,GrandNumericalFields.slotCount,GrandNumericalFields.weightPair,
      probability,ratios]
  all_goals fin_cases a <;> decide

-- A positive count at original zero probability must survive the source bridge.
example (a : Fin 2) : G.probability 2=0 ∧
    RegisteredTree.leafMass 5 (g.value (bits 1 a.val)) 2=4 := by
  exact ⟨rfl,leaf a 2⟩
example (a : Fin 2) : RegisteredTree.leafMass 5 (g.value (bits 1 a.val)) 3=0 := leaf a 3

-- Same executed word, arbitrary original source/reference and all output rows.
example {R : Type} [Fintype R] [DecidableEq R] (b : ℕ) (hb : 0<b) (hb2 : 2≤b)
    (ψ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × R)) :
    ‖toEuclidean_fromVec (((finiteCodeWordMatrix (CountTree.width g b hb) (CountTree.word g b hb)*
      (inputColumns g b hb*stateColumns 1 2)-idealOutput g b hb*stateColumns 1 2) ⊗ₖ
      (1 : Matrix R R ℂ)) *ᵥ ψ)‖≤(24/((2^b : ℕ) : ℝ))*‖toEuclidean_fromVec ψ‖ := by
  exact (l2_norm_mulVec_fromVec_le _ ψ).trans
    (mul_le_mul_of_nonneg_right (encoded_reference_error g 2 b (by decide) hb hb2) (norm_nonneg _))

example (b : ℕ) (hb : 0<b) :
    (CountTree.word g b hb).length=2*(countLoad g b hb).length+
      (RegisteredTree.twoDepthWord 5 b hb).length := (word_resources g b hb).2.2.2
-- Literal terminal contract; its let-bound physical array stays compact.
example (b : ℕ) (hb : 0<b) (a : Fin 2) :
    let d:=Source.fourArray (B:=3) 3 pre prob ratio 4 (by decide) (by decide)
    let x:=d.value (bits 1 a.val)
    0<RegisteredTree.totalMass 5 x ∧
      idealOutput d b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket (bits 1 a.val)=
        ∑ p : Bool, ∑ q : Bool,
          (Real.sqrt ((sourceCount (b:=1) (B:=3) (J:=0) 3 prob ratio 4 G P a
            ((Source.leafIndex (R:=2) (J:=0) (by decide)).symm
              (if p then (if q then 3 else 2) else (if q then 1 else 0))) : ℝ)/
            RegisteredTree.totalMass 5 x) : ℂ) •
              Qatlib.Foundations.PureStateMath.Ket (pack d b hb (bits 1 a.val) (fun _ => false) p q) :=
  Source.normalized_source_column (m:=1) (B:=3) (R:=2) (J:=0)
    G law P pre prob ratio flag raw (by decide) 4 (by decide) (by decide) hp hd
    1 (1/4) 0 (by norm_num) (by norm_num) (by norm_num) hC hpe hre (by norm_num) b hb a

example (a : Fin 2) :
    (∑ i : Fin 3 × Fin 1,
      (Real.sqrt ((RegisteredTree.leafMass 5 (g.value (bits 1 a.val))
        (Source.leafIndex (R:=2) (J:=0) (by decide) (Fin.castLE (by decide) i.1,i.2)) : ℝ)/
          RegisteredTree.totalMass 5 (g.value (bits 1 a.val)))-
        Real.sqrt (originalSlotWeight G law P a i))^2)≤15/8 := by
  have h := Source.source_coefficient_error (m:=1) (B:=3) (R:=2) (J:=0)
    G law P pre prob ratio flag raw (by decide) 4 (by decide) (by decide) hp hd
    1 (1/4) 0 (by norm_num) (by norm_num) (by norm_num) hC hpe hre (by norm_num) a
  have hg : Source.fourArray (B:=3) 3 pre prob ratio 4 (by decide) (by decide) = g := by
    unfold g
    rfl
  rw [hg] at h
  norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, mul_one, one_mul,
    mul_zero, add_zero, zero_add, one_div] at h
  exact h
end Tests.CouplingCPRegisteredCountTree
