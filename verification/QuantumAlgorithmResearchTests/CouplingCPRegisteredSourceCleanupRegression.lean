import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredSourceCleanup
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSource.DenseHistoryOracleWord
open Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! A real two-seed reset source, actual pre/image/numeric DAGs, same physical
word and original Kraus target. Counts do not remove RR failure outputs.
The reset seed retains old-a, so only full physical checks test old clearing. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPRegisteredSourceCleanup
open Matrix QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.CountTree
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.CountTree.Cleanup
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
private noncomputable def S : CouplingSource (Fin 2) where
  kernel := fun _ _ => 1/2
  coupling := fun a b _ _ => if a=b then 1/2 else 0
  nonneg := by intros; split_ifs <;> norm_num
  stochastic := by intro x; norm_num [Fin.sum_univ_succ]
  marginal_left := by intro a x y; simp
  marginal_right := by intro b x y; simp
  absorbing := by intros; rfl
  symmetric := by intros; simp [eq_comm]
private noncomputable def law : StationaryLaw S where
  prob := fun _ => 1/2
  positive := by intro x; norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  stationary := by intro a; norm_num [S,Fin.sum_univ_succ]
private noncomputable def G : GrandRepresentation S 2 where
  probability := fun _ => 1/2
  nonneg := by intro; norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  image := fun r _ => r
  coupling_eq := by
    intro a b x y
    fin_cases a <;> fin_cases b <;> norm_num [S,Fin.sum_univ_succ]
private noncomputable def P : GrandSlots G 2 where
  lookup := fun a r j => if a=r then some j else none
  sound := by
    intro a r j x h
    change r=a
    split_ifs at h with ha
    exact ha.symm
  complete := by
    intro r x
    change ∃! j : Fin 2, (if r=r then some j else none)=some x
    refine ⟨x,by simp,?_⟩
    intro j hj
    simpa using hj
private def image : GrandDAGBlock 2 (Fin 1) := ⟨0,.nil,fun _ => 1⟩
private def pre : Preimage 1 1 1 :=
  ⟨2,(Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.xor 0 1)).snoc (.neg 3),![4,2]⟩
private theorem sourceMatches : Matches G P image pre where
  state_capacity := by decide
  seed_capacity := by decide
  image_value := by intro r x i; fin_cases i; rfl
  pre_flag := by intro a r j; fin_cases a <;> fin_cases r <;> fin_cases j <;> decide
  pre_raw := by
    intro a r j x h i
    fin_cases i
    fin_cases a <;> fin_cases r <;> fin_cases j <;> fin_cases x <;> simp_all [P] <;> decide
private def prob : GrandDAGBlock 1 (Fin 4) :=
  ⟨2,(Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant false)).snoc (.constant true),![2,1,1,2]⟩
private def ratio : GrandDAGBlock 2 (Fin 4) :=
  ⟨2,(Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant false)).snoc (.constant true),![3,2,3,2]⟩
private noncomputable abbrev D := GrandDAGCounts.fields (b:=1) (B:=2) 2 2 prob ratio
private theorem probs (r : Fin 2) : D.probability r=(1,2) := by fin_cases r <;> decide
private theorem ratios (x a : Fin 2) : D.ratio x a=(1,1) := by fin_cases x <;> fin_cases a <;> decide
private theorem hp (r : Fin 2) : 0<(D.probability r).2 := by rw [probs]; decide
private theorem hd (x a : Fin 2) : 0<(D.ratio x a).2 := by rw [ratios]; decide
private theorem hC (x a : Fin 2) : law.prob x/law.prob a≤1 := by norm_num [law]
private theorem hpe (r : Fin 2) : |D.probabilityValue r-G.probability r|≤0 := by
  unfold GrandNumericalFields.probabilityValue
  rw [probs]
  norm_num [G]
private theorem hre (x a : Fin 2) : |D.ratioValue x a-law.prob x/law.prob a|≤0 := by
  unfold GrandNumericalFields.ratioValue
  rw [ratios]
  norm_num [law]
attribute [local irreducible] Source.fourArray fullWord CountTree.word GrandDAGScan.block GrandDAGWord.code countLoad RegisteredTree.twoDepthWord

-- Literal complete reference type; the target is the SAME original source.
example (b : ℕ) (hb : 0<b) (hb2 : 2≤b) (q : ℕ) :
    let d:=Source.fourArray (B:=2) 2 pre prob ratio 4 (by decide) (by decide)
    let e:=wires (m:=1) (c:=5) d b hb (R:=1) (J:=1) (by decide) pre.nodes (block image pre).nodes
    let H:=appendZero (CountTree.width (m:=1) (c:=5) d b hb) (Fresh 1 pre.nodes (block image pre).nodes)
    let A:=inputColumns (m:=1) (c:=5) d b hb*stateColumns 1 2
    ‖((finiteCodeWordMatrix (Width (m:=1) (c:=5) d b hb pre.nodes (block image pre).nodes) (fullWord (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide))*(H*A)-
      GrandDAGWord.after (n:=2) (κ:=2) (b:=1) (R:=1) (J:=1) image pre e (fun _ => false)*grandKrausStack G law) ⊗ₖ
      (1 : Matrix (Fin q) (Fin q) ℂ))‖≤
      24/((2^b : ℕ) : ℝ)+Real.sqrt (2*((2*2^1 : ℕ) : ℝ)*((1 : ℝ)*0+0+0*0+1/((2^4 : ℕ) : ℝ))) :=
  original_reference (m:=1) (R:=1) (J:=1) (B:=2) (n:=2) (κ:=2) G P image pre prob ratio 4 (by decide) (by decide) law sourceMatches hp hd
    1 0 0 (by norm_num) (by norm_num) (by norm_num) hC hpe hre (by norm_num) b hb hb2 q

-- The original target sends offdiagonals to zero, not to a dephased identity.
example (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2) :
    weightedMap S law A x y=(A 0 0+A 1 1)/2 := by
  simp [weightedMap,weightedLift,sourceAmplitude,law,S,Fin.sum_univ_succ]
  ring

-- Seed and rank really occupy p and q, respectively, in this capacity.
example (d : GrandDAGBlock 1 (Fin (4*5))) (b : ℕ) (hb : 0<b) (a r j : Fin 2) :
    GrandDAGWord.state (wires (m:=1) (c:=5) d b hb (R:=1) (J:=1) (by decide) 2 3) (fun _ => false)
      (bits 1 a.val) (bits 1 j.val) (bits 1 r.val) (fun _ => false)=
      extendedPack d b hb 2 3 (bits 1 a.val) (r.val==1) (j.val==1) := by
  apply pack_state
  intro i
  fin_cases r <;> fin_cases j <;> fin_cases i <;> decide

-- R=0,J=2: both physical labels are rank bits, including the high rank bit.
example (d : GrandDAGBlock 1 (Fin (4*5))) (b : ℕ) (hb : 0<b) (a : Fin 2) (j : Fin 4) :
    GrandDAGWord.state (wires (m:=1) (c:=5) d b hb (R:=0) (J:=2) (by decide) 2 3) (fun _ => false)
      (bits 1 a.val) (bits 2 j.val) (fun _ => false) (fun _ => false)=
      extendedPack d b hb 2 3 (bits 1 a.val) (j.val.testBit 1) (j.val.testBit 0) := by
  apply pack_state
  intro i
  fin_cases j <;> fin_cases i <;> decide

example (d : GrandDAGBlock 1 (Fin (4*5))) (b : ℕ) (hb : 0<b) :
    let e:=wires (m:=1) (c:=5) d b hb (R:=1) (J:=1) (by decide) pre.nodes (block image pre).nodes
    finiteWordLegal (Width (m:=1) (c:=5) d b hb pre.nodes (block image pre).nodes) (fullWord (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide))=true ∧
    QueryCount (finiteCodeCircuit (Width (m:=1) (c:=5) d b hb pre.nodes (block image pre).nodes) (fullWord (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide)))=0 ∧
    GateCount (finiteCodeCircuit (Width (m:=1) (c:=5) d b hb pre.nodes (block image pre).nodes) (fullWord (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide)))=(fullWord (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide)).length ∧
    (fullWord (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide)).length=2*(countLoad (m:=1) (c:=5) d b hb).length+
      (RegisteredTree.twoDepthWord 5 b hb).length+(GrandDAGWord.code (b:=1) (R:=1) (J:=1) image pre e).length ∧
    (GrandDAGWord.code (b:=1) (R:=1) (J:=1) image pre e).length≤30*(pre.nodes+(block image pre).nodes)+2*1+1 :=
  full_resources (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide)
end Tests.CouplingCPRegisteredSourceCleanup
