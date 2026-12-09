import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredSourceRepeat
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSource.DenseHistoryOracleWord
open Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! A real two-seed reset source, actual pre/image/numeric DAGs, same physical
word and original Kraus target. Counts do not remove RR failure outputs.
The nonuniform reset/swap source has E01→E10/2; extra old/rank tags
kill this output coherence and are separate negative controls. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace Tests.CouplingCPRegisteredSourceObserved
open Matrix QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.CountTree
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.CountTree.Cleanup
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
private def f (r x : Fin 2) : Fin 2 := if r=0 then 0 else 1-x
private noncomputable def S : CouplingSource (Fin 2) where
  kernel := fun a x => (if a=0 then 1/2 else 0)+(if a=1-x then 1/2 else 0)
  coupling := fun a b x y => (if a=0 ∧ b=0 then 1/2 else 0)+
    (if a=1-x ∧ b=1-y then 1/2 else 0)
  nonneg := by intros; split_ifs <;> norm_num
  stochastic := by intro x; fin_cases x <;> norm_num [Fin.sum_univ_succ]
  marginal_left := by intro a x y; fin_cases a <;> fin_cases x <;> fin_cases y <;> norm_num [Fin.sum_univ_succ]
  marginal_right := by intro b x y; fin_cases b <;> fin_cases x <;> fin_cases y <;> norm_num [Fin.sum_univ_succ]
  absorbing := by intro a b x; fin_cases a <;> fin_cases b <;> fin_cases x <;> norm_num
  symmetric := by intro a b x y; fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> norm_num
private noncomputable def law : StationaryLaw S where
  prob := fun x => if x=0 then 2/3 else 1/3
  positive := by intro x; fin_cases x <;> norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  stationary := by intro a; fin_cases a <;> norm_num [S,Fin.sum_univ_succ]
private noncomputable def G : GrandRepresentation S 2 where
  probability := fun _ => 1/2
  nonneg := by intro; norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  image := f
  coupling_eq := by
    intro a b x y
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> norm_num [S,f,Fin.sum_univ_succ]
private noncomputable def P : GrandSlots G 2 where
  lookup := fun a r j => if f r j=a then some j else none
  sound := by
    intro a r j x h
    split_ifs at h with hf
    have hj:=Option.some.inj h
    subst x
    exact hf
  complete := by
    intro r x
    change ∃! j : Fin 2, (if f r j=f r x then some j else none)=some x
    refine ⟨x,by simp,?_⟩
    intro j hj
    split_ifs at hj with h
    exact Option.some.inj hj
private def image : GrandDAGBlock 2 (Fin 1) :=
  ⟨2,(Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.neg 0)).snoc (.conj 1 2),fun _ => 3⟩
private def pre : Preimage 1 1 1 :=
  ⟨4,(((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.neg 2)).snoc (.conj 1 3)).snoc (.xor 0 4)).snoc (.neg 5),![6,2]⟩
private theorem sourceMatches : Matches G P image pre where
  state_capacity := by decide
  seed_capacity := by decide
  image_value := by intro r x i; fin_cases r <;> fin_cases x <;> fin_cases i <;> decide
  pre_flag := by intro a r j; fin_cases a <;> fin_cases r <;> fin_cases j <;> decide
  pre_raw := by
    intro a r j x h i
    fin_cases i
    fin_cases a <;> fin_cases r <;> fin_cases j <;> fin_cases x <;> simp_all [P,f] <;> decide
private def prob : GrandDAGBlock 1 (Fin 4) :=
  ⟨2,(Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant false)).snoc (.constant true),![2,1,1,2]⟩
private def ratio : GrandDAGBlock 2 (Fin 4) :=
  ⟨6,(((((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.neg 0)).snoc (.neg 1)).snoc (.conj 1 2)).snoc (.conj 0 3)).snoc (.neg 4)).snoc (.neg 5),![6,4,7,5]⟩
private noncomputable abbrev D := GrandDAGCounts.fields (b:=1) (B:=2) 2 2 prob ratio
private theorem probs (r : Fin 2) : D.probability r=(1,2) := by fin_cases r <;> decide
private theorem ratios (x a : Fin 2) : D.ratio x a=
    if x=0 ∧ a=1 then (2,1) else if x=1 ∧ a=0 then (1,2) else (1,1) := by
  fin_cases x <;> fin_cases a <;> decide
private theorem hp (r : Fin 2) : 0<(D.probability r).2 := by rw [probs]; decide
private theorem hd (x a : Fin 2) : 0<(D.ratio x a).2 := by
  rw [ratios]; split_ifs <;> decide
private theorem hC (x a : Fin 2) : law.prob x/law.prob a≤2 := by
  fin_cases x <;> fin_cases a <;> norm_num [law]
private theorem hpe (r : Fin 2) : |D.probabilityValue r-G.probability r|≤0 := by
  unfold GrandNumericalFields.probabilityValue
  rw [probs]
  norm_num [G]
private theorem hre (x a : Fin 2) : |D.ratioValue x a-law.prob x/law.prob a|≤0 := by
  unfold GrandNumericalFields.ratioValue
  rw [ratios]
  fin_cases x <;> fin_cases a <;> norm_num [law]

-- The original off-diagonal survives, reverses its system indices, and has mass 1/2.
example : weightedMap S law (Matrix.single 0 1 1) 1 0=(1/2 : ℂ) := by
  have h0:=sourceAmplitude_ne_zero law (0 : Fin 2)
  have h1:=sourceAmplitude_ne_zero law (1 : Fin 2)
  simp [weightedMap,weightedLift,S,Fin.sum_univ_succ,Matrix.single]
  field_simp [h0,h1]

example : weightedMap S law (Matrix.single 0 1 1)=(1/2 : ℂ) • Matrix.single 1 0 1 := by
  have h0:=sourceAmplitude_ne_zero law (0 : Fin 2)
  have h1:=sourceAmplitude_ne_zero law (1 : Fin 2)
  ext x y
  fin_cases x <;> fin_cases y <;>
    simp [weightedMap,weightedLift,S,Fin.sum_univ_succ,Matrix.single]
  field_simp [h0,h1]

-- Actual source counts include scale itself; k+1 bits are essential.
example (a r j : Fin 2) : GrandDAGCounts.sourceCount (b:=1) (R:=1) (J:=1) (B:=2) 2 prob ratio 4 G P a (r,j)=
    (if a=0 then (if r=0 then (if j=0 then 8 else 4) else (if j=0 then 0 else 4))
      else (if r=0 then 0 else (if j=0 then 16 else 0))) := by
  fin_cases a <;> fin_cases r <;> fin_cases j <;> decide

-- Keeping the old source as an extra measured environment tag kills E01.
private noncomputable def oldTagged (p : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun x a => if a=p.2 then seedKraus G law p.1 x a else 0
example : (∑ p, oldTagged p*Matrix.single 0 1 1*(oldTagged p).conjTranspose)=0 := by
  ext x y
  simp [oldTagged,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single,Fintype.sum_prod_type,
    Fin.sum_univ_succ]

-- Here rank j is x; recording it before erasure likewise destroys E10.
private noncomputable def rankTagged (p : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun x a => if x=p.2 then seedKraus G law p.1 x a else 0
example : (∑ p, rankTagged p*Matrix.single 0 1 1*(rankTagged p).conjTranspose : Matrix (Fin 2) (Fin 2) ℂ) 1 0=0 := by
  simp [rankTagged,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single,Fintype.sum_prod_type,
    Fin.sum_univ_succ]

attribute [local irreducible] Source.fourArray fullWord CountTree.word GrandDAGScan.block GrandDAGWord.code
  countLoad RegisteredTree.twoDepthWord CountTree.Observed.program
  GrandReturned.swapWord CountTree.Returned.repeatedProgram CountTree.Cleanup.wires

-- Literal complete physical raw/reference endpoint, from original primitive inputs.
example (b : ℕ) (hb : 0<b) (hb2 : 2≤b) (q : ℕ)
    (X : Matrix (Fin 2 × Fin q) (Fin 2 × Fin q) ℂ) :
    let d:=Source.fourArray (B:=2) 2 pre prob ratio 4 (by decide) (by decide)
    let e:=wires (m:=1) (c:=5) d b hb (R:=1) (J:=1) (by decide) pre.nodes (block image pre).nodes
    let I:=CountTree.Observed.inputFrame (m:=1) (c:=5) d b hb pre.nodes (block image pre).nodes 2 ⊗ₖ (1 : Operator q)
    let E:=GrandObserved.outputEmbedding (m:=1) (J:=1) (R:=1) (n:=2) e (fun _ => false) ⊗ₖ (1 : Operator q)
    Matrix.traceNorm
      (tensorLeft (QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.labelQuantumMap
        (CountTree.Observed.program (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide)))
          (I*X*I.conjTranspose)-E*tensorLeft (weightedMap S law) X*E.conjTranspose)/2≤
      (24/((2^b : ℕ) : ℝ)+Real.sqrt (2*((2*2^1 : ℕ) : ℝ)*((2 : ℝ)*0+0+0*0+1/((2^4 : ℕ) : ℝ))))*
        Matrix.traceNorm X :=
  CountTree.Observed.original_raw_reference (m:=1) (R:=1) (J:=1) (B:=2) (n:=2) (κ:=2)
    G P image pre prob ratio 4 (by decide) (by decide) law sourceMatches hp hd 2 0 0
    (by norm_num) (by norm_num) (by norm_num) hC hpe hre (by norm_num) b hb hb2 q X

example (d : GrandDAGBlock 1 (Fin (4*5))) (b : ℕ) (hb : 0<b) :
    observedWellFormed (CountTree.Observed.program (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide)) ∧
      ∀ ψ t, t ∈ observedTraces 1 (CountTree.Observed.program (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide)) ψ →
        t.queries=0 ∧ t.gates≤(fullWord (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide)).length+1 ∧
          t.measurements≤1 :=
  CountTree.Observed.program_resources (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide)

-- The paid physical swap returns to the SAME original input frame; it is not a decoder.
example (d : GrandDAGBlock 1 (Fin (4*5))) (b : ℕ) (hb : 0<b) :
    relabelGate (bitVecEquiv _) (finiteCodeWordMatrix _
      (GrandReturned.swapWord (wires (m:=1) (c:=5) (R:=1) (J:=1) d b hb (by decide) pre.nodes (block image pre).nodes))) *
      GrandObserved.outputEmbedding (n:=2)
        (wires (m:=1) (c:=5) (R:=1) (J:=1) d b hb (by decide) pre.nodes (block image pre).nodes) (fun _=>false)=
      CountTree.Observed.inputFrame d b hb pre.nodes (block image pre).nodes 2 :=
  CountTree.Returned.swap_returns_input (m:=1) (R:=1) (J:=1) d b hb (by decide) pre.nodes (block image pre).nodes 2

-- All j and q, including zero; arbitrary complex off-diagonal reference input.
example (b : ℕ) (hb : 0<b) (hb2 : 2≤b) (j q : ℕ)
    (X : Matrix (Fin 2 × Fin q) (Fin 2 × Fin q) ℂ) :
    let d:=Source.fourArray (B:=2) 2 pre prob ratio 4 (by decide) (by decide)
    let I:=CountTree.Observed.inputFrame (m:=1) (c:=5) d b hb pre.nodes (block image pre).nodes 2 ⊗ₖ (1:Operator q)
    Matrix.traceNorm
      (tensorLeft (CountTree.Returned.repeatedChannel (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide) j).map
        (I*X*I.conjTranspose)-I*((fun Y=>tensorLeft (weightedMap S law) Y)^[j]) X*I.conjTranspose)/2≤
      (j:ℝ)*(24/((2^b : ℕ) : ℝ)+Real.sqrt (2*((2*2^1:ℕ):ℝ)*((2:ℝ)*0+0+0*0+1/((2^4:ℕ):ℝ))))*
        Matrix.traceNorm X :=
  CountTree.Returned.original_raw_reference (m:=1) (R:=1) (J:=1) (B:=2) (n:=2) (κ:=2)
    G P image pre prob ratio 4 (by decide) (by decide) law sourceMatches hp hd 2 0 0
    (by norm_num) (by norm_num) (by norm_num) hC hpe hre (by norm_num) b hb hb2 j q X

example (d : GrandDAGBlock 1 (Fin (4*5))) (b : ℕ) (hb : 0<b) (j : ℕ) :
    observedWellFormed (CountTree.Returned.repeatedProgram (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide) j) ∧
      ∀ ψ t, t ∈ observedTraces 1 (CountTree.Returned.repeatedProgram (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide) j) ψ →
        t.queries=0 ∧ t.gates≤j*((fullWord (m:=1) (c:=5) (R:=1) (J:=1) d image pre b hb (by decide)).length+1+3*1) ∧
          t.measurements≤j*1 :=
  ⟨CountTree.Returned.repeatedProgram_wellFormed d image pre b hb (by decide) j,
    CountTree.Returned.repeatedProgram_resources d image pre b hb (by decide) j⟩

-- Even arbitrary dirty old/x values are swapped with phase one, with zero-bit edge case.
example {L J R Kp Ks : ℕ} (e : GrandDAGWord.Wires 0 J R Kp Ks ↪ Fin L) :
    GrandReturned.swapWord e=[] := by
  unfold GrandReturned.swapWord GrandReturned.swapList
  rfl
example {m L J R Kp Ks : ℕ} (e : GrandDAGWord.Wires m J R Kp Ks ↪ Fin L)
    (bg : Reg L) (a x : Reg m) (j : Reg J) (r : Reg R) :
    ApplyGate (finiteCodeWordMatrix L (GrandReturned.swapWord e)) (Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg a j r x))=
      Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg x j r a) := GrandReturned.swapWord_basis e bg a x j r

end Tests.CouplingCPRegisteredSourceObserved
