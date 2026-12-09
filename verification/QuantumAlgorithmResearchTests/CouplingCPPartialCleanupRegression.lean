import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanWeightedSource
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGWordExecution
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGPartialWord
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGWordFrame
import QuantumAlgorithmResearch.CouplingCPCharacterization.WeightedGrandFrame
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCleanupLayout
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanWeightedCleanup
import QuantumAlgorithmResearchTests.CouplingCPGrandDAGScanRegression
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Actual partial-list copy/scanner cleanup, with an original zero seed
whose finite probability is positive. The rank register is empty: the seed
is retained, and its future TREE target wire must not be cleared as rank.
Invalid raw values are tested separately from valid-support cleanup. The
identity source is a local semantic witness, not a mixing-speed claim. -/
namespace Qatlib.CouplingCPPartialCleanupRegression
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open GrandDAGScan
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

private noncomputable abbrev S := Tests.CouplingCPGrandDAGScan.wordFixtureSource
private noncomputable def G : GrandRepresentation S 2 where
  probability := fun r => if r.val=0 then 1 else 0
  nonneg := by intro r; split_ifs <;> norm_num
  normalized := by simp
  image := fun r x => if r.val=0 then x else 0
  coupling_eq := by
    intro a b x y
    rw [Tests.CouplingCPGrandDAGScan.wordFixtureCoupling]
    simp [Fin.sum_univ_two,eq_comm]

private def lookup (a r : Fin 2) (_j : Fin 1) : Option (Fin 2) :=
  if r.val=0 then some a else if a.val=0 then some 0 else none
private noncomputable def P : WeightedGrandSlots G 1 where
  lookup := lookup
  sound := by
    intro a r j x h
    fin_cases a <;> fin_cases r <;> fin_cases j <;> fin_cases x
    all_goals simp_all [lookup,G]
  nodup := by
    intro _a _r j k _x _hj _hk
    exact (Fin.eq_zero j).trans (Fin.eq_zero k).symm
  complete_pos := by
    intro r hr x
    have hz : r=0 := by
      by_contra hn
      have hh : G.probability r=0 := by simp [G,hn]
      rw [hh] at hr
      exact (lt_irrefl 0) hr
    refine ⟨0,?_⟩
    simp [lookup,G,hz]

private noncomputable def law : StationaryLaw S where
  prob := fun _ => 1/2
  positive := by intro x; norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  stationary := by
    intro a
    change (∑ x : Fin 2, (if a=x then 1 else 0)*(1/2 : ℝ))=1/2
    simp

-- image(x,r)=x AND NOT r; pre(a,r) returns raw a with flag NOT(a AND r).
private def im : GrandDAGBlock 2 (Fin 1) :=
  ⟨2,Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.neg 1) |>.snoc (.conj 0 2),![3]⟩
private def pre : Preimage 1 1 0 :=
  ⟨2,Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.conj 0 1) |>.snoc (.neg 2),![3,0]⟩
private def prob : GrandDAGBlock 1 (Fin 8) :=
  ⟨3,Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true) |>.snoc (.constant false) |>.snoc (.neg 0),
    ![1,3,3,2,2,2,2,1]⟩
private def ratio : GrandDAGBlock 2 (Fin 8) :=
  ⟨2,Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true) |>.snoc (.constant false),![2,3,3,3,2,3,3,3]⟩
private def D := GrandDAGCounts.fields (b:=1) (B:=4) 2 2 prob ratio
private theorem dprob : D.probability 1=(1,8) := by decide +kernel

example : G.probability 1=0 ∧ 0 < D.probabilityValue 1 := by
  refine ⟨rfl,?_⟩
  rw [GrandNumericalFields.probabilityValue,dprob]
  norm_num
example : ∀ j : Fin 1, P.lookup 0 1 j≠some 1 := by
  intro j
  rw [Fin.eq_zero j]
  decide

private theorem flag (a r : Fin 2) (j : Fin 1) :
    pre.value (sourcePreInput (b:=1) (R:=1) (J:=0) a r j) 0=(P.lookup a r j).isSome := by
  fin_cases a <;> fin_cases r <;> fin_cases j <;> decide
private theorem raw (a r : Fin 2) (j : Fin 1) (x : Fin 2)
    (h : P.lookup a r j=some x) (i : Fin 1) :
    pre.value (sourcePreInput (b:=1) (R:=1) (J:=0) a r j) i.succ=bits 1 x.val i := by
  fin_cases a <;> fin_cases r <;> fin_cases j <;> fin_cases x <;> fin_cases i
  all_goals simp_all [P,lookup]
  all_goals decide

private theorem fixtureMatches : MatchesLookup (b:=1) (R:=1) (J:=0) G P.lookup im pre where
  state_capacity := by decide
  seed_capacity := by decide
  image_value := by
    intro r x i
    fin_cases r <;> fin_cases x <;> fin_cases i <;> decide
  pre_flag := flag
  pre_raw := raw

private abbrev Wires := GrandDAGWord.Wires 1 0 1 pre.nodes (block (b:=1) (R:=1) (J:=0) im pre).nodes

-- No positivity premise: the numerically active original-zero seed is retained.
private theorem valid_zero {L : ℕ} (e : Wires ↪ Fin L) (bg : Reg L) :
    ApplyGate (finiteCodeWordMatrix L (GrandDAGWord.code (b:=1) (R:=1) (J:=0) im pre e))
      (Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg (bits 1 0) (bits 0 0) (bits 1 1) (fun _ => false)))=
      Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg (fun _ => false) (fun _ => false) (bits 1 1) (bits 1 0)) :=
  GrandDAGWord.basis_source_partial (b:=1) (R:=1) (J:=0) im pre G P.toPartialGrandSlots fixtureMatches e bg
    0 1 0 0 rfl

example {L : ℕ} (e : Wires ↪ Fin L) (bg : Reg L) :
    ApplyGate (finiteCodeWordMatrix L (GrandDAGWord.code (b:=1) (R:=1) (J:=0) im pre e))
      (Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg (bits 1 1) (bits 0 0) (bits 1 0) (fun _ => false)))=
      Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg (fun _ => false) (fun _ => false) (bits 1 0) (bits 1 1)) := by
  exact GrandDAGWord.basis_source_partial (b:=1) (R:=1) (J:=0) im pre G P.toPartialGrandSlots fixtureMatches e bg
    1 0 0 1 rfl

example {L : ℕ} (e : Wires ↪ Fin L) (bg : Reg L) :
    ApplyGate (finiteCodeWordMatrix L (GrandDAGWord.code (b:=1) (R:=1) (J:=0) im pre e))
      (Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg (bits 1 0) (bits 0 0) (bits 1 1) (fun _ => false)))=
      Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg (fun _ => false) (fun _ => false) (bits 1 1) (bits 1 0)) := by
  exact valid_zero e bg

-- This raw branch is invalid and its old bit really remains one after the same word.
example : P.lookup 1 1 0=none := rfl
private theorem invalid_raw {L : ℕ} (e : Wires ↪ Fin L) (bg : Reg L) :
    ApplyGate (finiteCodeWordMatrix L (GrandDAGWord.code (b:=1) (R:=1) (J:=0) im pre e))
      (Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg (bits 1 1) (bits 0 0) (bits 1 1) (fun _ => false)))=
      Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg (bits 1 1) (fun _ => false) (bits 1 1) (bits 1 1)) := by
  have hx : (fun i : Fin 1 => false ^^ pre.value
      (GrandDAGWord.copyInput (bits 1 1) (bits 0 0) (bits 1 1)) i.succ)=bits 1 1 := by
    funext i
    fin_cases i
    decide
  have ha : (fun i : Fin 1 => bits 1 1 i ^^ im.value
      (Fin.addCases (m:=1) (n:=1) (bits 1 1) (bits 1 1)) i)=bits 1 1 := by
    funext i
    fin_cases i
    decide
  have hj : (fun i : Fin 0 => bits 0 0 i ^^ scanBit im pre
      (Fin.addCases (m:=1) (n:=1) (bits 1 1) (bits 1 1)) i)=
      (fun _ => false) := by
    funext i
    exact Fin.elim0 i
  simpa only [hx,ha,hj] using GrandDAGWord.basis_raw (b:=1) (R:=1) (J:=0) im pre e bg
    (bits 1 1) (bits 0 0) (bits 1 1) (fun _ => false)

example {L : ℕ} (e : Wires ↪ Fin L) (bg : Reg L) :
    ApplyGate (finiteCodeWordMatrix L (GrandDAGWord.code (b:=1) (R:=1) (J:=0) im pre e))
      (Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg (bits 1 1) (bits 0 0) (bits 1 1) (fun _ => false)))≠
      Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e bg (fun _ => false) (fun _ => false) (bits 1 1) (bits 1 1)) := by
  rw [invalid_raw]
  have hn : GrandDAGWord.state e bg (bits 1 1) (fun _ => false) (bits 1 1) (bits 1 1)≠
      GrandDAGWord.state e bg (fun _ => false) (fun _ => false) (bits 1 1) (bits 1 1) := by
    intro hh
    have he := congrFun hh (e (.inl (.inl (.inl (0 : Fin 1)))))
    rw [GrandDAGWord.state_read,GrandDAGWord.state_read] at he
    change true=false at he
    cases he
  intro hh
  have he := congrFun hh (GrandDAGWord.state e bg (bits 1 1) (fun _ => false) (bits 1 1) (bits 1 1))
  simp [Qatlib.Foundations.PureStateMath.Ket,hn] at he

-- Arbitrary complex coherent families retain their coefficients and outside states.
example {L : ℕ} (e : Wires ↪ Fin L) (T : Type) [Fintype T] (bg : T → Reg L) (amplitude : T → ℂ)
    (a r x : T → Fin 2) (j : T → Fin 1) (hj : ∀ t, P.lookup (a t) (r t) (j t)=some (x t)) :
    ApplyGate (finiteCodeWordMatrix L (GrandDAGWord.code (b:=1) (R:=1) (J:=0) im pre e))
      (∑ t,amplitude t • Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e (bg t)
        (bits 1 (a t).val) (bits 0 (j t).val) (bits 1 (r t).val) (fun _ => false)))=
      ∑ t,amplitude t • Qatlib.Foundations.PureStateMath.Ket (GrandDAGWord.state e (bg t)
        (fun _ => false) (fun _ => false) (bits 1 (r t).val) (bits 1 (x t).val)) := by
  exact GrandDAGWord.coherent_partial (b:=1) (R:=1) (J:=0) im pre G P.toPartialGrandSlots fixtureMatches
    e T bg amplitude a r j x hj

-- Original coefficients of this partial fixture reach the original grand Kraus stack.
example {L : ℕ} (e : Wires ↪ Fin L) (bg : Reg L) :
    finiteCodeWordMatrix L (GrandDAGWord.code (b:=1) (R:=1) (J:=0) im pre e)*
      GrandDAGWord.before (n:=2) (κ:=2) (b:=1) (R:=1) (J:=0) im pre e bg*
      FiniteWeights.columnFrame (fun a i =>
        (Real.sqrt (WeightedGrandSlots.originalSlotWeight G law P a i) : ℂ))=
      GrandDAGWord.after (n:=2) (κ:=2) (b:=1) (R:=1) (J:=0) im pre e bg*grandKrausStack G law := by
  exact WeightedGrandFrame.original_frame_weighted (b:=1) (R:=1) (J:=0) im pre G law P fixtureMatches e bg

-- J=0 means the physical target is a seed bit, not a rank bit to erase.
example (c b : ℕ) (hb : 0 < b) (g : GrandDAGBlock 1 (Fin (RegisteredScanMass.slots 0*c)))
    (Kp Ks : ℕ) :
    RegisteredScanCleanupLayout.wires g b hb (by decide : 1+0=0+1) Kp Ks
      (.inl (.inr (.inl (0 : Fin 1))))=
      ((RegisteredScanLayer.targetWire c 0 b hb).castAdd (1+g.nodes)).castAdd
        (RegisteredScanCleanupLayout.Fresh 1 Kp Ks) := by
  rw [RegisteredScanCleanupLayout.wires_seed]
  change ((RegisteredScanSourceBits.labelWire c 0 b hb 0).castAdd (1+g.nodes)).castAdd
    (RegisteredScanCleanupLayout.Fresh 1 Kp Ks)=_
  rw [RegisteredScanSourceBits.labelWire_zero]

-- Primitive promises give the retained-old rectangular error with no factor in n.
example {Ref : Type} [Fintype Ref] [DecidableEq Ref] {n κ s : ℕ} {Src : CouplingSource (Fin n)}
    (G' : GrandRepresentation Src κ) (π : StationaryLaw Src) (P' : WeightedGrandSlots G' s)
    (D' : GrandNumericalFields n κ)
    (hp : ∀ r, 0 < (D'.probability r).2) (hd : ∀ x a, 0 < (D'.ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r, |D'.probabilityValue r-G'.probability r| ≤ ep)
    (hre : ∀ x a, |D'.ratioValue x a-π.prob x/π.prob a| ≤ er)
    (scale : ℕ) (hscale : 0 < scale)
    (hsmall : ((κ*s : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ)) < 1) :
    let W := FiniteWeights.columnFrame (fun a i =>
      (Real.sqrt (LookupGrandWeights.normalizedSlot P'.lookup D' scale a i) : ℂ))
    let V := FiniteWeights.columnFrame (fun a i =>
      (Real.sqrt (WeightedGrandSlots.originalSlotWeight G' π P' a i) : ℂ))
    ‖(W-V) ⊗ₖ (1 : Matrix Ref Ref ℂ)‖ ≤
      Real.sqrt (2*((κ*s : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ))) := by
  exact WeightedGrandFrame.primitive_reference_error G' π P' D' hp hd C ep er hC0 hep her hC hpe hre
    scale hscale hsmall

-- The same physical copy/scanner carries those finite counts to the original Kraus target.
example {Ref : Type} [Fintype Ref] [DecidableEq Ref] {n κ m R J L : ℕ}
    {Src : CouplingSource (Fin n)} (image : GrandDAGBlock (m+R) (Fin m)) (pr : Preimage m R J)
    (G' : GrandRepresentation Src κ) (π : StationaryLaw Src) (P' : WeightedGrandSlots G' (2^J))
    (h : MatchesLookup G' P'.lookup image pr)
    (e : GrandDAGWord.Wires m J R pr.nodes (block image pr).nodes ↪ Fin L) (bg : Reg L)
    (D' : GrandNumericalFields n κ)
    (hp : ∀ r, 0 < (D'.probability r).2) (hd : ∀ x a, 0 < (D'.ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r, |D'.probabilityValue r-G'.probability r| ≤ ep)
    (hre : ∀ x a, |D'.ratioValue x a-π.prob x/π.prob a| ≤ er)
    (scale : ℕ) (hscale : 0 < scale)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ)) < 1) :
    let W := FiniteWeights.columnFrame (fun a i =>
      (Real.sqrt (LookupGrandWeights.normalizedSlot P'.lookup D' scale a i) : ℂ))
    ‖((finiteCodeWordMatrix L (GrandDAGWord.code image pr e)*
        GrandDAGWord.before (n:=n) (κ:=κ) image pr e bg*W-
      GrandDAGWord.after (n:=n) (κ:=κ) image pr e bg*grandKrausStack G' π) ⊗ₖ
      (1 : Matrix Ref Ref ℂ))‖ ≤
      Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/(scale : ℝ))) := by
  exact WeightedGrandFrame.cleanup_reference_error image pr G' π P' h e bg D' hp hd
    C ep er hC0 hep her hC hpe hre scale hscale hsmall

-- Same emitted count/scan/paid-adjoint/copy/scanner word: resources and original
-- Kraus error on all physical rows. This is not an observed or iterated channel.
example {Ref : Type} [Fintype Ref] [DecidableEq Ref] {m B R J p n κ : ℕ}
    {Src : CouplingSource (Fin n)} (G' : GrandRepresentation Src κ) (π : StationaryLaw Src)
    (P' : WeightedGrandSlots G' (2^J))
    (image : GrandDAGBlock (m+R) (Fin m)) (pr : Preimage m R J)
    (hMatch : MatchesLookup G' P'.lookup image pr)
    (pb : GrandDAGBlock R (Fin (2*B))) (rt : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
    (hp : ∀ r : Fin κ, 0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ pb rt).probability r).2)
    (hd : ∀ x a : Fin n, 0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ pb rt).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC : ∀ x a : Fin n, π.prob x/π.prob a ≤ C)
    (hpe : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ pb rt).probabilityValue r-G'.probability r| ≤ ep)
    (hre : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ pb rt).ratioValue x a-π.prob x/π.prob a| ≤ er)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) < 1)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) :
    let g := RegisteredScanSourceBank.leafArray κ pr pb rt k hB hcap
    let L := RegisteredScanCleanupLayout.Width g b hb pr.nodes (block image pr).nodes
    let e := RegisteredScanCleanupLayout.wires g b hb hcap pr.nodes (block image pr).nodes
    let w := RegisteredScanPartialCleanup.word g image pr b hb hcap
    finiteWordLegal L w=true ∧
    QueryCount (finiteCodeCircuit L w)=0 ∧
    GateCount (finiteCodeCircuit L w) ≤
      2*(30*g.nodes+RegisteredScanMass.slots p*(k+1))+
        (p+1)*RegisteredScanDepth.stageGateBound (k+1) p b+2*p+
        (30*(pr.nodes+(block image pr).nodes)+2*m+J) ∧
    ‖((finiteCodeWordMatrix L w*
        (RegisteredScanPartialCleanup.inputColumns g image pr b hb*CountTree.stateColumns m n)-
      GrandDAGWord.after (n:=n) (κ:=κ) image pr e (fun _ => false)*grandKrausStack G' π) ⊗ₖ
        (1 : Matrix Ref Ref ℂ))‖ ≤
      12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ)+
        Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))) := by
  dsimp only
  have hr := RegisteredScanPartialCleanup.resources
    (RegisteredScanSourceBank.leafArray κ pr pb rt k hB hcap) image pr b hb hcap
  refine ⟨hr.1,hr.2.1,?_,?_⟩
  · exact RegisteredScanPartialCleanup.gate_bound
      (RegisteredScanSourceBank.leafArray κ pr pb rt k hB hcap) image pr b hb hcap
  · exact RegisteredScanWeightedCleanup.original_reference G' π P' image pr hMatch pb rt k hB hcap
      hp hd C ep er hC0 hep her hC hpe hre hsmall b hb hb2

end Qatlib.CouplingCPPartialCleanupRegression
