import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanObserved
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanRepeatPrecision
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Eight encoded slots, three active seeds, and the actual MSB-prefix layout.
The high seed bit is observed; the final RR target is rank, not seed. Small
primitive graphs are reduced below, never the generated count/rotation graph.
The channel witness is id/reset0/reset1 with probabilities 1/2,1/4,1/4. -/
namespace Tests.CouplingCPScanObserved
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open Matrix QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGScan
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator

private def f (r : Fin 3) (x : Fin 2) : Fin 2 := if r=0 then x else if r=1 then 0 else 1
private noncomputable def S : CouplingSource (Fin 2) where
  kernel := fun a x => (if a=x then 1/2 else 0)+1/4
  coupling := fun a b x y => (if a=x ∧ b=y then 1/2 else 0)+
    (if a=0 ∧ b=0 then 1/4 else 0)+(if a=1 ∧ b=1 then 1/4 else 0)
  nonneg := by intros; split_ifs <;> norm_num
  stochastic := by intro x; fin_cases x <;> norm_num [Fin.sum_univ_succ]
  marginal_left := by
    intro a x y
    fin_cases a <;> fin_cases x <;> fin_cases y <;> norm_num [Fin.sum_univ_succ]
  marginal_right := by
    intro b x y
    fin_cases b <;> fin_cases x <;> fin_cases y <;> norm_num [Fin.sum_univ_succ]
  absorbing := by
    intro a b x
    fin_cases a <;> fin_cases b <;> fin_cases x <;> norm_num
  symmetric := by
    intro a b x y
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> norm_num
private noncomputable def law : StationaryLaw S where
  prob := fun _ => 1/2
  positive := by intro x; norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  stationary := by intro a; fin_cases a <;> norm_num [S,Fin.sum_univ_succ]
private noncomputable def G : GrandRepresentation S 3 where
  probability := fun r => if r=0 then 1/2 else 1/4
  nonneg := by intro r; split_ifs <;> norm_num
  normalized := by norm_num [Fin.sum_univ_succ]
  image := f
  coupling_eq := by
    intro a b x y
    have h10 : (1 : Fin 3)≠0 := by decide
    have h20 : (2 : Fin 3)≠0 := by decide
    have h21 : (2 : Fin 3)≠1 := by decide
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
      norm_num [S,f,Fin.sum_univ_succ,h10,h20,h21]
private noncomputable def P : WeightedGrandSlots G 2 where
  lookup := fun a r j => if f r j=a then some j else none
  sound := by
    intro a r j x h
    split_ifs at h with hf
    have hj := Option.some.inj h
    subst x
    exact hf
  nodup := by
    intro a r j k x hj hk
    split_ifs at hj with hf
    split_ifs at hk with hg
    exact (Option.some.inj hj).trans (Option.some.inj hk).symm
  complete_pos := by
    intro r _hr x
    exact ⟨x,by simp [G]⟩

-- x AND NOT seedLSB, OR seedMSB. Padded seed 3 is outside G.
private def image : GrandDAGBlock 3 (Fin 1) :=
  ⟨6,(((((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.neg 1)).snoc (.conj 0 3)).snoc (.neg 4)).snoc
    (.neg 2)).snoc (.conj 5 6)).snoc (.neg 7),![8]⟩
-- Inputs are old, seedLSB, seedMSB, rank. Return raw rank and test image=old.
private def pre : Preimage 1 2 1 :=
  ⟨8,(((((((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.neg 1)).snoc (.conj 3 4)).snoc (.neg 5)).snoc
    (.neg 2)).snoc (.conj 6 7)).snoc (.neg 8)).snoc (.xor 0 9)).snoc (.neg 10),![11,3]⟩
private def prob : GrandDAGBlock 2 (Fin 6) :=
  ⟨6,(((((Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true)).snoc (.constant false)).snoc
    (.neg 0)).snoc (.neg 1)).snoc (.conj 4 5)).snoc (.neg 6),![2,3,3,3,6,7]⟩
private def ratio : GrandDAGBlock 2 (Fin 6) :=
  ⟨2,(Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true)).snoc (.constant false),![2,3,3,2,3,3]⟩
attribute [local irreducible] G P image pre prob ratio
  RegisteredScanChooser.choose RegisteredScanLayer.width RegisteredScanLayer.word
  RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full
private theorem fixtureMatches : MatchesLookup (n:=2) (κ:=3) (b:=1) (R:=2) (J:=1) G P.lookup image pre where
  state_capacity := by decide
  seed_capacity := by decide
  image_value := by
    intro r x i
    fin_cases r <;> fin_cases x <;> fin_cases i <;> decide +kernel
  pre_flag := by
    intro a r j
    fin_cases a <;> fin_cases r <;> fin_cases j <;> decide +kernel
  pre_raw := by
    intro a r j x h i
    fin_cases a <;> fin_cases r <;> fin_cases j <;> fin_cases x <;> fin_cases i
    all_goals simp_all [P,f]
    all_goals decide +kernel

private def D := GrandDAGCounts.fields (b:=1) (B:=3) (R:=2) 2 3 prob ratio
private theorem probs (r : Fin 3) : D.probability r=if r=0 then (1,2) else (1,4) := by
  fin_cases r <;> decide +kernel
private theorem ratios (x a : Fin 2) : D.ratio x a=(1,1) := by
  fin_cases x <;> fin_cases a <;> decide +kernel
private theorem hp (r : Fin 3) : 0 < (D.probability r).2 := by
  rw [probs]
  split_ifs <;> decide
private theorem hd (x a : Fin 2) : 0 < (D.ratio x a).2 := by rw [ratios];decide
private theorem hC (x a : Fin 2) : law.prob x/law.prob a ≤ 1 := by norm_num [law]
private theorem hpe (r : Fin 3) : |D.probabilityValue r-G.probability r| ≤ 0 := by
  unfold GrandNumericalFields.probabilityValue
  rw [probs]
  split_ifs <;> norm_num [G, *]
private theorem hre (x a : Fin 2) : |D.ratioValue x a-law.prob x/law.prob a| ≤ 0 := by
  unfold GrandNumericalFields.ratioValue
  rw [ratios]
  norm_num [law]

-- Full complex off-diagonal identity: retaining an old/rank environment would lose it.
example : weightedMap S law (Matrix.single 0 1 1)=(1/2 : ℂ) • Matrix.single 0 1 1 := by
  have h0 := sourceAmplitude_ne_zero law (0 : Fin 2)
  have hr (x y a b : Fin 2) :
      (sourceAmplitude law x*sourceAmplitude law y)/(sourceAmplitude law a*sourceAmplitude law b)=1 := by
    change (sourceAmplitude law 0*sourceAmplitude law 0)/(sourceAmplitude law 0*sourceAmplitude law 0)=1
    exact div_self (mul_ne_zero h0 h0)
  ext x y
  change (∑ a : Fin 2, ∑ b : Fin 2,
    ((sourceAmplitude law x*sourceAmplitude law y)/(sourceAmplitude law a*sourceAmplitude law b))*
      (S.coupling a b x y : ℂ)*Matrix.single 0 1 1 a b)=_
  simp_rw [hr]
  fin_cases x <;> fin_cases y <;>
    norm_num [S,Fin.sum_univ_succ,Matrix.single,Matrix.smul_apply]

-- The small arithmetic model has six original positions and two padded positions.
example (a : Fin 2) (q : GrandDAGCounts.Position 2 1) :
    RegisteredScanWeightedSource.encodedCount (m:=1) (B:=3) (J:=1) P.lookup prob ratio 4 a q=
      if q.1.val=0 then (if q.2=a then 8 else 0)
      else if q.1.val=1 then (if a=0 then 4 else 0)
      else if q.1.val=2 then (if a=1 then 4 else 0) else 0 := by
  fin_cases a <;> rcases q with ⟨r,j⟩ <;> fin_cases r <;> fin_cases j <;> decide +kernel

section Layout
variable (c b : ℕ) (hb : 0 < b)
variable (g : GrandDAGBlock 1 (Fin (RegisteredScanMass.slots 2*c))) (Kp Ks : ℕ)
local notation "e" => RegisteredScanCleanupLayout.wires g b hb (by decide : 2+1=2+1) Kp Ks

-- Here target (logical LSB 0) is rank, and both saved prefix wires are seed.
example : e (.inl (.inl (.inr (0 : Fin 1))))=
    ((RegisteredScanLayer.targetWire c 2 b hb).castAdd (1+g.nodes)).castAdd
      (RegisteredScanCleanupLayout.Fresh 1 Kp Ks) := by
  rw [RegisteredScanCleanupLayout.wires_rank]
  rfl
example : e (.inl (.inr (.inl (1 : Fin 2))))=
    ((RegisteredScanLayer.bankWire c 2 b hb (RegisteredScanMass.prefixSlot c 2 0)).castAdd
      (1+g.nodes)).castAdd (RegisteredScanCleanupLayout.Fresh 1 Kp Ks) := by
  rw [RegisteredScanCleanupLayout.wires_seed]
  change ((RegisteredScanSourceBits.labelWire c 2 b hb (⟨2,by decide⟩ : Fin 3)).castAdd
    (1+g.nodes)).castAdd (RegisteredScanCleanupLayout.Fresh 1 Kp Ks)=_
  rw [RegisteredScanSourceBits.labelWire_positive c 2 b hb _ (by decide)]
  rfl
example : GrandObserved.seedWire e (1 : Fin 2)≠e (.inl (.inl (.inr (0 : Fin 1)))) := by
  intro h
  have hh := (e).injective h
  cases hh
example : GrandObserved.seedWire e (1 : Fin 2) ∈ GrandObserved.seedWires e := by
  exact List.mem_map.mpr ⟨1,List.mem_finRange _,rfl⟩
-- Measuring rank and only the low seed bit omits the real high seed wire.
example : GrandObserved.seedWires e≠
    [e (.inl (.inl (.inr (0 : Fin 1)))),GrandObserved.seedWire e (0 : Fin 2)] := by
  intro h
  have hm : GrandObserved.seedWire e (1 : Fin 2) ∈
      [e (.inl (.inl (.inr (0 : Fin 1)))),GrandObserved.seedWire e (0 : Fin 2)] :=
    h ▸ List.mem_map.mpr ⟨1,List.mem_finRange _,rfl⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with hh|hh
  · have he := (e).injective hh
    cases he
  · have he := GrandObserved.seedWire_injective e hh
    norm_num at he
end Layout

attribute [local irreducible] RegisteredScanSourceBank.leafArray RegisteredScanPartialCleanup.word

-- This is the actual eight-slot source graph, not a four-slot instantiation.
example (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (q : ℕ)
    (X : Matrix (Fin 2 × Fin q) (Fin 2 × Fin q) ℂ) :
    let g := RegisteredScanSourceBank.leafArray (B:=3) 3 pre prob ratio 4
      (by decide) (by decide : 2+1=2+1)
    let e := RegisteredScanCleanupLayout.wires g b hb (by decide : 2+1=2+1)
      pre.nodes (block image pre).nodes
    let I := RegisteredScanObserved.inputFrame g image pre b hb 2 ⊗ₖ (1 : Operator q)
    let E := GrandObserved.outputEmbedding (n:=2) e (fun _ => false) ⊗ₖ (1 : Operator q)
    Matrix.traceNorm
      (tensorLeft (QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.labelQuantumMap
        (RegisteredScanObserved.program g image pre b hb (by decide : 2+1=2+1)))
          (I*X*I.conjTranspose)-E*tensorLeft (weightedMap S law) X*E.conjTranspose)/2 ≤
      (12*((2+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ)+
        Real.sqrt (2*((3*2^1 : ℕ) : ℝ)*((1 : ℝ)*0+0+0*0+1/((2^4 : ℕ) : ℝ))))*
        Matrix.traceNorm X := by
  exact RegisteredScanObserved.original_raw_reference (m:=1) (B:=3) (R:=2) (J:=1) (p:=2)
    G law P image pre fixtureMatches prob ratio 4 (by decide) (by decide)
    hp hd 1 0 0 (by norm_num) (by norm_num) (by norm_num) hC hpe hre
    (by norm_num) b hb hb2 q X

-- Literal unrestricted-height consumer, with the quantum bill for the same program.
example {m B R J p n κ : ℕ} {Src : CouplingSource (Fin n)}
    (G' : GrandRepresentation Src κ) (π : StationaryLaw Src)
    (P' : WeightedGrandSlots G' (2^J))
    (im : GrandDAGBlock (m+R) (Fin m)) (pr : Preimage m R J)
    (hMatch : MatchesLookup G' P'.lookup im pr)
    (pb : GrandDAGBlock R (Fin (2*B))) (rt : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
    (hp' : ∀ r : Fin κ, 0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ pb rt).probability r).2)
    (hd' : ∀ x a : Fin n, 0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ pb rt).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC' : ∀ x a : Fin n, π.prob x/π.prob a ≤ C)
    (hpe' : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ pb rt).probabilityValue r-G'.probability r| ≤ ep)
    (hre' : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ pb rt).ratioValue x a-π.prob x/π.prob a| ≤ er)
    (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) < 1)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (q : ℕ)
    (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let g := RegisteredScanSourceBank.leafArray κ pr pb rt k hB hcap
    let e := RegisteredScanCleanupLayout.wires g b hb hcap pr.nodes (block im pr).nodes
    let prog := RegisteredScanObserved.program g im pr b hb hcap
    let I := RegisteredScanObserved.inputFrame g im pr b hb n ⊗ₖ (1 : Operator q)
    let E := GrandObserved.outputEmbedding (n:=n) e (fun _ => false) ⊗ₖ (1 : Operator q)
    observedWellFormed prog ∧
    (∀ ψ t, t ∈ observedTraces 1 prog ψ →
      t.queries=0 ∧ t.gates ≤ (RegisteredScanPartialCleanup.word g im pr b hb hcap).length+R ∧
        t.measurements ≤ R) ∧
    Matrix.traceNorm
      (tensorLeft (QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.labelQuantumMap prog)
        (I*X*I.conjTranspose)-E*tensorLeft (weightedMap Src π) X*E.conjTranspose)/2 ≤
      (12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ)+
        Real.sqrt (2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ))))*
        Matrix.traceNorm X := by
  dsimp only
  have hr := RegisteredScanObserved.program_resources
    (RegisteredScanSourceBank.leafArray κ pr pb rt k hB hcap) im pr b hb hcap
  refine ⟨hr.1,hr.2,?_⟩
  exact RegisteredScanObserved.original_raw_reference G' π P' im pr hMatch pb rt k hB hcap
    hp' hd' C ep er hC0 hep her hC' hpe' hre' hsmall b hb hb2 q X

-- Precision assumptions on the actual primitive programs supply smallness and
-- the error of the SAME repeated physical program. No ideal mixing is assumed.
example {m B R J p n κ : ℕ} {Src : CouplingSource (Fin n)}
    (G' : GrandRepresentation Src κ) (π : StationaryLaw Src)
    (P' : WeightedGrandSlots G' (2^J))
    (im : GrandDAGBlock (m+R) (Fin m)) (pr : Preimage m R J)
    (hMatch : MatchesLookup G' P'.lookup im pr)
    (pb : GrandDAGBlock R (Fin (2*B))) (rt : GrandDAGBlock (2*m) (Fin (2*B)))
    (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
    (hp' : ∀ r : Fin κ, 0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ pb rt).probability r).2)
    (hd' : ∀ x a : Fin n, 0 < ((GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ pb rt).ratio x a).2)
    (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
    (hC' : ∀ x a : Fin n, π.prob x/π.prob a ≤ C)
    (hpe' : ∀ r : Fin κ,
      |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ pb rt).probabilityValue r-G'.probability r| ≤ ep)
    (hre' : ∀ x a : Fin n,
      |(GrandDAGCounts.fields (b:=m) (B:=B) (R:=R) n κ pb rt).ratioValue x a-π.prob x/π.prob a| ≤ er)
    (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) (j : ℕ) (hj : 1 ≤ j)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrot : 48*(j : ℝ)*((p+1 : ℕ) : ℝ)/ε ≤ ((2^b : ℕ) : ℝ))
    (hepb : ep ≤ (ε^2/(128*((κ*2^J : ℕ) : ℝ)*(j : ℝ)^2))/(C+1))
    (herb : er ≤ ε^2/(128*((κ*2^J : ℕ) : ℝ)*(j : ℝ)^2))
    (hround : 1/((2^k : ℕ) : ℝ) ≤ ε^2/(128*((κ*2^J : ℕ) : ℝ)*(j : ℝ)^2))
    (q : ℕ) (X : Matrix (Fin n × Fin q) (Fin n × Fin q) ℂ) :
    let g := RegisteredScanSourceBank.leafArray κ pr pb rt k hB hcap
    let prog := RegisteredScanReturned.repeatedProgram g im pr b hb hcap j
    let I := RegisteredScanObserved.inputFrame g im pr b hb n ⊗ₖ (1 : Operator q)
    observedWellFormed prog ∧
    (∀ ψ t, t ∈ observedTraces 1 prog ψ →
      t.queries=0 ∧ t.gates ≤ j*(2*(30*g.nodes+RegisteredScanMass.slots p*(k+1))+
        (p+1)*RegisteredScanDepth.stageGateBound (k+1) p b+2*p+
        (30*(pr.nodes+(block im pr).nodes)+2*m+J)+R+3*m) ∧ t.measurements ≤ j*R) ∧
    Matrix.traceNorm
      (tensorLeft (RegisteredScanReturned.repeatedChannel g im pr b hb hcap j).map
        (I*X*I.conjTranspose)-I*((fun Y => tensorLeft (weightedMap Src π) Y)^[j]) X*I.conjTranspose)/2 ≤
      (ε/2)*Matrix.traceNorm X := by
  have hκpos : 0 < κ := by
    by_contra hn
    have hz : κ=0 := by omega
    subst κ
    simpa using G'.normalized
  have hL : 0 < κ*2^J := Nat.mul_pos hκpos (by positivity)
  have hη := RegisteredScanRepeatPrecision.primitive_eta_budget (κ*2^J) j k ε C ep er
    hL hj hε hε1 hC0 hep her hepb herb hround
  have hbudget := RegisteredScanRepeatPrecision.repeat_budget (κ*2^J) (p+1) j b
    (C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) ε hL hj hε hε1 hrot hη
  dsimp only
  refine ⟨RegisteredScanReturned.repeatedProgram_wellFormed
    (RegisteredScanSourceBank.leafArray κ pr pb rt k hB hcap) im pr b hb hcap j,
    RegisteredScanReturned.repeatedProgram_gate_bound
      (RegisteredScanSourceBank.leafArray κ pr pb rt k hB hcap) im pr b hb hcap j,?_⟩
  have he := RegisteredScanReturned.original_raw_reference G' P' im pr pb rt k hB hcap π hMatch
    hp' hd' C ep er hC0 hep her hC' hpe' hre' hbudget.2 b hb hb2 j q X
  exact he.trans (mul_le_mul_of_nonneg_right hbudget.1 (Matrix.traceNorm_nonneg X))

end Tests.CouplingCPScanObserved
