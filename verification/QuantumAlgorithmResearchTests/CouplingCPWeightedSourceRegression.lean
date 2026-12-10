import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanWeightedSource
import QuantumAlgorithmResearchTests.CouplingCPGrandDAGScanRegression
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Weighted completeness is strictly weaker than full fiber coverage.
The two-state identity source has an original zero constant seed, a sound
partial one-position list, and a positive finite approximation to that seed.
Actual count values use the same graph-value theorem, never evaluate the
large count DAG. This local identity witness is not a mixing-speed result. -/
namespace Qatlib.CouplingCPWeightedSourceRegression
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass RegisteredScanSourceBank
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

-- Both old states map to zero for seed 1, but only x=0 occupies its sole position.
example : G.probability 1=0 ∧ G.image 1 0=0 ∧ G.image 1 1=0 := by
  exact ⟨rfl,rfl,rfl⟩
example : ∀ j : Fin 1, P.lookup 0 1 j≠some 1 := by
  intro j
  rw [Fin.eq_zero j]
  decide

-- No full-completeness contract with one position can cover that zero seed's fiber.
example : ¬Nonempty (GrandSlots G 1) := by
  rintro ⟨Q⟩
  obtain ⟨j,hj,_⟩ := Q.complete (1 : Fin 2) (0 : Fin 2)
  obtain ⟨k,hk,_⟩ := Q.complete (1 : Fin 2) (1 : Fin 2)
  rw [Fin.eq_zero j] at hj
  rw [Fin.eq_zero k] at hk
  change Q.lookup 0 1 0=some 0 at hj
  change Q.lookup 0 1 0=some 1 at hk
  have he := Option.some.inj (hj.symm.trans hk)
  norm_num at he

-- The actual primitive programs have two input bits (old,seed), J=0.
private def pre : GrandDAGScan.Preimage 1 1 0 :=
  ⟨2,Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.conj 0 1) |>.snoc (.neg 2),![3,0]⟩
private def prob : GrandDAGBlock 1 (Fin 8) :=
  ⟨3,Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true) |>.snoc (.constant false) |>.snoc (.neg 0),
    ![1,3,3,2,2,2,2,1]⟩
private def ratio : GrandDAGBlock 2 (Fin 8) :=
  ⟨2,Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAG.nil.snoc (.constant true) |>.snoc (.constant false),![2,3,3,3,2,3,3,3]⟩
private def D := GrandDAGCounts.fields (b:=1) (B:=4) 2 2 prob ratio

private theorem flag (a r : Fin 2) (j : Fin 1) :
    pre.value (GrandDAGScan.sourcePreInput (b:=1) (R:=1) (J:=0) a r j) 0=(P.lookup a r j).isSome := by
  fin_cases a <;> fin_cases r <;> fin_cases j <;> decide
private theorem raw (a r : Fin 2) (j : Fin 1) (x : Fin 2)
    (h : P.lookup a r j=some x) (i : Fin 1) :
    pre.value (GrandDAGScan.sourcePreInput (b:=1) (R:=1) (J:=0) a r j) i.succ=GrandDAGScan.bits 1 x.val i := by
  fin_cases a <;> fin_cases r <;> fin_cases j <;> fin_cases x <;> fin_cases i
  all_goals simp_all [P,lookup]
  all_goals decide

private theorem dprob : D.probability 1=(1,8) := by decide +kernel
example : D.probabilityValue 1=(1/8 : ℝ) := by
  rw [GrandNumericalFields.probabilityValue,dprob]
  norm_num

-- Only the small finite return-value model is reduced, not the generated count DAG.
private theorem count00 : RegisteredScanWeightedSource.encodedCount (m:=1) (B:=4) (J:=0) P.lookup prob ratio 3 0 (0,0)=7 := by
  decide +kernel
private theorem count01 : RegisteredScanWeightedSource.encodedCount (m:=1) (B:=4) (J:=0) P.lookup prob ratio 3 0 (1,0)=1 := by
  decide +kernel
private theorem count10 : RegisteredScanWeightedSource.encodedCount (m:=1) (B:=4) (J:=0) P.lookup prob ratio 3 1 (0,0)=7 := by
  decide +kernel
private theorem count11 : RegisteredScanWeightedSource.encodedCount (m:=1) (B:=4) (J:=0) P.lookup prob ratio 3 1 (1,0)=0 := by
  decide +kernel

attribute [local irreducible] RegisteredScanMass.leafMass RegisteredScanSourceBank.sourceBank
  RegisteredScanSourceBank.leafArray GrandDAGCounts.array

-- The unchanged actual graph exposes counts (7,1) and (7,0) at scale 8.
example :
    leafMass 4 0 (sourceBank (m:=1) (B:=4) (p:=0) 2 pre prob ratio 3 (by decide)
      (by decide : 1+0=0+1) (GrandDAGScan.bits 1 0)) ⟨0,by decide⟩=7 ∧
    leafMass 4 0 (sourceBank (m:=1) (B:=4) (p:=0) 2 pre prob ratio 3 (by decide)
      (by decide : 1+0=0+1) (GrandDAGScan.bits 1 0)) ⟨1,by decide⟩=1 ∧
    leafMass 4 0 (sourceBank (m:=1) (B:=4) (p:=0) 2 pre prob ratio 3 (by decide)
      (by decide : 1+0=0+1) (GrandDAGScan.bits 1 1)) ⟨0,by decide⟩=7 ∧
    leafMass 4 0 (sourceBank (m:=1) (B:=4) (p:=0) 2 pre prob ratio 3 (by decide)
      (by decide : 1+0=0+1) (GrandDAGScan.bits 1 1)) ⟨1,by decide⟩=0 := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (RegisteredScanWeightedSource.value_bank_count (m:=1) (B:=4) (R:=1) (J:=0) (p:=0) (n:=2) (κ:=2)
      G P pre prob ratio flag raw 3
      (by decide) (by decide : 1+0=0+1) 0 (0,0)).trans count00
  · exact (RegisteredScanWeightedSource.value_bank_count (m:=1) (B:=4) (R:=1) (J:=0) (p:=0) (n:=2) (κ:=2)
      G P pre prob ratio flag raw 3
      (by decide) (by decide : 1+0=0+1) 0 (1,0)).trans count01
  · exact (RegisteredScanWeightedSource.value_bank_count (m:=1) (B:=4) (R:=1) (J:=0) (p:=0) (n:=2) (κ:=2)
      G P pre prob ratio flag raw 3
      (by decide) (by decide : 1+0=0+1) 1 (0,0)).trans count10
  · exact (RegisteredScanWeightedSource.value_bank_count (m:=1) (B:=4) (R:=1) (J:=0) (p:=0) (n:=2) (κ:=2)
      G P pre prob ratio flag raw 3
      (by decide) (by decide : 1+0=0+1) 1 (1,0)).trans count11

-- The same real generated leaf graph and paid word retain finite-reference coherence.
example {Ref : Type} [Fintype Ref] [DecidableEq Ref] (b : ℕ) (hb : 0 < b) (hb2 : 2 ≤ b) :
    let g := leafArray (B:=4) 2 pre prob ratio 3 (by decide) (by decide : 1+0=0+1)
    ‖((finiteCodeWordMatrix (RegisteredScanCountFrame.width g b hb) (RegisteredScanCountWord.word g b hb)*
        (RegisteredScanCountWord.inputColumns g b hb*CountTree.stateColumns 1 2)-
      RegisteredScanCountWord.idealOutput g b hb*CountTree.stateColumns 1 2) ⊗ₖ
      (1 : Matrix Ref Ref ℂ))‖ ≤ 12/((2^b : ℕ) : ℝ) := by
  simpa only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,zero_add,mul_one] using
    (RegisteredScanWeightedSource.encoded_reference_error (B:=4) 2 pre prob ratio 3 (by decide)
      (by decide : 1+0=0+1) 2 b (by decide) hb hb2 :
      let g := leafArray (B:=4) 2 pre prob ratio 3 (by decide) (by decide : 1+0=0+1)
      ‖((finiteCodeWordMatrix (RegisteredScanCountFrame.width g b hb) (RegisteredScanCountWord.word g b hb)*
          (RegisteredScanCountWord.inputColumns g b hb*CountTree.stateColumns 1 2)-
        RegisteredScanCountWord.idealOutput g b hb*CountTree.stateColumns 1 2) ⊗ₖ
        (1 : Matrix Ref Ref ℂ))‖ ≤ 12*((0+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ))

section Primitive
variable {m B R J p n κ : ℕ} {Src : CouplingSource (Fin n)}
variable (G' : GrandRepresentation Src κ) (π : StationaryLaw Src) (P' : WeightedGrandSlots G' (2^J))
variable (pre' : GrandDAGScan.Preimage m R J) (prob' : GrandDAGBlock R (Fin (2*B)))
variable (ratio' : GrandDAGBlock (2*m) (Fin (2*B)))
variable (hflag : ∀ a r j, pre'.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) 0=
  (P'.lookup a r j).isSome)
variable (hraw : ∀ a r j x, P'.lookup a r j=some x → ∀ i,
  pre'.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) i.succ=GrandDAGScan.bits m x.val i)
variable (hκ : κ ≤ 2^R) (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
variable (hp : ∀ r, 0 < ((GrandDAGCounts.fields n κ prob' ratio').probability r).2)
variable (hd : ∀ x a, 0 < ((GrandDAGCounts.fields n κ prob' ratio').ratio x a).2)
variable (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
variable (hC : ∀ x a, π.prob x/π.prob a ≤ C)
variable (hpe : ∀ r, |(GrandDAGCounts.fields n κ prob' ratio').probabilityValue r-G'.probability r| ≤ ep)
variable (hre : ∀ x a, |(GrandDAGCounts.fields n κ prob' ratio').ratioValue x a-π.prob x/π.prob a| ≤ er)
variable (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) < 1)
include hflag hraw hκ hp hd hC0 hep her hC hpe hre hsmall

example (a : Fin n) :
    0 < leafTotal (k+1) p
      (sourceBank κ pre' prob' ratio' k hB hcap (GrandDAGScan.bits m a.val)) := by
  exact RegisteredScanWeightedSource.total_positive_of_primitive G' π P' pre' prob' ratio'
    hflag hraw hκ k hB hcap hp hd C ep er hC0 hep her hC hpe hre hsmall a
example (a : Fin n) :
    let x := sourceBank κ pre' prob' ratio' k hB hcap (GrandDAGScan.bits m a.val)
    (∑ i : Fin κ × Fin (2^J),
      (Real.sqrt ((leafMass (k+1) p x (leafIndex hcap (Fin.castLE hκ i.1,i.2)) : ℝ)/leafTotal (k+1) p x)-
        Real.sqrt (WeightedGrandSlots.originalSlotWeight G' π P' a i))^2) ≤
      2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) := by
  exact RegisteredScanWeightedSource.source_coefficient_error G' π P' pre' prob' ratio'
    hflag hraw hκ k hB hcap hp hd C ep er hC0 hep her hC hpe hre hsmall a

example (b : ℕ) (hb : 0 < b) (a : Fin n) :
    let g := leafArray κ pre' prob' ratio' k hB hcap
    let s := GrandDAGScan.bits m a.val
    let x := sourceBank κ pre' prob' ratio' k hB hcap s
    0 < leafTotal (k+1) p x ∧
      RegisteredScanCountWord.idealOutput g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=
        ∑ q : GrandDAGCounts.Position R J,
          (Real.sqrt ((RegisteredScanWeightedSource.encodedCount P'.lookup prob' ratio' k a q : ℝ)/
            leafTotal (k+1) p x) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (RegisteredScanCountFrame.pack g b hb s (fun _ => false)
              (fun i => slotBit p (leafIndex hcap q) i.val) (fun _ => false) (fun _ => false)
              (slotBit p (leafIndex hcap q) p)) := by
  exact RegisteredScanWeightedSource.normalized_source_column G' π P' pre' prob' ratio'
    hflag hraw hκ k hB hcap hp hd C ep er hC0 hep her hC hpe hre hsmall b hb a
end Primitive

end Qatlib.CouplingCPWeightedSourceRegression
