import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourceBank
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourceBits
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSingleton
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCountOutput
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourcePreparation
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Independent symbolic consumers of actual source count bits, the physical
rank/seed layout, paid count loading and unloading, complete ideal output,
finite-source/reference error and the distinct one-slot component. No
original source cleanup/channel endpoint or free prefix reset is inferred. -/
namespace Qatlib.CouplingCPScanSourceRegression
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

-- The full-scale high bit must survive the actual (k+1)-bit source output.
private theorem full_scale_high_bit (k : ℕ) (v : Reg (k+1))
    (hv : booleanWordLSBValue (k+1) v=2^k) : v (Fin.last k)=true := by
  cases ht : v (Fin.last k) with
  | false =>
    have he : booleanWordLSBValue (k+1) v=
        booleanWordLSBValue k (fun i => v i.castSucc) := by
      simp only [boolean_word_lsb_value,Fin.sum_univ_castSucc,Fin.val_castSucc,
        ht,Bool.false_eq_true,ite_false,zero_mul,add_zero]
    have hl : booleanWordLSBValue k (fun i => v i.castSucc) < 2^k :=
      (bitVecEquiv k (fun i => v (Fin.rev i).castSucc)).isLt
    omega
  | true => rfl

section Source
variable {m B R J k p n κ : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
variable (pre : GrandDAGScan.Preimage m R J) (prob : GrandDAGBlock R (Fin (2*B)))
variable (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
variable (hflag : ∀ a r j, pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) 0=
  (P.lookup a r j).isSome)
variable (hraw : ∀ a r j x, P.lookup a r j=some x → ∀ i,
  pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) i.succ=GrandDAGScan.bits m x.val i)
variable (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
include hflag hraw

example (a : Fin n) (q : GrandDAGCounts.Position R J) :
    (fun j => RegisteredScanSourceBank.sourceBank κ pre prob ratio k hB hcap
      (GrandDAGScan.bits m a.val) (leafSlot (k+1) p (RegisteredScanSourceBank.leafIndex hcap q) j))=
      booleanWordEncode (k+1) (GrandDAGCounts.sourceCount κ prob ratio k G P a q) := by
  exact RegisteredScanSourceBank.value_bank_bits G P pre prob ratio hflag hraw k hB hcap a q

example (a : Fin n) (q : GrandDAGCounts.Position R J) :
    leafMass (k+1) p
      (RegisteredScanSourceBank.sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val))
      (RegisteredScanSourceBank.leafIndex hcap q)=GrandDAGCounts.sourceCount κ prob ratio k G P a q := by
  exact RegisteredScanSourceBank.value_bank_count G P pre prob ratio hflag hraw k hB hcap a q

example (hκ : κ ≤ 2^R) (a : Fin n) :
    leafTotal (k+1) p
      (RegisteredScanSourceBank.sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val))=
      ∑ i : Fin κ × Fin (2^J),
        GrandNumericalFields.slotCount G P (GrandDAGCounts.fields n κ prob ratio) (2^k) a i := by
  exact RegisteredScanSourceBank.total_bank_count G P pre prob ratio hflag hraw k hB hcap hκ a

-- The hypothesis selects an actual numerical full-scale case; the output bit is proved.
example (a : Fin n) (q : GrandDAGCounts.Position R J)
    (hc : GrandDAGCounts.sourceCount κ prob ratio k G P a q=2^k) :
    RegisteredScanSourceBank.sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val)
      (leafSlot (k+1) p (RegisteredScanSourceBank.leafIndex hcap q) (Fin.last k))=true := by
  let v : Reg (k+1) := fun j =>
    RegisteredScanSourceBank.sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val)
      (leafSlot (k+1) p (RegisteredScanSourceBank.leafIndex hcap q) j)
  have hv : booleanWordLSBValue (k+1) v=2^k :=
    (RegisteredScanSourceBank.value_bank_count G P pre prob ratio hflag hraw k hB hcap a q).trans hc
  exact full_scale_high_bit k v hv
end Source

-- These universal bit formulas include R=0 and J=0; no positivity premise is hidden.
example {R J p : ℕ} (hcap : R+J=p+1) (q : GrandDAGCounts.Position R J) (i : ℕ) :
    (RegisteredScanSourceBank.leafIndex hcap q).val.testBit i=
      if i < J then q.2.val.testBit i else q.1.val.testBit (i-J) := by
  exact RegisteredScanSourceBits.leafIndex_testBit hcap q i
example (c p b : ℕ) (hb : 0 < b) :
    Function.Injective (RegisteredScanSourceBits.labelWire c p b hb) :=
  (RegisteredScanSourceBits.labelWire c p b hb).injective

example (c p b : ℕ) (hb : 0 < b) {R J : ℕ} (hcap : R+J=p+1)
    (x : Reg (bankWidth c p)) (raw : Reg (2*massWidth c p)) (y : Reg b)
    (q : GrandDAGCounts.Position R J) (j : Fin J) :
    RegisteredScanLayer.frame c p b hb
      (RegisteredScanFrontierBank.frameBank c p p (Nat.le_refl p) x
        (fun i => slotBit p (RegisteredScanSourceBank.leafIndex hcap q) i.val)) raw y
      (slotBit p (RegisteredScanSourceBank.leafIndex hcap q) p)
      (RegisteredScanSourceBits.rankWire c p b hb hcap j)=GrandDAGScan.bits J q.2.val j := by
  exact RegisteredScanSourceBits.frame_source_rank c p b hb hcap x raw y q j
example (c p b : ℕ) (hb : 0 < b) {R J : ℕ} (hcap : R+J=p+1)
    (x : Reg (bankWidth c p)) (raw : Reg (2*massWidth c p)) (y : Reg b)
    (q : GrandDAGCounts.Position R J) (r : Fin R) :
    RegisteredScanLayer.frame c p b hb
      (RegisteredScanFrontierBank.frameBank c p p (Nat.le_refl p) x
        (fun i => slotBit p (RegisteredScanSourceBank.leafIndex hcap q) i.val)) raw y
      (slotBit p (RegisteredScanSourceBank.leafIndex hcap q) p)
      (RegisteredScanSourceBits.seedWire c p b hb hcap r)=GrandDAGScan.bits R q.1.val r := by
  exact RegisteredScanSourceBits.frame_source_seed c p b hb hcap x raw y q r

-- Count output wires exclude the saved prefix and restore every ideal label unchanged.
example {m c p : ℕ} (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (s : Reg m) (u : Reg p) (raw : Reg (2*massWidth c p)) (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (RegisteredScanCountFrame.width g b hb)
      (RegisteredScanCountFrame.countLoad g b hb))
      (Qatlib.Foundations.PureStateMath.Ket (RegisteredScanCountFrame.pack g b hb s (fun _ => false) u raw y t))=
      Qatlib.Foundations.PureStateMath.Ket (RegisteredScanCountFrame.pack g b hb s (g.value s) u raw y t) := by
  exact RegisteredScanCountFrame.countLoad_basis g b hb s u raw y t
example {m c p : ℕ} (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b)
    (s : Reg m) (u : Reg p) (raw : Reg (2*massWidth c p)) (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (RegisteredScanCountFrame.width g b hb)
      (finiteWordAdjoint (RegisteredScanCountFrame.countLoad g b hb)))
      (Qatlib.Foundations.PureStateMath.Ket (RegisteredScanCountFrame.pack g b hb s (g.value s) u raw y t))=
      Qatlib.Foundations.PureStateMath.Ket (RegisteredScanCountFrame.pack g b hb s (fun _ => false) u raw y t) := by
  exact RegisteredScanCountFrame.countUnload_basis g b hb s u raw y t

-- Genuine finite-source encoding precedes the same-word finite-reference comparison.
example {Ref : Type} [Fintype Ref] [DecidableEq Ref] {m c p : ℕ}
    (g : GrandDAGBlock m (Fin (slots p*c))) (n b : ℕ) (hN : n ≤ 2^m)
    (hb : 0 < b) (hb2 : 2 ≤ b) :
    ‖((finiteCodeWordMatrix (RegisteredScanCountFrame.width g b hb)
        (RegisteredScanCountWord.word g b hb)*
        (RegisteredScanCountWord.inputColumns g b hb*CountTree.stateColumns m n)-
      RegisteredScanCountWord.idealOutput g b hb*CountTree.stateColumns m n) ⊗ₖ
      (1 : Matrix Ref Ref ℂ))‖ ≤ 12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) := by
  exact RegisteredScanCountWord.encoded_reference_error g n b hN hb hb2

example {m c p : ℕ} (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b) :
    GateCount (finiteCodeCircuit (RegisteredScanCountFrame.width g b hb)
      (RegisteredScanCountWord.word g b hb)) ≤
      2*(30*g.nodes+slots p*c)+(p+1)*RegisteredScanDepth.stageGateBound c p b+2*p := by
  exact RegisteredScanCountWord.word_gate_bound g b hb

-- The reference bound and fee refer to the same actually generated source leaf graph.
example {Ref : Type} [Fintype Ref] [DecidableEq Ref] {m B R J p : ℕ}
    (κ : ℕ) (pre : GrandDAGScan.Preimage m R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*m) (Fin (2*B))) (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
    (n b : ℕ) (hN : n ≤ 2^m) (hb : 0 < b) (hb2 : 2 ≤ b) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    ‖((finiteCodeWordMatrix (RegisteredScanCountFrame.width g b hb)
        (RegisteredScanCountWord.word g b hb)*
        (RegisteredScanCountWord.inputColumns g b hb*CountTree.stateColumns m n)-
      RegisteredScanCountWord.idealOutput g b hb*CountTree.stateColumns m n) ⊗ₖ
      (1 : Matrix Ref Ref ℂ))‖ ≤ 12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) ∧
      GateCount (finiteCodeCircuit (RegisteredScanCountFrame.width g b hb)
        (RegisteredScanCountWord.word g b hb)) ≤
        2*(30*g.nodes+slots p*(k+1))+(p+1)*RegisteredScanDepth.stageGateBound (k+1) p b+2*p := by
  dsimp only
  exact ⟨RegisteredScanSourcePreparation.encoded_reference_error κ pre prob ratio k hB hcap n b hN hb hb2,
    RegisteredScanCountWord.word_gate_bound
      (RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap) b hb⟩

-- Count leaves and nodes are absent from the explicit ideal output, not the actual failures.
example {m c p : ℕ} (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b) (s : Reg m) :
    RegisteredScanCountWord.idealOutput g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=
      if leafTotal c p (RegisteredScanCountWord.bank0 g s)=0 then
        Qatlib.Foundations.PureStateMath.Ket (RegisteredScanCountFrame.pack g b hb s (fun _ => false) (fun _ => false)
          (fun _ => false) (fun _ => false) false)
      else ∑ r : Fin (slots p),
        (Real.sqrt ((leafMass c p (RegisteredScanCountWord.bank0 g s) r : ℝ)/
          leafTotal c p (RegisteredScanCountWord.bank0 g s)) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (RegisteredScanCountFrame.pack g b hb s (fun _ => false)
            (fun i => slotBit p r i.val) (fun _ => false) (fun _ => false) (slotBit p r p)) := by
  exact RegisteredScanCountOutput.idealOutput_ket g b hb s

-- One encoded slot is a separate no-RR component, with a paid inverse on all dirty inputs.
example {m c : ℕ} (g : GrandDAGBlock m (Fin c)) :
    finiteCodeWordMatrix (RegisteredScanSingleton.width g) (RegisteredScanSingleton.word g)=
      (1 : Matrix (Reg (RegisteredScanSingleton.width g)) (Reg (RegisteredScanSingleton.width g)) ℂ) := by
  exact RegisteredScanSingleton.word_matrix g
example {m c : ℕ} (g : GrandDAGBlock m (Fin c)) :
    finiteWordLegal (RegisteredScanSingleton.width g) (RegisteredScanSingleton.word g)=true ∧
      QueryCount (finiteCodeCircuit (RegisteredScanSingleton.width g) (RegisteredScanSingleton.word g))=0 ∧
      GateCount (finiteCodeCircuit (RegisteredScanSingleton.width g) (RegisteredScanSingleton.word g))=
        (RegisteredScanSingleton.word g).length ∧
      (RegisteredScanSingleton.word g).length=2*(RegisteredScanSingleton.countLoad g).length ∧
      (RegisteredScanSingleton.word g).length ≤ 2*(30*g.nodes+c) := by
  exact RegisteredScanSingleton.word_resources g
example (total L : ℕ) (z : Reg L) : Qatlib.Foundations.PureStateMath.Normalized (RegisteredScanSingleton.singletonAmplitude total • Qatlib.Foundations.PureStateMath.Ket z) := by
  exact RegisteredScanSingleton.singleton_target_normalized total L z

section PrimitivePreparation
variable {m B R J p n κ : ℕ} {S : CouplingSource (Fin n)}
variable (G : GrandRepresentation S κ) (π : StationaryLaw S) (P : GrandSlots G (2^J))
variable (pre : GrandDAGScan.Preimage m R J) (prob : GrandDAGBlock R (Fin (2*B)))
variable (ratio : GrandDAGBlock (2*m) (Fin (2*B)))
variable (hflag : ∀ a r j, pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) 0=
  (P.lookup a r j).isSome)
variable (hraw : ∀ a r j x, P.lookup a r j=some x → ∀ i,
  pre.value (GrandDAGScan.sourcePreInput (b:=m) (R:=R) (J:=J) a r j) i.succ=GrandDAGScan.bits m x.val i)
variable (hκ : κ ≤ 2^R) (k : ℕ) (hB : 0 < B) (hcap : R+J=p+1)
variable (hp : ∀ r, 0 < ((GrandDAGCounts.fields n κ prob ratio).probability r).2)
variable (hd : ∀ x a, 0 < ((GrandDAGCounts.fields n κ prob ratio).ratio x a).2)
variable (C ep er : ℝ) (hC0 : 0 ≤ C) (hep : 0 ≤ ep) (her : 0 ≤ er)
variable (hC : ∀ x a, π.prob x/π.prob a ≤ C)
variable (hpe : ∀ r, |(GrandDAGCounts.fields n κ prob ratio).probabilityValue r-G.probability r| ≤ ep)
variable (hre : ∀ x a, |(GrandDAGCounts.fields n κ prob ratio).ratioValue x a-π.prob x/π.prob a| ≤ er)
variable (hsmall : ((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) < 1)
include hflag hraw hκ hp hd hC0 hep her hC hpe hre hsmall

-- Ordinary primitive promises derive positivity and the same graph's full source-count column.
example (b : ℕ) (hb : 0 < b) (a : Fin n) :
    let g := RegisteredScanSourceBank.leafArray κ pre prob ratio k hB hcap
    let s := GrandDAGScan.bits m a.val
    let x := RegisteredScanSourceBank.sourceBank κ pre prob ratio k hB hcap s
    0 < leafTotal (k+1) p x ∧
      RegisteredScanCountWord.idealOutput g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=
        ∑ q : GrandDAGCounts.Position R J,
          (Real.sqrt ((GrandDAGCounts.sourceCount κ prob ratio k G P a q : ℝ)/
            leafTotal (k+1) p x) : ℂ) •
            Qatlib.Foundations.PureStateMath.Ket (RegisteredScanCountFrame.pack g b hb s (fun _ => false)
              (fun i => slotBit p (RegisteredScanSourceBank.leafIndex hcap q) i.val)
              (fun _ => false) (fun _ => false) (slotBit p (RegisteredScanSourceBank.leafIndex hcap q) p)) := by
  exact RegisteredScanSourcePreparation.normalized_source_column G π P pre prob ratio
    hflag hraw hκ k hB hcap hp hd C ep er hC0 hep her hC hpe hre hsmall b hb a

-- The original slot coefficients retain C and both primitive precisions in the budget.
example (a : Fin n) :
    let x := RegisteredScanSourceBank.sourceBank κ pre prob ratio k hB hcap (GrandDAGScan.bits m a.val)
    (∑ i : Fin κ × Fin (2^J),
      (Real.sqrt ((leafMass (k+1) p x
          (RegisteredScanSourceBank.leafIndex hcap (Fin.castLE hκ i.1,i.2)) : ℝ)/leafTotal (k+1) p x)-
        Real.sqrt (originalSlotWeight G π P a i))^2) ≤
      2*((κ*2^J : ℕ) : ℝ)*(C*ep+er+ep*er+1/((2^k : ℕ) : ℝ)) := by
  exact RegisteredScanSourcePrecision.source_coefficient_error G π P pre prob ratio
    hflag hraw hκ k hB hcap hp hd C ep er hC0 hep her hC hpe hre hsmall a
end PrimitivePreparation

end Qatlib.CouplingCPScanSourceRegression
