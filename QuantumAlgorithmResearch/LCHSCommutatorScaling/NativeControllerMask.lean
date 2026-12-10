import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerResetLoop
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSamplingExecution
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Paid deterministic source-mask execution in the fixed controller.
Only the original basis tape is copied. Each bit is actually popped; a true
bit issues one native X. No measurement, fresh bit or probabilistic scalar
is inserted into this segment. The final address remains a dirty operand. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
open Matrix Turing

open scoped Classical BigOperators

theorem mask_initialize (v : Local) (S : Store) (ha : S (.operand 0)=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .maskInitialize v S)
      (sourceConfig (.emit .mask .emit) v
        (Function.update S (.operand 0) (2 : ℕ).bits)) 9 := by
  have htwo : (2 : ℕ).bits=[false,true] := by decide
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits,ha,htwo]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,ha]

/-- The `.emit` entry of NatEmit copies literal bits, including zero padding.
It preserves the reversed original basis tape and clears its copy scratch. -/
theorem mask_load (v : Local) (S : Store) (bits : Bits)
    (ho : S (.original 4)=bits.reverse) (hc : S .copyRestore=[])
    (hm : S .maskScan=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.emit .mask .emit) v S)
      (sourceConfig .maskRead (putIO v none) (Function.update S .maskScan bits))
      (bits.length*(5*bits.length+12)+7) := by
  have he := setup_emit_exact .mask v S bits.reverse [] (by
    intro k
    fin_cases k <;> simp [emitBanks,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple,ho,hc,hm])
  simpa only [afterEmit,emitBanks,List.reverse_reverse,List.append_nil,
    List.length_reverse,List.length_nil,Nat.mul_zero,Nat.add_zero,Matrix.cons_val] using he

/-- A false and a true mask bit have the same real pop price. The gate itself
is a subsequent interaction, so it is not hidden inside this classical step. -/
theorem mask_read_cons (v : Local) (S : Store) (bit : Bool) (tail : Bits)
    (hm : S .maskScan=bit::tail) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .maskRead v S)
      (sourceConfig (if bit then .maskX else .increment .maskAddress .carry)
        (putIO v (some bit)) (Function.update S .maskScan tail))
      (2*tail.length+4) := by
  refine ⟨1,?_,?_⟩
  · cases bit <;>
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,putIO,hm]
  · cases bit <;>
      simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,putIO,hm] <;> omega

theorem mask_read_nil (v : Local) (S : Store) (hm : S .maskScan=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .maskRead v S)
      (sourceConfig (.copy .coinCount none) (putIO v none)
        (Function.update S .maskScan [])) 3 := by
  refine ⟨1,?_,?_⟩
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,putIO,hm]
  · simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,setupSource,code,sourceConfig,TM2.step,TM2.stepAux,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,putIO,hm]

theorem mask_x_step {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)) :
    HybridController.step lowered B (samplerConfig .maskX v S X)=
      [⟨samplerConfig (.increment .maskAddress .carry) v S
          (conjBranch (HybridController.knownMatrix n .x (fun i => S (.operand i))) X),
        {classical := 1,gates := 1},[.known .x (fun i => S (.operand i))]⟩] :=
  controller_known_step B .maskX (.increment .maskAddress .carry) .x v S X rfl

theorem mask_address_increment (v : Local) (S : Store) (j : ℕ)
    (hj : S (.operand 0)=j.bits) (ht : S .counterTemporary=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig (.increment .maskAddress .carry) v S)
      (sourceConfig .maskRead (putIO v none)
        (Function.update S (.operand 0) (j+1).bits)) (50*(1+j.bits.length)^2) := by
  have he := setup_increment_exact .maskAddress v S j.bits hj ht
  simpa only [afterIncrement,incrementBank,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Increment.word_bits] using he

namespace Mask

abbrev Receipt (n : ℕ) := SamplerTree.Receipt n

def argumentsAt (S : Store) (j : ℕ) : Fin 5 → Bits :=
  fun i => if i=0 then j.bits else S (.operand i)

def matrix (n j : ℕ) : Operator (HybridController.Dimension n) :=
  HybridController.knownMatrix n .x (fun i => if i=0 then j.bits else [])

theorem known_matrix (n j : ℕ) (S : Store) (hj : S (.operand 0)=j.bits) :
    HybridController.knownMatrix n .x (fun i => S (.operand i))=matrix n j := by
  simp only [HybridController.knownMatrix,HybridController.descriptorOpcode,
    HybridController.argumentValues,hj,matrix]
  rfl

def quantum (n : ℕ) :
    ℕ → Operator (HybridController.Dimension n) → Bits → Operator (HybridController.Dimension n)
  | _,X,[] => X
  | j,X,bit::rest => quantum n (j+1) (if bit then conjBranch (matrix n j) X else X) rest

def ops : ℕ → Bits → List NativeWord.Opcode
  | _,[] => []
  | j,bit::rest => (if bit then [.x j] else [])++ops (j+1) rest

def ones : Bits → ℕ
  | [] => 0
  | bit::rest => (if bit then 1 else 0)+ones rest

theorem ones_eq_count (bits : Bits) : ones bits=bits.count true := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => cases bit <;> simp [ones,ih,Nat.add_comm]

def finalStore (S : Store) (address : ℕ) : Store :=
  Function.update (Function.update S .maskScan []) (.operand 0) address.bits

def nextStore (S : Store) (tail : Bits) (j : ℕ) : Store :=
  Function.update (Function.update S .maskScan tail) (.operand 0) (j+1).bits

def finalConfig {n : ℕ} (v : Local) (S : Store) (j : ℕ)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) :
    HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n :=
  samplerConfig (.copy .coinCount none) (putIO v none)
    (finalStore S (j+bits.length)) (quantum n j X bits)

def budget (j count : ℕ) : ℕ := 128*(count+1)*(j+count+2)^2

theorem budget_zero (j : ℕ) : 3 ≤ budget j 0 := by
  have h : 1 ≤ (j+0+2)^2 := (show 1 ≤ j+0+2 by omega).trans (Nat.le_pow (by decide))
  dsimp only [budget]
  nlinarith

theorem budget_step (j count : ℕ) :
    (2*count+4)+1+50*(1+j.bits.length)^2+budget (j+1) count ≤ budget j (count+1) := by
  let q := j+count+3
  have hq : 3 ≤ q := by dsimp only [q]; omega
  have hbits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le j
  have hinc : (1+j.bits.length)^2 ≤ q^2 :=
    Nat.pow_le_pow_left (by dsimp only [q]; omega) 2
  have hcnt : count+1 ≤ q := by dsimp only [q]; omega
  have hq2 : q ≤ q^2 := by nlinarith only [hq]
  have h₁ : j+1+count+2=q := by dsimp only [q]; omega
  have h₂ : j+(count+1)+2=q := by dsimp only [q]; omega
  dsimp only [budget]
  rw [h₁,h₂]
  nlinarith only [hinc,hcnt,hq,hq2]

theorem finalStore_nil (S : Store) (j : ℕ) (hj : S (.operand 0)=j.bits) :
    finalStore S j=Function.update S .maskScan [] := by
  unfold finalStore
  apply Function.update_eq_self_iff.mpr
  simp [hj]

theorem finalStore_next (S : Store) (tail : Bits) (j address : ℕ) :
    finalStore (nextStore S tail j) address=finalStore S address := by
  funext bank
  by_cases hm : bank=Bank.maskScan
  · subst bank
    simp [finalStore,nextStore]
  · by_cases ha : bank=Bank.operand 0
    · subst bank
      simp [finalStore,nextStore]
    · simp [finalStore,nextStore,hm,ha]

theorem finalConfig_cons {n : ℕ} (v : Local) (S : Store) (j : ℕ)
    (X : Operator (HybridController.Dimension n)) (bit : Bool) (rest : Bits) :
    finalConfig (putIO (putIO v (some bit)) none) (nextStore S rest j) (j+1)
      (if bit then conjBranch (matrix n j) X else X) rest=
      finalConfig v S j X (bit::rest) := by
  have he : j+1+rest.length=j+(bit::rest).length := by simp only [List.length_cons]; omega
  simp only [finalConfig,setup_put_put_io,finalStore_next,he,quantum]

def gateTicks (bit : Bool) : ℕ := if bit then 1 else 0

def gateReceipt {n : ℕ} (v : Local) (S : Store) (j : ℕ)
    (X : Operator (HybridController.Dimension n)) (bit : Bool) : Receipt n :=
  ⟨samplerConfig (.increment .maskAddress .carry) v S
      (if bit then conjBranch (matrix n j) X else X),
    {classical := gateTicks bit,gates := gateTicks bit},
    if bit then [.known .x (fun i => S (.operand i))] else []⟩

theorem gate_run {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (j : ℕ) (X : Operator (HybridController.Dimension n))
    (bit : Bool) (hj : S (.operand 0)=j.bits) :
    HybridController.run lowered B (gateTicks bit)
      (samplerConfig (if bit then .maskX else .increment .maskAddress .carry) v S X)=
      [gateReceipt v S j X bit] := by
  cases bit with
  | false => rfl
  | true =>
    simp only [if_true]
    rw [show gateTicks true=1 by rfl,controller_run_one,mask_x_step]
    rw [known_matrix n j S hj]
    rfl

theorem requests_append (a b : List HybridController.Event) :
    HybridController.requestRecords (a++b)=
      HybridController.requestRecords a++HybridController.requestRecords b := by
  induction a with
  | nil => rfl
  | cons event events ih =>
    cases event <;> simp [HybridController.requestRecords,ih]

theorem requests_classical (ticks : ℕ) :
    HybridController.requestRecords (List.replicate ticks .classical)=[] := by
  induction ticks with
  | zero => rfl
  | succ ticks ih =>
    simpa only [List.replicate_succ,HybridController.requestRecords] using ih

theorem gate_requests {n : ℕ} (v : Local) (S : Store) (j : ℕ)
    (X : Operator (HybridController.Dimension n)) (bit : Bool)
    (hj : S (.operand 0)=j.bits) :
    HybridController.requestRecords (gateReceipt v S j X bit).events=
      if bit then [.x j] else [] := by
  cases bit <;> simp [gateReceipt,HybridController.requestRecords,
    HybridController.descriptorOpcode,HybridController.argumentValues,hj,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits]

structure Good {n : ℕ} (v : Local) (S : Store) (j : ℕ)
    (X : Operator (HybridController.Dimension n)) (bits : Bits)
    (ticks : ℕ) (receipt : Receipt n) : Prop where
  last_eq : receipt.last=finalConfig v S j X bits
  public_eq : receipt.charge.public=⟨0,0,0,ones bits,0⟩
  requests_eq : HybridController.requestRecords receipt.events=ops j bits
  ticks_le : ticks ≤ budget j bits.length
  classical_le : receipt.charge.classical ≤ budget j bits.length

def classicalReceipt {n : ℕ} (l : Label) (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (ticks price : ℕ) : Receipt n :=
  ⟨samplerConfig l v S X,{classical := price},List.replicate ticks .classical⟩

theorem classical_run {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (ticks : ℕ) (l next : Label) (v u : Local) (S T : Store)
    (X : Operator (HybridController.Dimension n))
    (hr : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource ticks (sourceConfig l v S)=
      some (sourceConfig next u T)) :
    HybridController.run lowered B ticks (samplerConfig l v S X)=
      [classicalReceipt next u T X ticks
        (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig l v S))] :=
  sampler_classical_exact B ticks l next v u S T X hr

theorem singleton_append {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (a b : ℕ) (first : HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n)
    (left right : Receipt n)
    (hleft : HybridController.run lowered B a first=[left])
    (hright : HybridController.run lowered B b left.last=[right]) :
    HybridController.run lowered B (a+b) first=
      [HybridController.Frontier.appendReceipt left right] := by
  rw [HybridController.run_add,hleft]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,hright,
    List.map_cons,List.map_nil]
  rfl

/-- Every bit is consumed through the actual source pop. The unique branch
contains exactly the X requests selected by true bits, with no quantum scalar.
The output is a LIVE copy.coinCount continuation, not a fabricated halt. -/
theorem execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ) (bits : Bits) :
    ∀ (j : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)),
    S .maskScan=bits → S (.operand 0)=j.bits → S .counterTemporary=[] →
    ∃ (ticks : ℕ) (receipt : Receipt n),
      Good v S j X bits ticks receipt ∧
      HybridController.run lowered B ticks (samplerConfig .maskRead v S X)=[receipt] := by
  induction bits with
  | nil =>
    intro j v S X hm ha _
    obtain ⟨ticks,hr,hclock⟩ := mask_read_nil v S hm
    let paid := classicalReceipt (.copy .coinCount none) (putIO v none)
      (Function.update S .maskScan []) X ticks
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig .maskRead v S))
    refine ⟨ticks,paid,?_,classical_run B ticks _ _ _ _ _ _ X hr⟩
    constructor
    · change samplerConfig (.copy .coinCount none) (putIO v none)
        (Function.update S .maskScan []) X=finalConfig v S j X []
      simp only [finalConfig,List.length_nil,Nat.add_zero,quantum,finalStore_nil S j ha]
    · rfl
    · exact requests_classical ticks
    · exact ((sampler_ticks_le_clock ticks _ _ hr).trans hclock).trans (budget_zero j)
    · exact hclock.trans (budget_zero j)
  | cons bit rest ih =>
    intro j v S X hm ha htmp
    let T := Function.update S .maskScan rest
    let v₁ := putIO v (some bit)
    let v₂ := putIO v₁ none
    let U := nextStore S rest j
    let Y := if bit then conjBranch (matrix n j) X else X
    obtain ⟨readTicks,hRead,hReadClock⟩ := mask_read_cons v S bit rest hm
    have hReadTicks := (sampler_ticks_le_clock readTicks _ _ hRead).trans hReadClock
    let readPaid := classicalReceipt
      (if bit then .maskX else .increment .maskAddress .carry) v₁ T X readTicks
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource readTicks (sourceConfig .maskRead v S))
    have hR : HybridController.run lowered B readTicks (samplerConfig .maskRead v S X)=
        [readPaid] := classical_run B readTicks _ _ _ _ _ _ X hRead
    have hTAddress : T (.operand 0)=j.bits := by simp [T,ha]
    have hG : HybridController.run lowered B (gateTicks bit) readPaid.last=
        [gateReceipt v₁ T j X bit] := gate_run B v₁ T j X bit hTAddress
    obtain ⟨incrementTicks,hIncrement,hIncrementClock⟩ :=
      mask_address_increment v₁ T j hTAddress (by simp [T,htmp])
    have hIncrementTicks :=
      (sampler_ticks_le_clock incrementTicks _ _ hIncrement).trans hIncrementClock
    let incrementPaid := classicalReceipt .maskRead v₂ U Y incrementTicks
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource incrementTicks
        (sourceConfig (.increment .maskAddress .carry) v₁ T))
    have hI : HybridController.run lowered B incrementTicks (gateReceipt v₁ T j X bit).last=
        [incrementPaid] := classical_run B incrementTicks _ _ _ _ _ _ Y hIncrement
    obtain ⟨tailTicks,tailPaid,hGood,hTail⟩ := ih (j+1) v₂ U Y
      (by simp [U,nextStore]) (by simp [U,nextStore]) (by simp [U,nextStore,htmp])
    let receipt := HybridController.Frontier.appendReceipt readPaid
      (HybridController.Frontier.appendReceipt (gateReceipt v₁ T j X bit)
        (HybridController.Frontier.appendReceipt incrementPaid tailPaid))
    have hTail' : HybridController.run lowered B tailTicks incrementPaid.last=[tailPaid] := hTail
    have hRun := singleton_append B readTicks (gateTicks bit+(incrementTicks+tailTicks))
      (samplerConfig .maskRead v S X) readPaid _ hR
      (singleton_append B (gateTicks bit) (incrementTicks+tailTicks) readPaid.last
        (gateReceipt v₁ T j X bit) _ hG
        (singleton_append B incrementTicks tailTicks (gateReceipt v₁ T j X bit).last
          incrementPaid tailPaid hI hTail'))
    refine ⟨readTicks+(gateTicks bit+(incrementTicks+tailTicks)),receipt,?_,hRun⟩
    constructor
    · change tailPaid.last=finalConfig v S j X (bit::rest)
      rw [hGood.last_eq]
      exact finalConfig_cons v S j X bit rest
    · change readPaid.charge.public.add
        ((gateReceipt v₁ T j X bit).charge.public.add
          (incrementPaid.charge.public.add tailPaid.charge.public))=_
      rw [hGood.public_eq]
      change HybridController.zeroPublic.add
        ((⟨0,0,0,gateTicks bit,0⟩ : HybridController.PublicCharge).add
          (HybridController.zeroPublic.add ⟨0,0,0,ones rest,0⟩))=_
      simp only [HybridController.zeroPublic,HybridController.PublicCharge.add,
        gateTicks,ones,Nat.zero_add,Nat.add_zero]
    · change HybridController.requestRecords (readPaid.events++
        ((gateReceipt v₁ T j X bit).events++(incrementPaid.events++tailPaid.events)))=_
      rw [requests_append,requests_append,requests_append,hGood.requests_eq]
      change HybridController.requestRecords (List.replicate readTicks .classical)++
        (HybridController.requestRecords (gateReceipt v₁ T j X bit).events++
          (HybridController.requestRecords (List.replicate incrementTicks .classical)++
            ops (j+1) rest))=_
      rw [requests_classical,requests_classical,gate_requests v₁ T j X bit hTAddress]
      rfl
    · have htail := hGood.ticks_le
      have hg : gateTicks bit ≤ 1 := by cases bit <;> decide
      have hb := budget_step j rest.length
      simp only [List.length_cons]
      omega
    · change readPaid.charge.classical+
        ((gateReceipt v₁ T j X bit).charge.classical+
          (incrementPaid.charge.classical+tailPaid.charge.classical)) ≤ _
      have htail := hGood.classical_le
      have hg : gateTicks bit ≤ 1 := by cases bit <;> decide
      have hb := budget_step j rest.length
      change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource readTicks (sourceConfig .maskRead v S)+
        (gateTicks bit+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource incrementTicks
          (sourceConfig (.increment .maskAddress .carry) v₁ T)+tailPaid.charge.classical)) ≤ _
      simp only [List.length_cons]
      omega

/-- Exact remaining-fuel continuation of the same deterministic run. The
classical selector or any later interaction is left untouched by the proof. -/
theorem continue_run {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ) (bits : Bits)
    (j : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (hm : S .maskScan=bits) (ha : S (.operand 0)=j.bits) (ht : S .counterTemporary=[]) :
    ∃ (ticks : ℕ) (receipt : Receipt n),Good v S j X bits ticks receipt ∧
      ∀ fuel : ℕ,budget j bits.length ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .maskRead v S X)=
        (HybridController.run lowered B (fuel-ticks) receipt.last).map
          (HybridController.Frontier.appendReceipt receipt) := by
  obtain ⟨ticks,receipt,hGood,hRun⟩ := execution B bits j v S X hm ha ht
  refine ⟨ticks,receipt,hGood,?_⟩
  intro fuel hFuel
  have htf : ticks ≤ fuel := hGood.ticks_le.trans hFuel
  conv_lhs => rw [show fuel=ticks+(fuel-ticks) by omega]
  rw [HybridController.run_add,hRun]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

private theorem x_is_known (n j : ℕ) :
    ∃ U : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ,
      NativeWord.denoteOpcode n (.x j)=.gate U := by
  change ∃ U : Matrix (LocalPhysicalRegister n) (LocalPhysicalRegister n) ℂ,
    (if h : j<2*n+3 then
      Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate (reflectionGateMatrix (.inl (NativeWord.physicalWire n j h,PauliX)))
      else Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate 1)=Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointStep.gate U
  split <;> exact ⟨_,rfl⟩

/-- The mask's known request is precisely one old direction-tagged known-gate
token. Its denotation is independent of the preparation oracle B. -/
theorem matrix_stepMap (n j : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (X : Operator (HybridController.Dimension n)) :
    conjBranch (matrix n j) X=
      NativeInitialized.stepMap n B (NativeWord.denoteOpcode n (.x j)) X := by
  have hd : HybridController.descriptorOpcode .x
      (HybridController.argumentValues (fun i : Fin 5 => if i=0 then j.bits else []))=.x j := by
    simp [HybridController.descriptorOpcode,HybridController.argumentValues,
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits]
  simp only [matrix,HybridController.knownMatrix,hd]
  obtain ⟨U,hU⟩ := x_is_known n j
  rw [hU]
  rfl

theorem quantum_eq_cpFold (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (j : ℕ) (X : Operator (HybridController.Dimension n)) (bits : Bits) :
    quantum n j X bits=
      NativeInitialized.cpFold n B ((ops j bits).map (NativeWord.denoteOpcode n)) X := by
  induction bits generalizing j X with
  | nil => rfl
  | cons bit rest ih =>
    cases bit with
    | false =>
      simpa only [quantum,ops,Bool.false_eq_true,if_false,List.nil_append] using ih (j+1) X
    | true =>
      simp only [quantum,ops,if_true,List.singleton_append,List.map_cons,
        NativeInitialized.cpFold,LinearMap.comp_apply]
      rw [←matrix_stepMap,←ih]

def setupStore (S : Store) (bits : Bits) : Store :=
  Function.update (Function.update S (.operand 0) (2 : ℕ).bits) .maskScan bits

def setupBudget (count : ℕ) : ℕ := 9+(count*(5*count+12)+7)

/-- Real constant-address initialization followed by the real readonly copy.
The source tape, copy scratch and all unrelated banks remain in the frame. -/
theorem setup (v : Local) (S : Store) (bits : Bits)
    (ha : S (.operand 0)=[]) (ho : S (.original 4)=bits.reverse)
    (hc : S .copyRestore=[]) (hm : S .maskScan=[]) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution setupSource (sourceConfig .maskInitialize v S)
      (sourceConfig .maskRead (putIO v none) (setupStore S bits))
      (setupBudget bits.length) := by
  have hi := mask_initialize v S ha
  let T := Function.update S (.operand 0) (2 : ℕ).bits
  have hl := mask_load v T bits
    (by simp [T,ho]) (by simp [T,hc]) (by simp [T,hm])
  exact hi.trans hl

def totalBudget (count : ℕ) : ℕ := setupBudget count+budget 2 count

theorem finalStore_setup (S : Store) (bits : Bits) (address : ℕ) :
    finalStore (setupStore S bits) address=finalStore S address := by
  funext bank
  by_cases hm : bank=Bank.maskScan
  · subst bank
    simp [finalStore,setupStore]
  · by_cases ha : bank=Bank.operand 0
    · subst bank
      simp [finalStore,setupStore]
    · simp [finalStore,setupStore,hm,ha]

/-- Complete paid mask segment, from maskInitialize to the actual sampler
entry. Its output remains an unnormalized operator with no sampling factor.
The initial basis string is consumed only through the paid readonly copy. -/
theorem complete {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (bits : Bits) (X : Operator (HybridController.Dimension n))
    (ha : S (.operand 0)=[]) (ho : S (.original 4)=bits.reverse)
    (hc : S .copyRestore=[]) (hm : S .maskScan=[]) (ht : S .counterTemporary=[]) :
    ∃ (ticks : ℕ) (receipt : Receipt n),
      receipt.last=samplerConfig (.copy .coinCount none) (putIO v none)
        (finalStore S (2+bits.length))
        (NativeInitialized.cpFold n B ((ops 2 bits).map (NativeWord.denoteOpcode n)) X) ∧
      receipt.charge.public=⟨0,0,0,ones bits,0⟩ ∧
      HybridController.requestRecords receipt.events=ops 2 bits ∧
      ticks ≤ totalBudget bits.length ∧
      receipt.charge.classical ≤ totalBudget bits.length ∧
      HybridController.run lowered B ticks (samplerConfig .maskInitialize v S X)=[receipt] ∧
      ∀ fuel : ℕ,totalBudget bits.length ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .maskInitialize v S X)=
        (HybridController.run lowered B (fuel-ticks) receipt.last).map
          (HybridController.Frontier.appendReceipt receipt) := by
  obtain ⟨setupTicks,hSetup,hSetupClock⟩ := setup v S bits ha ho hc hm
  have hSetupTicks := (sampler_ticks_le_clock setupTicks _ _ hSetup).trans hSetupClock
  let T := setupStore S bits
  let paid := classicalReceipt .maskRead (putIO v none) T X setupTicks
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource setupTicks (sourceConfig .maskInitialize v S))
  have hFirst : HybridController.run lowered B setupTicks (samplerConfig .maskInitialize v S X)=
      [paid] := classical_run B setupTicks _ _ _ _ _ _ X hSetup
  obtain ⟨loopTicks,loopPaid,hGood,hLoop⟩ := execution B bits 2 (putIO v none) T X
    (by simp [T,setupStore]) (by simp [T,setupStore]) (by simp [T,setupStore,ht])
  let receipt := HybridController.Frontier.appendReceipt paid loopPaid
  have hLoop' : HybridController.run lowered B loopTicks paid.last=[loopPaid] := hLoop
  have hRun := singleton_append B setupTicks loopTicks
    (samplerConfig .maskInitialize v S X) paid loopPaid hFirst hLoop'
  have hTicks : setupTicks+loopTicks ≤ totalBudget bits.length :=
    Nat.add_le_add hSetupTicks hGood.ticks_le
  refine ⟨setupTicks+loopTicks,receipt,?_,?_,?_,hTicks,?_,hRun,?_⟩
  · change loopPaid.last=_
    rw [hGood.last_eq]
    simp only [finalConfig,setup_put_put_io]
    dsimp only [T]
    rw [finalStore_setup,quantum_eq_cpFold n B 2 X bits]
  · change paid.charge.public.add loopPaid.charge.public=_
    rw [hGood.public_eq]
    change HybridController.zeroPublic.add ⟨0,0,0,ones bits,0⟩=_
    simp only [HybridController.zeroPublic,HybridController.PublicCharge.add,Nat.zero_add]
  · change HybridController.requestRecords (paid.events++loopPaid.events)=_
    rw [requests_append,hGood.requests_eq]
    exact congrArg (fun front => front++ops 2 bits) (requests_classical setupTicks)
  · change paid.charge.classical+loopPaid.charge.classical ≤ _
    exact Nat.add_le_add hSetupClock hGood.classical_le
  · intro fuel hFuel
    have hf : setupTicks+loopTicks ≤ fuel := hTicks.trans hFuel
    conv_lhs => rw [show fuel=(setupTicks+loopTicks)+(fuel-(setupTicks+loopTicks)) by omega]
    rw [HybridController.run_add,hRun]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl

theorem finalStore_outside (S : Store) (address : ℕ) (bank : Bank)
    (hm : bank≠.maskScan) (ha : bank≠.operand 0) : finalStore S address bank=S bank := by
  simp only [finalStore,Function.update_of_ne ha,Function.update_of_ne hm]

theorem finalStore_scan (S : Store) (address : ℕ) : finalStore S address .maskScan=[] := by
  simp [finalStore]

theorem finalStore_address (S : Store) (address : ℕ) :
    finalStore S address (.operand 0)=address.bits := by simp [finalStore]

end Mask
end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController
