import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerResetBridge
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerMaskBridge
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerTrialReinitialization
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerDispatchTrace
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSamplingTrace
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Event support of actual initialization paths. Known/measurement legality
comes from each reached canonical physical address. Checkpoint absence comes
from the actual receipts, never from their public counters. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.InitializationTrace
open Turing Matrix

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

abbrev Receipt (n : ℕ) := SamplerTree.Receipt n
abbrev Leaf (n : ℕ) := SamplerTree.Leaf n

def Safe (n : ℕ) (events : List HybridController.Event) : Prop :=
  NativeDispatch.Trace.NoNotes events ∧ HybridController.legalEvents n events

theorem safe_append (n : ℕ) (left right : List HybridController.Event)
    (hl : Safe n left) (hr : Safe n right) : Safe n (left++right) := by
  refine ⟨NativeDispatch.Trace.no_notes_append left right hl.1 hr.1,?_⟩
  intro e he
  rcases List.mem_append.mp he with he|he
  · exact hl.2 e he
  · exact hr.2 e he

theorem safe_nil (n : ℕ) : Safe n [] := by
  constructor <;> simp [NativeDispatch.Trace.NoNotes,HybridController.legalEvents]

theorem safe_classical (n ticks : ℕ) : Safe n (List.replicate ticks .classical) := by
  refine ⟨NativeDispatch.Trace.no_notes_classical ticks,?_⟩
  intro e he
  have heq : e=HybridController.Event.classical := (List.mem_replicate.mp he).2
  subst e
  trivial

def RestEmpty (S : Store) : Prop := ∀ i : Fin 5,i≠0 → S (.operand i)=[]

theorem rest_empty_reset_count (S : Store) (counter : Bits) (hs : RestEmpty S) :
    RestEmpty (Function.update S .resetCount counter) := by
  intro i hi
  simpa only [Function.update_of_ne (by simp : Bank.operand i≠Bank.resetCount)] using hs i hi

theorem rest_empty_reset_next (S : Store) (counter : Bits) (j : ℕ) (hs : RestEmpty S) :
    RestEmpty (ResetTree.nextStore S counter j) := by
  intro i hi
  simpa only [ResetTree.nextStore,Function.update_of_ne (by simpa using hi :
      Bank.operand i≠Bank.operand 0),
    Function.update_of_ne (by simp : Bank.operand i≠Bank.resetCount)] using hs i hi

theorem rest_empty_mask_next (S : Store) (tail : Bits) (j : ℕ) (hs : RestEmpty S) :
    RestEmpty (Mask.nextStore S tail j) := by
  intro i hi
  simpa only [Mask.nextStore,Function.update_of_ne (by simpa using hi :
      Bank.operand i≠Bank.operand 0),
    Function.update_of_ne (by simp : Bank.operand i≠Bank.maskScan)] using hs i hi

theorem x_ready (n j : ℕ) (S : Store) (hj : j<localPhysicalQubits n)
    (ha : S (.operand 0)=j.bits) (hs : RestEmpty S) :
    HybridController.DescriptorReady n .x (fun i => S (.operand i)) := by
  refine ⟨?_,trivial,?_⟩
  · intro i
    by_cases hi : i=0
    · subst i
      simp only [HybridController.argumentValues,ha,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits]
    · dsimp only [HybridController.argumentValues]
      rw [show S (.operand i)=[] from hs i hi]
      rfl
  · change (NativeWord.Opcode.x (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue (S (.operand 0)))).Legal n
    rw [ha,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits]
    simp only [NativeWord.Opcode.Legal]
    unfold localPhysicalQubits at hj
    omega

theorem safe_measure (n j : ℕ) (bit : Bool) (hj : j<localPhysicalQubits n) :
    Safe n [.measure j.bits bit] := by
  constructor
  · intro mark snapshot
    simp
  · intro e he
    have heq := List.mem_singleton.mp he
    subst e
    exact ⟨by rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits],
      by simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits] using hj⟩

theorem safe_x (n j : ℕ) (S : Store) (hj : j<localPhysicalQubits n)
    (ha : S (.operand 0)=j.bits) (hs : RestEmpty S) :
    Safe n [.known .x (fun i => S (.operand i))] := by
  constructor
  · intro mark snapshot
    simp
  · intro e he
    have heq := List.mem_singleton.mp he
    subst e
    exact x_ready n j S hj ha hs

theorem safe_correction {n : ℕ} (v : Local) (S : Store) (j : ℕ)
    (X : Operator (HybridController.Dimension n)) (bit : Bool)
    (hj : j<localPhysicalQubits n) (ha : S (.operand 0)=j.bits) (hs : RestEmpty S) :
    Safe n (resetCorrectionReceipt v S X bit).events := by
  change Safe n ([.measure (S (.operand 0)) bit]++
    if bit then [.known .x (fun i => S (.operand i))] else [])
  apply safe_append
  · rw [ha]
    exact safe_measure n j bit hj
  · cases bit with
    | false => exact safe_nil n
    | true => exact safe_x n j S hj ha hs

namespace Reset
open ResetTree

/-- This companion uses the very same counter, correction and increment
receipts as the reset execution. No trace property is inferred from gates or
measurement counts. All unused operand ports remain explicitly canonical. -/
theorem execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ) (k : ℕ) :
    ∀ (j : ℕ) (v : Local) (S : Store) (input : Bits)
      (X : Operator (HybridController.Dimension n)),
    S .resetCount=input → S (.operand 0)=j.bits → S .counterTemporary=[] → RestEmpty S →
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=k → j+k ≤ localPhysicalQubits n →
    ∃ paths : Bits → Leaf n,
      (∀ bits ∈ SamplerTree.histories k,
        ResetTree.Good v S j X (ResetTree.budget k input.length (localPhysicalQubits n)) bits (paths bits) ∧
        Safe n (paths bits).receipt.events) ∧
      ∀ fuel : ℕ,ResetTree.budget k input.length (localPhysicalQubits n) ≤ fuel →
      HybridController.run lowered B fuel
          (samplerConfig (.decrement .resetCount .borrow) v S X)=
        (SamplerTree.histories k).flatMap (fun bits =>
          (HybridController.run lowered B (fuel-(paths bits).elapsed)
            (paths bits).receipt.last).map
              (HybridController.Frontier.appendReceipt (paths bits).receipt)) := by
  induction k with
  | zero =>
    intro j v S input X hb ha ht _hs hk hj
    obtain ⟨ticks,hr,hclock⟩ := reset_finish v S input j.bits hb ht ha hk
    have hbudget := budget_zero input.length (localPhysicalQubits n) j (by omega)
    have hticks := (sampler_ticks_le_clock ticks _ _ hr).trans hclock
    let paid : Receipt n := HybridController.classicalReceipt
      (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
        (sourceConfig .maskInitialize (finalLocal v) (clearedStore S))) X ticks
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks
        (sourceConfig (.decrement .resetCount .borrow) v S))
    let leaf : Leaf n := ⟨ticks,paid⟩
    refine ⟨fun _ => leaf,?_,?_⟩
    · intro bits hbits
      simp only [SamplerTree.histories,List.mem_singleton] at hbits
      subst bits
      refine ⟨?_,safe_classical n ticks⟩
      constructor
      · rfl
      · rfl
      · exact outcomes_classical ticks
      · exact hticks.trans hbudget
      · exact hclock.trans hbudget
    · intro fuel hfuel
      have he := sampler_classical_continue B ticks fuel
        (.decrement .resetCount .borrow) .maskInitialize v (finalLocal v) S (clearedStore S) X hr
        (hticks.trans (hbudget.trans hfuel))
      simpa only [SamplerTree.histories,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        leaf,paid,HybridController.classicalReceipt,samplerConfig] using he
  | succ k ih =>
    intro j v S input X hb ha ht hs hk hj
    have hpos : 0<Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input := by omega
    have hjs : j ≤ localPhysicalQubits n := by omega
    have hjlt : j<localPhysicalQubits n := by omega
    have hjnext : j+1+k ≤ localPhysicalQubits n := by omega
    obtain ⟨counter,hlen,hvalue,ct,hrC,hclockC⟩ := reset_next_measure v S input hb ht hpos
    have hct := (sampler_ticks_le_clock ct _ _ hrC).trans hclockC
    have hvalue' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue counter=k := by omega
    let T := Function.update S .resetCount counter
    let v₁ := putCounter v (true,none)
    let counterPaid : Receipt n := HybridController.classicalReceipt
      (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
        (sourceConfig .resetMeasure v₁ T)) X ct
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ct
        (sourceConfig (.decrement .resetCount .borrow) v S))
    let v₂ (bit : Bool) := putIO v₁ (some bit)
    let v₃ (bit : Bool) := putIO (v₂ bit) none
    let T' := nextStore S counter j
    let X' (bit : Bool) := resetCorrectedQuantum n T X bit
    have children : ∀ bit : Bool,∃ (it : ℕ) (paths : Bits → Leaf n),
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun setupSource it
          (sourceConfig (.increment .resetAddress .carry) (v₂ bit) T)=
            some (sourceConfig (.decrement .resetCount .borrow) (v₃ bit) T') ∧
        it ≤ 50*(1+j.bits.length)^2 ∧
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource it
          (sourceConfig (.increment .resetAddress .carry) (v₂ bit) T) ≤ 50*(1+j.bits.length)^2 ∧
        (∀ bits ∈ SamplerTree.histories k,
          ResetTree.Good (v₃ bit) T' (j+1) (X' bit)
            (budget k input.length (localPhysicalQubits n)) bits (paths bits) ∧
          Safe n (paths bits).receipt.events) ∧
        ∀ fuel : ℕ,budget k input.length (localPhysicalQubits n) ≤ fuel →
        HybridController.run lowered B fuel
            (samplerConfig (.decrement .resetCount .borrow) (v₃ bit) T' (X' bit))=
          (SamplerTree.histories k).flatMap (fun bits =>
            (HybridController.run lowered B (fuel-(paths bits).elapsed)
              (paths bits).receipt.last).map
                (HybridController.Frontier.appendReceipt (paths bits).receipt)) := by
      intro bit
      obtain ⟨it,hrI,hclockI⟩ := reset_address_increment (v₂ bit) T j
        (by simp [T,ha]) (by simp [T,ht])
      obtain ⟨paths,hgood,hcont⟩ := ih (j+1) (v₃ bit) T' counter (X' bit)
        (by simp [T',nextStore]) (by simp [T',nextStore])
        (by simp [T',nextStore,ht]) (rest_empty_reset_next S counter j hs) hvalue' hjnext
      refine ⟨it,paths,hrI,(sampler_ticks_le_clock it _ _ hrI).trans hclockI,hclockI,?_,?_⟩
      · simpa only [hlen] using hgood
      · simpa only [hlen] using hcont
    choose incrementTicks childPaths hrunI hticksI hclockI hgoodChild hrunChild using children
    let incrementPaid (bit : Bool) : Receipt n := HybridController.classicalReceipt
      (NativeControllerAssembly.mapConfig (Fintype.equivFin Bank) (Fintype.equivFin Label)
        (sourceConfig (.decrement .resetCount .borrow) (v₃ bit) T')) (X' bit)
      (incrementTicks bit)
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource (incrementTicks bit)
        (sourceConfig (.increment .resetAddress .carry) (v₂ bit) T))
    let paths : Bits → Leaf n := fun bits =>
      match bits with
      | [] => extend v S X counter false ct (incrementTicks false) counterPaid
          (incrementPaid false) (childPaths false [])
      | bit::rest => extend v S X counter bit ct (incrementTicks bit) counterPaid
          (incrementPaid bit) (childPaths bit rest)
    refine ⟨paths,?_,?_⟩
    · intro bits hbits
      simp only [SamplerTree.histories,List.mem_flatMap,List.mem_map] at hbits
      obtain ⟨bit,_,rest,hrest,rfl⟩ := hbits
      refine ⟨?_,?_⟩
      · exact extend_good v S j k input.length (localPhysicalQubits n) X counter bit rest
          ct (incrementTicks bit) counterPaid (incrementPaid bit) (childPaths bit rest)
          ha hjs (hgoodChild bit rest hrest).1 hct (hticksI bit) hclockC (hclockI bit)
          rfl rfl (outcomes_classical ct) (outcomes_classical (incrementTicks bit))
      · change Safe n (counterPaid.events++
          ((resetCorrectionReceipt v₁ T X bit).events++
            ((incrementPaid bit).events++(childPaths bit rest).receipt.events)))
        apply safe_append n _ _ (safe_classical n ct)
        apply safe_append
        · exact safe_correction v₁ T j X bit hjlt (by simp [T,ha]) (rest_empty_reset_count S counter hs)
        · exact safe_append n _ _ (safe_classical n (incrementTicks bit)) (hgoodChild bit rest hrest).2
    · intro fuel hfuel
      have hbgt := budget_step k input.length (localPhysicalQubits n) j hjs
      have hctfuel : ct ≤ fuel := by omega
      have htwo : 2 ≤ fuel-ct := by omega
      have hC := sampler_classical_continue B ct fuel
        (.decrement .resetCount .borrow) .resetMeasure v v₁ S T X hrC hctfuel
      rw [hC,reset_correction_continuation B v₁ T X (fuel-ct) htwo]
      simp only [List.map_flatMap,List.map_map,Function.comp_def,SamplerTree.histories,
        List.flatMap_map,List.flatMap_assoc]
      apply List.flatMap_congr
      intro bit _
      have hbit : resetCorrectionTicks bit ≤ 2 := by cases bit <;> decide
      have hifuel : incrementTicks bit ≤ fuel-ct-resetCorrectionTicks bit := by
        have hi := hticksI bit
        omega
      have hremaining : budget k input.length (localPhysicalQubits n) ≤
          fuel-ct-resetCorrectionTicks bit-incrementTicks bit := by
        have hi := hticksI bit
        omega
      have hI := sampler_classical_continue B (incrementTicks bit)
        (fuel-ct-resetCorrectionTicks bit) (.increment .resetAddress .carry)
        (.decrement .resetCount .borrow) (v₂ bit) (v₃ bit) T T' (X' bit) (hrunI bit) hifuel
      change HybridController.run lowered B (fuel-ct-resetCorrectionTicks bit)
          (resetCorrectionReceipt v₁ T X bit).last=_ at hI
      rw [hI,hrunChild bit _ hremaining]
      simp only [List.map_flatMap,List.map_map,Function.comp_def]
      apply List.flatMap_congr
      intro rest _
      have hsub : fuel-ct-resetCorrectionTicks bit-incrementTicks bit-
          (childPaths bit rest).elapsed=
          fuel-(ct+resetCorrectionTicks bit+incrementTicks bit+(childPaths bit rest).elapsed) := by omega
      rw [hsub]
      change (HybridController.run lowered B
          (fuel-(ct+resetCorrectionTicks bit+incrementTicks bit+(childPaths bit rest).elapsed))
          (childPaths bit rest).receipt.last).map _=_
      congr 1
      funext after
      simp only [paths,extend,incrementPaid,counterPaid]
      rw [HybridController.Frontier.appendReceipt_assoc,
        HybridController.Frontier.appendReceipt_assoc,
        HybridController.Frontier.appendReceipt_assoc]

end Reset

namespace SourceMask
open Mask

theorem safe_gate {n : ℕ} (v : Local) (S : Store) (j : ℕ)
    (X : Operator (HybridController.Dimension n)) (bit : Bool)
    (hj : j<localPhysicalQubits n) (ha : S (.operand 0)=j.bits) (hs : RestEmpty S) :
    Safe n (Mask.gateReceipt v S j X bit).events := by
  cases bit with
  | false => exact safe_nil n
  | true => exact safe_x n j S hj ha hs

/-- Every true source bit reaches its actual canonical X request; false bits
make no request. The strengthened proof retains the original exact run and
all its costs rather than replacing it by a semantic request list. -/
theorem execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ) (bits : Bits) :
    ∀ (j : ℕ) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)),
    S .maskScan=bits → S (.operand 0)=j.bits → S .counterTemporary=[] → RestEmpty S →
    j+bits.length ≤ localPhysicalQubits n →
    ∃ (ticks : ℕ) (receipt : Receipt n),
      Mask.Good v S j X bits ticks receipt ∧ Safe n receipt.events ∧
      HybridController.run lowered B ticks (samplerConfig .maskRead v S X)=[receipt] := by
  induction bits with
  | nil =>
    intro j v S X hm ha _ht _hs _hrange
    obtain ⟨ticks,hr,hclock⟩ := mask_read_nil v S hm
    let paid := Mask.classicalReceipt (.copy .coinCount none) (putIO v none)
      (Function.update S .maskScan []) X ticks
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource ticks (sourceConfig .maskRead v S))
    refine ⟨ticks,paid,?_,safe_classical n ticks,Mask.classical_run B ticks _ _ _ _ _ _ X hr⟩
    constructor
    · change samplerConfig (.copy .coinCount none) (putIO v none)
        (Function.update S .maskScan []) X=Mask.finalConfig v S j X []
      simp only [Mask.finalConfig,List.length_nil,Nat.add_zero,Mask.quantum,Mask.finalStore_nil S j ha]
    · rfl
    · exact Mask.requests_classical ticks
    · exact ((sampler_ticks_le_clock ticks _ _ hr).trans hclock).trans (Mask.budget_zero j)
    · exact hclock.trans (Mask.budget_zero j)
  | cons bit rest ih =>
    intro j v S X hm ha htmp hs hrange
    have hj : j<localPhysicalQubits n := by simp only [List.length_cons] at hrange;omega
    let T := Function.update S .maskScan rest
    let v₁ := putIO v (some bit)
    let v₂ := putIO v₁ none
    let U := Mask.nextStore S rest j
    let Y := if bit then conjBranch (Mask.matrix n j) X else X
    obtain ⟨readTicks,hRead,hReadClock⟩ := mask_read_cons v S bit rest hm
    have hReadTicks := (sampler_ticks_le_clock readTicks _ _ hRead).trans hReadClock
    let readPaid := Mask.classicalReceipt
      (if bit then .maskX else .increment .maskAddress .carry) v₁ T X readTicks
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource readTicks (sourceConfig .maskRead v S))
    have hR : HybridController.run lowered B readTicks (samplerConfig .maskRead v S X)=
        [readPaid] := Mask.classical_run B readTicks _ _ _ _ _ _ X hRead
    have hTAddress : T (.operand 0)=j.bits := by simp [T,ha]
    have hTRest : RestEmpty T := by
      intro i hi
      simpa only [T,Function.update_of_ne (by simp : Bank.operand i≠Bank.maskScan)] using hs i hi
    have hG : HybridController.run lowered B (Mask.gateTicks bit) readPaid.last=
        [Mask.gateReceipt v₁ T j X bit] := Mask.gate_run B v₁ T j X bit hTAddress
    obtain ⟨incrementTicks,hIncrement,hIncrementClock⟩ :=
      mask_address_increment v₁ T j hTAddress (by simp [T,htmp])
    have hIncrementTicks :=
      (sampler_ticks_le_clock incrementTicks _ _ hIncrement).trans hIncrementClock
    let incrementPaid := Mask.classicalReceipt .maskRead v₂ U Y incrementTicks
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource incrementTicks
        (sourceConfig (.increment .maskAddress .carry) v₁ T))
    have hI : HybridController.run lowered B incrementTicks (Mask.gateReceipt v₁ T j X bit).last=
        [incrementPaid] := Mask.classical_run B incrementTicks _ _ _ _ _ _ Y hIncrement
    obtain ⟨tailTicks,tailPaid,hGood,hSafe,hTail⟩ := ih (j+1) v₂ U Y
      (by simp [U,Mask.nextStore]) (by simp [U,Mask.nextStore]) (by simp [U,Mask.nextStore,htmp])
      (rest_empty_mask_next S rest j hs) (by simp only [List.length_cons] at hrange;omega)
    let receipt := HybridController.Frontier.appendReceipt readPaid
      (HybridController.Frontier.appendReceipt (Mask.gateReceipt v₁ T j X bit)
        (HybridController.Frontier.appendReceipt incrementPaid tailPaid))
    have hTail' : HybridController.run lowered B tailTicks incrementPaid.last=[tailPaid] := hTail
    have hRun := Mask.singleton_append B readTicks (Mask.gateTicks bit+(incrementTicks+tailTicks))
      (samplerConfig .maskRead v S X) readPaid _ hR
      (Mask.singleton_append B (Mask.gateTicks bit) (incrementTicks+tailTicks) readPaid.last
        (Mask.gateReceipt v₁ T j X bit) _ hG
        (Mask.singleton_append B incrementTicks tailTicks (Mask.gateReceipt v₁ T j X bit).last
          incrementPaid tailPaid hI hTail'))
    refine ⟨readTicks+(Mask.gateTicks bit+(incrementTicks+tailTicks)),receipt,?_,?_,hRun⟩
    · constructor
      · change tailPaid.last=Mask.finalConfig v S j X (bit::rest)
        rw [hGood.last_eq]
        exact Mask.finalConfig_cons v S j X bit rest
      · change readPaid.charge.public.add
          ((Mask.gateReceipt v₁ T j X bit).charge.public.add
            (incrementPaid.charge.public.add tailPaid.charge.public))=_
        rw [hGood.public_eq]
        change HybridController.zeroPublic.add
          ((⟨0,0,0,Mask.gateTicks bit,0⟩ : HybridController.PublicCharge).add
            (HybridController.zeroPublic.add ⟨0,0,0,Mask.ones rest,0⟩))=_
        simp only [HybridController.zeroPublic,HybridController.PublicCharge.add,
          Mask.gateTicks,Mask.ones,Nat.zero_add,Nat.add_zero]
      · change HybridController.requestRecords (readPaid.events++
          ((Mask.gateReceipt v₁ T j X bit).events++(incrementPaid.events++tailPaid.events)))=_
        rw [Mask.requests_append,Mask.requests_append,Mask.requests_append,hGood.requests_eq]
        change HybridController.requestRecords (List.replicate readTicks .classical)++
          (HybridController.requestRecords (Mask.gateReceipt v₁ T j X bit).events++
            (HybridController.requestRecords (List.replicate incrementTicks .classical)++
              Mask.ops (j+1) rest))=_
        rw [Mask.requests_classical,Mask.requests_classical,Mask.gate_requests v₁ T j X bit hTAddress]
        rfl
      · have htail := hGood.ticks_le
        have hg : Mask.gateTicks bit ≤ 1 := by cases bit <;> decide
        have hb := Mask.budget_step j rest.length
        simp only [List.length_cons]
        omega
      · change readPaid.charge.classical+
          ((Mask.gateReceipt v₁ T j X bit).charge.classical+
            (incrementPaid.charge.classical+tailPaid.charge.classical)) ≤ _
        have htail := hGood.classical_le
        have hg : Mask.gateTicks bit ≤ 1 := by cases bit <;> decide
        have hb := Mask.budget_step j rest.length
        change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource readTicks (sourceConfig .maskRead v S)+
          (Mask.gateTicks bit+(Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource incrementTicks
            (sourceConfig (.increment .maskAddress .carry) v₁ T)+tailPaid.charge.classical)) ≤ _
        simp only [List.length_cons]
        omega
    · exact safe_append n _ _ (safe_classical n readTicks)
        (safe_append n _ _ (safe_gate v₁ T j X bit hj hTAddress hTRest)
          (safe_append n _ _ (safe_classical n incrementTicks) hSafe))

theorem basis_complete (n : ℕ) (B : Matrix (Reg n) (Reg n) ℂ)
    (v : Local) (S : Store) (i₀ : Reg n) (X : Operator (HybridController.Dimension n))
    (ha : S (.operand 0)=[]) (ho : S (.original 4)=(NativeWord.basisBits i₀).reverse)
    (hc : S .copyRestore=[]) (hm : S .maskScan=[]) (ht : S .counterTemporary=[])
    (hs : RestEmpty S) :
    ∃ (ticks : ℕ) (receipt : Receipt n),
      receipt.last=samplerConfig (.copy .coinCount none) (putIO v none)
        (Mask.finalStore S (2+n)) (conjBranch (NativeInitialized.sourceMask n i₀) X) ∧
      receipt.charge.public=⟨0,0,0,Mask.ones (NativeWord.basisBits i₀),0⟩ ∧
      ticks ≤ 4096*(n+1)^3 ∧ receipt.charge.classical ≤ 4096*(n+1)^3 ∧
      Safe n receipt.events ∧
      HybridController.run lowered B ticks (samplerConfig .maskInitialize v S X)=[receipt] ∧
      ∀ fuel : ℕ,4096*(n+1)^3 ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .maskInitialize v S X)=
        (HybridController.run lowered B (fuel-ticks) receipt.last).map
          (HybridController.Frontier.appendReceipt receipt) := by
  let bits := NativeWord.basisBits i₀
  have hlen : bits.length=n := List.length_ofFn
  obtain ⟨setupTicks,hSetup,hSetupClock⟩ := Mask.setup v S bits ha ho hc hm
  have hSetupTicks := (sampler_ticks_le_clock setupTicks _ _ hSetup).trans hSetupClock
  let T := Mask.setupStore S bits
  let paid := Mask.classicalReceipt .maskRead (putIO v none) T X setupTicks
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource setupTicks (sourceConfig .maskInitialize v S))
  have hFirst : HybridController.run lowered B setupTicks (samplerConfig .maskInitialize v S X)=
      [paid] := Mask.classical_run B setupTicks _ _ _ _ _ _ X hSetup
  have hRest : RestEmpty T := by
    intro i hi
    simpa only [T,Mask.setupStore,Function.update_of_ne (by simp : Bank.operand i≠Bank.maskScan),
      Function.update_of_ne (by simpa using hi : Bank.operand i≠Bank.operand 0)] using hs i hi
  obtain ⟨loopTicks,loopPaid,hGood,hSafe,hLoop⟩ := execution B bits 2 (putIO v none) T X
    (by simp [T,Mask.setupStore]) (by simp [T,Mask.setupStore]) (by simp [T,Mask.setupStore,ht]) hRest
    (by rw [hlen]; unfold localPhysicalQubits;omega)
  let receipt := HybridController.Frontier.appendReceipt paid loopPaid
  have hLoop' : HybridController.run lowered B loopTicks paid.last=[loopPaid] := hLoop
  have hRun := Mask.singleton_append B setupTicks loopTicks
    (samplerConfig .maskInitialize v S X) paid loopPaid hFirst hLoop'
  have hTicks : setupTicks+loopTicks ≤ 4096*(n+1)^3 := by
    have h := Nat.add_le_add hSetupTicks hGood.ticks_le
    change setupTicks+loopTicks ≤ Mask.totalBudget bits.length at h
    rw [hlen] at h
    exact h.trans (Mask.total_budget_cubic n)
  have hPrice : receipt.charge.classical ≤ 4096*(n+1)^3 := by
    have h := Nat.add_le_add hSetupClock hGood.classical_le
    change receipt.charge.classical ≤ Mask.totalBudget bits.length at h
    rw [hlen] at h
    exact h.trans (Mask.total_budget_cubic n)
  refine ⟨setupTicks+loopTicks,receipt,?_,?_,hTicks,hPrice,?_,hRun,?_⟩
  · change loopPaid.last=_
    rw [hGood.last_eq]
    simp only [Mask.finalConfig,setup_put_put_io]
    dsimp only [T]
    rw [Mask.finalStore_setup,Mask.quantum_eq_cpFold n B 2 X bits]
    rw [hlen,Mask.basis_cpFold]
  · change paid.charge.public.add loopPaid.charge.public=_
    rw [hGood.public_eq]
    change HybridController.zeroPublic.add ⟨0,0,0,Mask.ones bits,0⟩=_
    simp only [HybridController.zeroPublic,HybridController.PublicCharge.add,Nat.zero_add]
    rfl
  · exact safe_append n _ _ (safe_classical n setupTicks) hSafe
  · intro fuel hFuel
    have htf : setupTicks+loopTicks ≤ fuel := hTicks.trans hFuel
    conv_lhs => rw [show fuel=(setupTicks+loopTicks)+(fuel-(setupTicks+loopTicks)) by omega]
    rw [HybridController.run_add,hRun]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl

end SourceMask

def noteEvents (events : List HybridController.Event) :
    List (HybridController.Mark × HybridController.Snapshot) :=
  events.filterMap fun e => match e with | .note mark snapshot => some (mark,snapshot) | _ => none

theorem note_events_append (left right : List HybridController.Event) :
    noteEvents (left++right)=noteEvents left++noteEvents right := List.filterMap_append

theorem no_notes_note_events (events : List HybridController.Event)
    (h : NativeDispatch.Trace.NoNotes events) : noteEvents events=[] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  cases e <;> first | rfl | exact (h _ _ he).elim

def OneBegin (n : ℕ) (S : Store) (events : List HybridController.Event) : Prop :=
  HybridController.legalEvents n events ∧ noteEvents events=[(.trialBegin,controllerSnapshot S)]

theorem legal_append (n : ℕ) (left right : List HybridController.Event)
    (hl : HybridController.legalEvents n left) (hr : HybridController.legalEvents n right) :
    HybridController.legalEvents n (left++right) := by
  intro e he
  rcases List.mem_append.mp he with he|he
  · exact hl e he
  · exact hr e he

theorem begin_append_safe (n : ℕ) (S : Store) (left right : List HybridController.Event)
    (hl : OneBegin n S left) (hr : Safe n right) : OneBegin n S (left++right) := by
  refine ⟨legal_append n left right hl.1 hr.2,?_⟩
  rw [note_events_append,hl.2,no_notes_note_events right hr.1,List.append_nil]

theorem safe_append_begin (n : ℕ) (S : Store) (left right : List HybridController.Event)
    (hl : Safe n left) (hr : OneBegin n S right) : OneBegin n S (left++right) := by
  refine ⟨legal_append n left right hl.2 hr.1,?_⟩
  rw [note_events_append,no_notes_note_events left hl.1,hr.2,List.nil_append]

/-- Reuse the existing complete observed-reset semantics, while retaining
the event support of these same newly selected real reset paths. -/
theorem reset_observed_execution (n : ℕ) :
    ∃ e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n,
    ∀ (B : Matrix (Reg n) (Reg n) ℂ) (v : Local) (S : Store) (input : Bits)
      (X : Operator (HybridController.Dimension n)),
    S .resetCount=input → S (.operand 0)=[] → S .counterTemporary=[] → RestEmpty S →
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=localPhysicalQubits n →
    ∃ paths : Bits → Leaf n,
      (∀ b : Reg (localPhysicalQubits n),
        ResetBridge.ObservedGood n e v S input.length X b (paths (List.ofFn b)) ∧
        Safe n (paths (List.ofFn b)).receipt.events) ∧
      ∀ fuel : ℕ,ResetTree.budget (localPhysicalQubits n) input.length (localPhysicalQubits n) ≤ fuel →
      HybridController.run lowered B fuel
          (samplerConfig (.decrement .resetCount .borrow) v S X)=
        (SamplerTree.histories (localPhysicalQubits n)).flatMap (fun bits =>
          (HybridController.run lowered B (fuel-(paths bits).elapsed) (paths bits).receipt.last).map
            (HybridController.Frontier.appendReceipt (paths bits).receipt)) := by
  obtain ⟨e,hsemantics⟩ := ResetBridge.full_semantics n
  refine ⟨e,?_⟩
  intro B v S input X hb ha ht hs hk
  obtain ⟨paths,hgood,hcontinue⟩ := Reset.execution B (localPhysicalQubits n)
    0 v S input X hb ha ht hs hk (by omega)
  refine ⟨paths,?_,hcontinue⟩
  intro b
  obtain ⟨hg,hSafe⟩ := hgood (List.ofFn b) (ResetBridge.history_ofFn_mem (localPhysicalQubits n) b)
  obtain ⟨hQ,hG,hM,hOut,_hq,_hAccepted⟩ := hsemantics S b X
  refine ⟨?_,hSafe⟩
  constructor
  · rw [hg.last_eq]
    change samplerConfig .maskInitialize (ResetTree.finalLocal v) (ResetTree.clearedStore S)
        (ResetTree.quantum n S 0 X (List.ofFn b))=_
    rw [hQ]
    rfl
  · rw [hg.public_eq,hG,hM]
  · exact hg.outcomes_eq
  · rw [hg.outcomes_eq]
    exact hOut
  · exact hg.elapsed_le
  · exact hg.classical_le

/-- Exactly one genuine trialBegin note is emitted before reset. The copy,
every reset measurement and conditional X are the existing actual programs. -/
theorem trial_begin_reset (n : ℕ) :
    ∃ e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n,
    ∀ (B : Matrix (Reg n) (Reg n) ℂ) (S : Store) (w : ℕ) (i₀ : Reg n)
      (v : Local) (X : Operator (HybridController.Dimension n)),
    TrialReentry.Ready S w n i₀ → RestEmpty S →
    ∃ (u : Local) (paths : Bits → Leaf n),
      (∀ b : Reg (localPhysicalQubits n),
        TrialReentry.ResetGood n e S u X b (paths (List.ofFn b)) ∧
        OneBegin n S (paths (List.ofFn b)).receipt.events) ∧
      ∀ fuel : ℕ,TrialReentry.resetBeginBudget n ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .trialBegin v S X)=
        (SamplerTree.histories (localPhysicalQubits n)).flatMap (fun bits =>
          (HybridController.run lowered B (fuel-(paths bits).elapsed) (paths bits).receipt.last).map
            (HybridController.Frontier.appendReceipt (paths bits).receipt)) := by
  obtain ⟨e,hreset⟩ := reset_observed_execution n
  refine ⟨e,?_⟩
  intro B S w i₀ v X hS hRest
  let m := localPhysicalQubits n
  obtain ⟨u,ticks,hticks,hprefix,hprice⟩ := TrialEntry.trial_begin_reset_execution B m v S X
    hS.qubits hS.reset hS.copy
  let paid := HybridController.Frontier.appendReceipt
    (controllerNoteReceipt (.copy .resetCount none) .trialBegin v S X)
    (TrialEntry.copyReceipt m ticks v u S X)
  obtain ⟨resetPaths,hgood,hcontinue⟩ := hreset B u (TrialEntry.countStore S m) m.bits X
    (by simp [TrialEntry.countStore])
    (by simpa only [TrialEntry.countStore,Function.update_of_ne (by decide :
      Bank.operand 0≠Bank.resetCount)] using hS.address)
    (by simpa only [TrialEntry.countStore,Function.update_of_ne (by decide :
      Bank.counterTemporary≠Bank.resetCount)] using hS.counter)
    (rest_empty_reset_count S m.bits hRest)
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue_bits m)
  have hPaid : OneBegin n S paid.events := by
    change OneBegin n S ([.note .trialBegin (controllerSnapshot S)]++List.replicate ticks .classical)
    apply begin_append_safe
    · constructor
      · intro e he
        have heq := List.mem_singleton.mp he
        subst e
        trivial
      · rfl
    · exact safe_classical n ticks
  let paths := fun bits => HybridController.FrontierCalls.prepend (1+ticks) paid (resetPaths bits)
  refine ⟨u,paths,?_,?_⟩
  · intro b
    obtain ⟨hg,hSafe⟩ := hgood b
    refine ⟨?_,begin_append_safe n S paid.events (resetPaths (List.ofFn b)).receipt.events hPaid hSafe⟩
    constructor
    · change (resetPaths (List.ofFn b)).receipt.last=_
      rw [hg.last_eq]
      change samplerConfig .maskInitialize (ResetTree.finalLocal u)
        (ResetTree.clearedStore (TrialEntry.countStore S m)) _=_
      rw [TrialEntry.count_store_cleared S m hS.reset hS.address]
    · change paid.charge.public.add (resetPaths (List.ofFn b)).receipt.charge.public=_
      have hp : paid.charge.public=HybridController.zeroPublic := rfl
      rw [hp,hg.public_eq]
      simp only [HybridController.zeroPublic,HybridController.PublicCharge.add,Nat.zero_add]
    · change (1+ticks)+(resetPaths (List.ofFn b)).elapsed ≤
        1+TrialEntry.copyBudget m+ResetTree.budget m m.bits.length m
      exact Nat.add_le_add (Nat.add_le_add_left hticks 1) hg.elapsed_le
    · change paid.charge.classical+(resetPaths (List.ofFn b)).receipt.charge.classical ≤
        1+TrialEntry.copyBudget m+ResetTree.budget m m.bits.length m
      exact Nat.add_le_add hprice hg.classical_le
  · intro fuel hfuel
    change 1+TrialEntry.copyBudget m+ResetTree.budget m m.bits.length m ≤ fuel at hfuel
    have htime : 1+ticks ≤ fuel := by omega
    have hroom : ResetTree.budget m m.bits.length m ≤ fuel-(1+ticks) := by omega
    conv_lhs => rw [show fuel=(1+ticks)+(fuel-(1+ticks)) by omega]
    rw [HybridController.run_add,hprefix]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change (HybridController.run lowered B (fuel-(1+ticks))
      (samplerConfig (.decrement .resetCount .borrow) u (TrialEntry.countStore S m) X)).map
        (HybridController.Frontier.appendReceipt paid)=_
    rw [hcontinue (fuel-(1+ticks)) hroom]
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro bits _
    change (HybridController.run lowered B ((fuel-(1+ticks))-(resetPaths bits).elapsed)
      (resetPaths bits).receipt.last).map
        (fun rest => HybridController.Frontier.appendReceipt paid
          (HybridController.Frontier.appendReceipt (resetPaths bits).receipt rest))=
      (HybridController.run lowered B (fuel-((1+ticks)+(resetPaths bits).elapsed))
        (resetPaths bits).receipt.last).map
          (HybridController.Frontier.appendReceipt
            (HybridController.Frontier.appendReceipt paid (resetPaths bits).receipt))
    rw [Nat.sub_sub]
    congr 1
    funext rest
    exact (HybridController.Frontier.appendReceipt_assoc paid (resetPaths bits).receipt rest).symm

theorem sampler_safe (n : ℕ) (events : List HybridController.Event)
    (h : SamplingTrace.OnlyClassicalCoins events) : Safe n events :=
  ⟨SamplingTrace.no_notes events h,SamplingTrace.legal_events n events h⟩

theorem mask_sampling_ready {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ)
    (S : Store) (w : ℕ) (i₀ : Reg n) (v : Local)
    (X : Operator (HybridController.Dimension n))
    (hS : TrialReentry.Ready S w n i₀) (hRest : RestEmpty S) :
    ∃ (u : Local) (paths : Bits → Bool → Leaf n),
      (∀ bits ∈ SamplerTree.histories w,∀ active,
        TrialReentry.SampleGood n S w i₀ u X bits active (paths bits active) ∧
        Safe n (paths bits active).receipt.events) ∧
      ∀ fuel : ℕ,TrialReentry.maskSamplingBudget n w ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .maskInitialize v S X)=
        (SamplerTree.histories w).flatMap (fun bits => [false,true].flatMap (fun active =>
          (HybridController.run lowered B (fuel-(paths bits active).elapsed)
            (paths bits active).receipt.last).map
              (HybridController.Frontier.appendReceipt (paths bits active).receipt))) := by
  let T := TrialReentry.afterMask S n
  let Y := conjBranch (NativeInitialized.sourceMask n i₀) X
  obtain ⟨maskTicks,maskPaid,hmaskLast,hmaskPublic,hmaskTicks,hmaskPrice,hmaskSafe,
      _hmaskRun,hmaskContinue⟩ := SourceMask.basis_complete n B v S i₀ X
    hS.address hS.basis hS.fresh.copyRestore hS.mask hS.counter hRest
  have hlast : maskPaid.last=samplerConfig (.copy .coinCount none) (putIO v none) T Y := hmaskLast
  have hwindow : T .window=w.bits := by simpa [T,TrialReentry.afterMask,Mask.finalStore] using hS.window
  have hcoin : T .coinCount=[] := by simpa [T,TrialReentry.afterMask,Mask.finalStore] using hS.coin
  have hcopy : T .copyTemporary=[] := by simpa [T,TrialReentry.afterMask,Mask.finalStore] using hS.copy
  have hcounter : T .counterTemporary=[] := by simpa [T,TrialReentry.afterMask,Mask.finalStore] using hS.counter
  have hfresh : SamplingFresh T := Mask.finalStore_sampling_fresh S (2+n) hS.fresh
  obtain ⟨u,samplePaths,hsampleGood,hsampleContinue⟩ :=
    SamplingTrace.sampling_execution_with_trace B w (putIO v none) T Y hwindow hcoin hcopy hcounter hfresh
  let paths := fun bits active => HybridController.FrontierCalls.prepend maskTicks maskPaid
    (samplePaths bits active)
  refine ⟨u,paths,?_,?_⟩
  · intro bits hbits active
    obtain ⟨hg,hOnly⟩ := hsampleGood bits hbits active
    have hlen := SamplerTree.history_length w bits hbits
    refine ⟨?_,safe_append n maskPaid.events (samplePaths bits active).receipt.events
      hmaskSafe (sampler_safe n _ hOnly)⟩
    constructor
    · exact hg.last_eq
    · change (samplePaths bits active).receipt.last.quantum=_
      rw [hg.last_eq]
      exact sampling_pack_quantum u _ Y w bits active hlen
    · change maskPaid.charge.public.add (samplePaths bits active).receipt.charge.public=_
      rw [hmaskPublic,hg.public_eq]
      simp only [HybridController.PublicCharge.add,Nat.zero_add,Nat.add_zero]
    · change maskTicks+(samplePaths bits active).elapsed ≤ TrialReentry.maskSamplingBudget n w
      exact Nat.add_le_add hmaskTicks hg.elapsed_le
    · change maskPaid.charge.classical+(samplePaths bits active).receipt.charge.classical ≤
        TrialReentry.maskSamplingBudget n w
      exact Nat.add_le_add hmaskPrice hg.classical_le
  · intro fuel hfuel
    have hmaskRoom : 4096*(n+1)^3 ≤ fuel := by
      dsimp only [TrialReentry.maskSamplingBudget] at hfuel
      omega
    have hsampleRoom : samplingExecutionBudget w ≤ fuel-maskTicks := by
      dsimp only [TrialReentry.maskSamplingBudget] at hfuel
      omega
    rw [hmaskContinue fuel hmaskRoom,hlast,hsampleContinue (fuel-maskTicks) hsampleRoom]
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro bits _
    apply List.flatMap_congr
    intro active _
    change (HybridController.run lowered B ((fuel-maskTicks)-(samplePaths bits active).elapsed)
      (samplePaths bits active).receipt.last).map
        (fun rest => HybridController.Frontier.appendReceipt maskPaid
          (HybridController.Frontier.appendReceipt (samplePaths bits active).receipt rest))=
      (HybridController.run lowered B (fuel-(maskTicks+(samplePaths bits active).elapsed))
        (samplePaths bits active).receipt.last).map
          (HybridController.Frontier.appendReceipt
            (HybridController.Frontier.appendReceipt maskPaid (samplePaths bits active).receipt))
    rw [Nat.sub_sub]
    congr 1
    funext rest
    exact (HybridController.Frontier.appendReceipt_assoc maskPaid (samplePaths bits active).receipt rest).symm

theorem from_ready_execution (n : ℕ) :
    ∃ e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n,
    ∀ (B : Matrix (Reg n) (Reg n) ℂ) (S : Store) (w : ℕ) (i₀ : Reg n)
      (v : Local) (X : Operator (HybridController.Dimension n)),
    TrialReentry.Ready S w n i₀ → RestEmpty S →
    ∃ (u : Bits → Local) (paths : Bits → Bits → Bool → Leaf n),
      (∀ (b : Reg (localPhysicalQubits n)) (bits : Bits),bits ∈ SamplerTree.histories w →
        ∀ active,TrialReinitialization.Good n e S w i₀ (u (List.ofFn b)) X b bits active
          (TrialReinitialization.readyBudget n w) (paths (List.ofFn b) bits active) ∧
          OneBegin n S (paths (List.ofFn b) bits active).receipt.events) ∧
      ∀ fuel : ℕ,TrialReinitialization.readyBudget n w ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig .trialBegin v S X)=
        (SamplerTree.histories (localPhysicalQubits n)).flatMap (fun resetBits =>
          (SamplerTree.histories w).flatMap (fun bits => [false,true].flatMap (fun active =>
            (HybridController.run lowered B (fuel-(paths resetBits bits active).elapsed)
              (paths resetBits bits active).receipt.last).map
                (HybridController.Frontier.appendReceipt (paths resetBits bits active).receipt)))) := by
  obtain ⟨e,hreset⟩ := trial_begin_reset n
  refine ⟨e,?_⟩
  intro B S w i₀ v X hS hRest
  obtain ⟨resetU,resetPaths,hresetGood,hresetContinue⟩ := hreset B S w i₀ v X hS hRest
  let resetQuantum := fun resetBits => (resetPaths resetBits).receipt.last.quantum
  have samplers : ∀ resetBits : Bits,∃ (u : Local) (paths : Bits → Bool → Leaf n),
      (∀ bits ∈ SamplerTree.histories w,∀ active,
        TrialReentry.SampleGood n S w i₀ u (resetQuantum resetBits) bits active (paths bits active) ∧
        Safe n (paths bits active).receipt.events) ∧
      ∀ fuel : ℕ,TrialReentry.maskSamplingBudget n w ≤ fuel →
      HybridController.run lowered B fuel
        (samplerConfig .maskInitialize (ResetTree.finalLocal resetU) S (resetQuantum resetBits))=
        (SamplerTree.histories w).flatMap (fun bits => [false,true].flatMap (fun active =>
          (HybridController.run lowered B (fuel-(paths bits active).elapsed)
            (paths bits active).receipt.last).map
              (HybridController.Frontier.appendReceipt (paths bits active).receipt))) := by
    intro resetBits
    exact mask_sampling_ready B S w i₀ (ResetTree.finalLocal resetU) (resetQuantum resetBits) hS hRest
  choose sampleU samplePaths hsampleGood hsampleContinue using samplers
  let paths := fun resetBits bits active =>
    HybridController.FrontierCalls.prepend (resetPaths resetBits).elapsed
      (resetPaths resetBits).receipt (samplePaths resetBits bits active)
  refine ⟨sampleU,paths,?_,?_⟩
  · intro b bits hbits active
    obtain ⟨hr,hBegin⟩ := hresetGood b
    obtain ⟨hs,hSafe⟩ := hsampleGood (List.ofFn b) bits hbits active
    have hQ : resetQuantum (List.ofFn b)=
        (wireResetInstrument (localPhysicalQubits n)).branch (e b) X :=
      congrArg HybridController.Configuration.quantum hr.last_eq
    refine ⟨?_,begin_append_safe n S (resetPaths (List.ofFn b)).receipt.events
      (samplePaths (List.ofFn b) bits active).receipt.events hBegin hSafe⟩
    constructor
    · change (samplePaths (List.ofFn b) bits active).receipt.last=_
      rw [hs.last_eq,hQ]
    · change (samplePaths (List.ofFn b) bits active).receipt.last.quantum=_
      rw [hs.quantum_eq,hQ]
    · change (resetPaths (List.ofFn b)).receipt.charge.public.add
        (samplePaths (List.ofFn b) bits active).receipt.charge.public=_
      rw [hr.public_eq,hs.public_eq]
      simp only [HybridController.PublicCharge.add,Nat.zero_add,Nat.add_zero]
    · intro bank
      change (samplePaths (List.ofFn b) bits active).receipt.last.classical.stk
        (Fintype.equivFin Bank bank)=_
      rw [hs.last_eq]
      exact TrialReinitialization.sampling_store S w (sampleU (List.ofFn b)) _ bits active bank hS.coin
    · exact sampling_round_lt w bits active (SamplerTree.history_length w bits hbits)
    · change (resetPaths (List.ofFn b)).elapsed+
        (samplePaths (List.ofFn b) bits active).elapsed ≤ TrialReinitialization.readyBudget n w
      exact Nat.add_le_add hr.elapsed_le hs.elapsed_le
    · change (resetPaths (List.ofFn b)).receipt.charge.classical+
        (samplePaths (List.ofFn b) bits active).receipt.charge.classical ≤ TrialReinitialization.readyBudget n w
      exact Nat.add_le_add hr.classical_le hs.classical_le
  · intro fuel hfuel
    have hresetRoom : TrialReentry.resetBeginBudget n ≤ fuel := by
      dsimp only [TrialReinitialization.readyBudget] at hfuel
      omega
    rw [hresetContinue fuel hresetRoom]
    apply List.flatMap_congr
    intro resetBits hresetBits
    obtain ⟨b,rfl⟩ := TrialInitialization.history_register (localPhysicalQubits n) resetBits hresetBits
    have hr := (hresetGood b).1
    have hQ : resetQuantum (List.ofFn b)=
        (wireResetInstrument (localPhysicalQubits n)).branch (e b) X :=
      congrArg HybridController.Configuration.quantum hr.last_eq
    have hconfig : (resetPaths (List.ofFn b)).receipt.last=
        samplerConfig .maskInitialize (ResetTree.finalLocal resetU) S (resetQuantum (List.ofFn b)) :=
      hr.last_eq.trans (congrArg (samplerConfig .maskInitialize (ResetTree.finalLocal resetU) S) hQ.symm)
    have hroom : TrialReentry.maskSamplingBudget n w ≤ fuel-(resetPaths (List.ofFn b)).elapsed := by
      have ht := hr.elapsed_le
      dsimp only [TrialReinitialization.readyBudget] at hfuel
      omega
    rw [hconfig,hsampleContinue (List.ofFn b) (fuel-(resetPaths (List.ofFn b)).elapsed) hroom]
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro bits _
    apply List.flatMap_congr
    intro active _
    change (HybridController.run lowered B
      ((fuel-(resetPaths (List.ofFn b)).elapsed)-(samplePaths (List.ofFn b) bits active).elapsed)
      (samplePaths (List.ofFn b) bits active).receipt.last).map
        (fun rest => HybridController.Frontier.appendReceipt (resetPaths (List.ofFn b)).receipt
          (HybridController.Frontier.appendReceipt (samplePaths (List.ofFn b) bits active).receipt rest))=
      (HybridController.run lowered B
        (fuel-((resetPaths (List.ofFn b)).elapsed+(samplePaths (List.ofFn b) bits active).elapsed))
        (samplePaths (List.ofFn b) bits active).receipt.last).map
          (HybridController.Frontier.appendReceipt
            (HybridController.Frontier.appendReceipt (resetPaths (List.ofFn b)).receipt
              (samplePaths (List.ofFn b) bits active).receipt))
    rw [Nat.sub_sub]
    congr 1
    funext rest
    exact (HybridController.Frontier.appendReceipt_assoc (resetPaths (List.ofFn b)).receipt
      (samplePaths (List.ofFn b) bits active).receipt rest).symm

/-- Complete first/retry initialization from the original dirty-entry frame.
All descriptor and no-spurious-note conditions have been discharged by the
actual cleanup and the original basis metadata. No such condition is a caller
promise for the complete controller. -/
theorem reinitialization_execution (n : ℕ) :
    ∃ e : Reg (localPhysicalQubits n) ≃ LocalResetLeaf n,
    ∀ (B : Matrix (Reg n) (Reg n) ℂ) (fields : Fin 5 → Bits) (w cap left : ℕ)
      (i₀ : Reg n) (v : Local) (S : Store) (X : Operator (HybridController.Dimension n)),
    fields 4=NativeWord.basisBits i₀ → TrialReentry.DirtyTrial S fields w cap left n →
    ∃ (u : Bits → Local) (paths : Bits → Bits → Bool → Leaf n),
      (∀ (b : Reg (localPhysicalQubits n)) (bits : Bits),bits ∈ SamplerTree.histories w →
        ∀ active,TrialReinitialization.Good n e (TrialReentry.retryFrame fields w cap left n) w i₀
          (u (List.ofFn b)) X b bits active (TrialReentry.reentryBudget S n w)
          (paths (List.ofFn b) bits active) ∧
          OneBegin n (TrialReentry.retryFrame fields w cap left n)
            (paths (List.ofFn b) bits active).receipt.events) ∧
      ∀ fuel : ℕ,TrialReentry.reentryBudget S n w ≤ fuel →
      HybridController.run lowered B fuel (samplerConfig trialEntry v S X)=
        (SamplerTree.histories (localPhysicalQubits n)).flatMap (fun resetBits =>
          (SamplerTree.histories w).flatMap (fun bits => [false,true].flatMap (fun active =>
            (HybridController.run lowered B (fuel-(paths resetBits bits active).elapsed)
              (paths resetBits bits active).receipt.last).map
                (HybridController.Frontier.appendReceipt (paths resetBits bits active).receipt)))) := by
  obtain ⟨e,hready⟩ := from_ready_execution n
  refine ⟨e,?_⟩
  intro B fields w cap left i₀ v S X hbasis hS
  let R := TrialReentry.retryFrame fields w cap left n
  let cost := trialPrefixCost S trialCleanup.length
  obtain ⟨cleanupU,cleanupTicks,hticks,hclock,hcleanup⟩ :=
    TrialReentry.dirty_cleanup_continuation B v S fields w cap left X hS
  let paid := HybridController.classicalReceipt (lowerSourceConfig .trialBegin cleanupU R)
    X cleanupTicks (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock setupSource cleanupTicks (sourceConfig trialEntry v S))
  have hRest : RestEmpty R := by
    intro i _hi
    rfl
  obtain ⟨u,readyPaths,hgood,hcontinue⟩ := hready B R w i₀ cleanupU X
    (TrialReentry.retry_ready fields w cap left n i₀ hbasis) hRest
  let paths := fun resetBits bits active => HybridController.FrontierCalls.prepend cleanupTicks paid
    (readyPaths resetBits bits active)
  refine ⟨u,paths,?_,?_⟩
  · intro b bits hbits active
    obtain ⟨hg,hBegin⟩ := hgood b bits hbits active
    have hGood := TrialReinitialization.good_prepend e R w i₀ (u (List.ofFn b)) X b bits active
      (TrialReinitialization.readyBudget n w) cost cleanupTicks (readyPaths (List.ofFn b) bits active) paid
      hg hticks hclock rfl
    refine ⟨?_,safe_append_begin n R paid.events (readyPaths (List.ofFn b) bits active).receipt.events
      (safe_classical n cleanupTicks) hBegin⟩
    simpa only [TrialReentry.reentryBudget,TrialReinitialization.readyBudget,Nat.add_assoc] using hGood
  · intro fuel hfuel
    have htotal : cost+TrialReinitialization.readyBudget n w ≤ fuel := by
      simpa only [cost,TrialReentry.reentryBudget,TrialReinitialization.readyBudget,Nat.add_assoc] using hfuel
    have hcleanupRoom : trialPrefixCost S trialCleanup.length ≤ fuel := by
      change cost ≤ fuel
      omega
    have hreadyRoom : TrialReinitialization.readyBudget n w ≤ fuel-cleanupTicks := by
      change cleanupTicks ≤ cost at hticks
      omega
    rw [hcleanup fuel hcleanupRoom]
    change (HybridController.run lowered B (fuel-cleanupTicks)
      (samplerConfig .trialBegin cleanupU R X)).map (HybridController.Frontier.appendReceipt paid)=_
    rw [hcontinue (fuel-cleanupTicks) hreadyRoom]
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    apply List.flatMap_congr
    intro resetBits _
    apply List.flatMap_congr
    intro bits _
    apply List.flatMap_congr
    intro active _
    change (HybridController.run lowered B
      ((fuel-cleanupTicks)-(readyPaths resetBits bits active).elapsed)
      (readyPaths resetBits bits active).receipt.last).map
        (fun rest => HybridController.Frontier.appendReceipt paid
          (HybridController.Frontier.appendReceipt (readyPaths resetBits bits active).receipt rest))=
      (HybridController.run lowered B (fuel-(cleanupTicks+(readyPaths resetBits bits active).elapsed))
        (readyPaths resetBits bits active).receipt.last).map
          (HybridController.Frontier.appendReceipt
            (HybridController.Frontier.appendReceipt paid (readyPaths resetBits bits active).receipt))
    rw [Nat.sub_sub]
    congr 1
    funext rest
    exact (HybridController.Frontier.appendReceipt_assoc paid (readyPaths resetBits bits active).receipt rest).symm

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.InitializationTrace
