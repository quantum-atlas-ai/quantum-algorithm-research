import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerResetLoop
import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerSamplingExecution
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SdpDuality.ConeSeparation.MatrixOptimizationSharedDefs
import Qatlib.Papers.SingleQuery97.MainResults.ResourceProgram
open Qatlib.Papers.SingleQuery97.MainResults.ResourceProgram
open Qatlib.Concepts.SdpDuality.ConeSeparation
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! The complete actual reset loop, including its classical counter and address
operations. Histories and elapsed receipts are proof observations, not program
registers. Every measured branch, including a zero operator, is retained.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ResetTree
open Turing Matrix

open QuantumAlgorithmResearch.DenseHistory
open scoped Classical BigOperators

abbrev Leaf (n : ℕ) := SamplerTree.Leaf n
abbrev Receipt (n : ℕ) := SamplerTree.Receipt n

def budget (k width wires : ℕ) : ℕ := 128*(k+1)*(width+wires+2)^2

theorem budget_zero (width wires j : ℕ) (hj : j ≤ wires) :
    20*(1+width+j.bits.length)^2 ≤ budget 0 width wires := by
  have hbits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le j
  have hp : (1+width+j.bits.length)^2 ≤ (width+wires+2)^2 :=
    Nat.pow_le_pow_left (by omega) 2
  dsimp only [budget]
  nlinarith

theorem budget_step (k width wires j : ℕ) (hj : j ≤ wires) :
    (10*(1+width)^2+1)+2+50*(1+j.bits.length)^2+budget k width wires ≤
      budget (k+1) width wires := by
  let q := width+wires+2
  have hq : 2 ≤ q := by dsimp only [q]; omega
  have hbits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le j
  have hc : (1+width)^2 ≤ q^2 := Nat.pow_le_pow_left (by dsimp only [q]; omega) 2
  have ha : (1+j.bits.length)^2 ≤ q^2 := Nat.pow_le_pow_left (by dsimp only [q]; omega) 2
  dsimp only [budget]
  change (10*(1+width)^2+1)+2+50*(1+j.bits.length)^2+128*(k+1)*q^2 ≤
    128*(k+1+1)*q^2
  nlinarith only [hq,hc,ha]

def argumentsAt (S : Store) (j : ℕ) : Fin 5 → Bits :=
  fun i => if i=0 then j.bits else S (.operand i)

def oneQuantum (n : ℕ) (S : Store) (j : ℕ)
    (X : Operator (HybridController.Dimension n)) (bit : Bool) :
    Operator (HybridController.Dimension n) :=
  let measured := conjBranch (HybridController.measuredProjector n j.bits bit) X
  if bit then conjBranch (HybridController.knownMatrix n .x (argumentsAt S j)) measured
  else measured

def quantum (n : ℕ) (S : Store) :
    ℕ → Operator (HybridController.Dimension n) → Bits → Operator (HybridController.Dimension n)
  | _,X,[] => X
  | j,X,bit::rest => quantum n S (j+1) (oneQuantum n S j X bit) rest

def nextStore (S : Store) (counter : Bits) (j : ℕ) : Store :=
  Function.update (Function.update S .resetCount counter) (.operand 0) (j+1).bits

def clearedStore (S : Store) : Store :=
  Function.update (Function.update S .resetCount []) (.operand 0) []

def finalLocal (v : Local) : Local := putIO (putCounter v (false,none)) none

def finalConfig {n : ℕ} (v : Local) (S : Store) (j : ℕ)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) :
    HybridController.Configuration (Fintype.card Label) (Fintype.card Bank) n :=
  samplerConfig .maskInitialize (finalLocal v) (clearedStore S) (quantum n S j X bits)

theorem argumentsAt_next (S : Store) (counter : Bits) (j address : ℕ) :
    argumentsAt (nextStore S counter j) address=argumentsAt S address := by
  funext i
  by_cases hi : i=0
  · simp only [argumentsAt,if_pos hi]
  · simp [argumentsAt,nextStore,hi]

theorem oneQuantum_next (n : ℕ) (S : Store) (counter : Bits) (j address : ℕ)
    (X : Operator (HybridController.Dimension n)) (bit : Bool) :
    oneQuantum n (nextStore S counter j) address X bit=oneQuantum n S address X bit := by
  simp only [oneQuantum,argumentsAt_next]

theorem quantum_next (n : ℕ) (S : Store) (counter : Bits) (j address : ℕ)
    (X : Operator (HybridController.Dimension n)) (bits : Bits) :
    quantum n (nextStore S counter j) address X bits=quantum n S address X bits := by
  induction bits generalizing address X with
  | nil => rfl
  | cons bit bits ih =>
    simp only [quantum,oneQuantum_next,ih]

theorem corrected_quantum (n : ℕ) (S : Store) (counter : Bits) (j : ℕ)
    (X : Operator (HybridController.Dimension n)) (bit : Bool)
    (hj : S (.operand 0)=j.bits) :
    resetCorrectedQuantum n (Function.update S .resetCount counter) X bit=
      oneQuantum n S j X bit := by
  have ha : (fun i => Function.update S .resetCount counter (.operand i))=argumentsAt S j := by
    funext i
    by_cases hi : i=0
    · subst i
      simp [argumentsAt,hj]
    · simp [argumentsAt,hi]
  simp only [resetCorrectedQuantum,oneQuantum,Function.update_of_ne (by decide :
    Bank.operand 0≠Bank.resetCount),hj,ha]

theorem cleared_next (S : Store) (counter : Bits) (j : ℕ) :
    clearedStore (nextStore S counter j)=clearedStore S := by
  funext bank
  by_cases hc : bank=Bank.resetCount
  · subst bank
    simp [clearedStore,nextStore]
  · by_cases ha : bank=Bank.operand 0
    · subst bank
      simp [clearedStore,nextStore]
    · simp [clearedStore,nextStore,hc,ha]

theorem finalLocal_next (v : Local) (bit : Bool) :
    finalLocal (putIO (putIO (putCounter v (true,none)) (some bit)) none)=finalLocal v := rfl

theorem finalConfig_cons {n : ℕ} (v : Local) (S : Store) (counter : Bits) (j : ℕ)
    (X : Operator (HybridController.Dimension n)) (bit : Bool) (rest : Bits)
    (hj : S (.operand 0)=j.bits) :
    finalConfig (putIO (putIO (putCounter v (true,none)) (some bit)) none)
      (nextStore S counter j) (j+1)
      (resetCorrectedQuantum n (Function.update S .resetCount counter) X bit) rest=
      finalConfig v S j X (bit::rest) := by
  simp only [finalConfig,finalLocal_next,cleared_next,quantum_next,
    corrected_quantum n S counter j X bit hj,quantum]

def ones : Bits → ℕ
  | [] => 0
  | bit::rest => (if bit then 1 else 0)+ones rest

theorem ones_eq_count (bits : Bits) : ones bits=bits.count true := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => cases bit <;> simp [ones,ih,Nat.add_comm]

def outcomes (events : List HybridController.Event) : Bits :=
  events.filterMap fun e => match e with | .measure _ bit => some bit | _ => none

theorem outcomes_append (a b : List HybridController.Event) :
    outcomes (a++b)=outcomes a++outcomes b := by
  simp only [outcomes,List.filterMap_append]

theorem outcomes_classical (ticks : ℕ) : outcomes (List.replicate ticks .classical)=[] := by
  induction ticks with
  | zero => rfl
  | succ ticks ih => simpa only [List.replicate_succ,outcomes,List.filterMap_cons_none] using ih

theorem correction_outcomes {n : ℕ} (v : Local) (S : Store)
    (X : Operator (HybridController.Dimension n)) (bit : Bool) :
    outcomes (resetCorrectionReceipt v S X bit).events=[bit] := by
  cases bit <;> rfl

structure Good {n : ℕ} (v : Local) (S : Store) (j : ℕ)
    (X : Operator (HybridController.Dimension n)) (bound : ℕ) (bits : Bits)
    (path : Leaf n) : Prop where
  last_eq : path.receipt.last=finalConfig v S j X bits
  public_eq : path.receipt.charge.public=⟨0,0,0,ones bits,bits.length⟩
  outcomes_eq : outcomes path.receipt.events=bits
  elapsed_le : path.elapsed ≤ bound
  classical_le : path.receipt.charge.classical ≤ bound

def extend {n : ℕ} (v : Local) (S : Store) (X : Operator (HybridController.Dimension n))
    (counter : Bits) (bit : Bool) (counterTicks incrementTicks : ℕ)
    (counterPaid incrementPaid : Receipt n) (child : Leaf n) : Leaf n :=
  ⟨counterTicks+resetCorrectionTicks bit+incrementTicks+child.elapsed,
    HybridController.Frontier.appendReceipt counterPaid
      (HybridController.Frontier.appendReceipt
        (resetCorrectionReceipt (putCounter v (true,none))
          (Function.update S .resetCount counter) X bit)
        (HybridController.Frontier.appendReceipt incrementPaid child.receipt))⟩

theorem extend_good {n : ℕ} (v : Local) (S : Store) (j k width wires : ℕ)
    (X : Operator (HybridController.Dimension n)) (counter : Bits) (bit : Bool)
    (rest : Bits) (counterTicks incrementTicks : ℕ)
    (counterPaid incrementPaid : Receipt n) (child : Leaf n)
    (hj : S (.operand 0)=j.bits) (hbound : j ≤ wires)
    (hg : Good (putIO (putIO (putCounter v (true,none)) (some bit)) none)
      (nextStore S counter j) (j+1)
      (resetCorrectedQuantum n (Function.update S .resetCount counter) X bit)
      (budget k width wires) rest child)
    (hct : counterTicks ≤ 10*(1+width)^2+1)
    (hit : incrementTicks ≤ 50*(1+j.bits.length)^2)
    (hcp : counterPaid.charge.classical ≤ 10*(1+width)^2+1)
    (hip : incrementPaid.charge.classical ≤ 50*(1+j.bits.length)^2)
    (hcpub : counterPaid.charge.public=HybridController.zeroPublic)
    (hipub : incrementPaid.charge.public=HybridController.zeroPublic)
    (hco : outcomes counterPaid.events=[]) (hio : outcomes incrementPaid.events=[]) :
    Good v S j X (budget (k+1) width wires) (bit::rest)
      (extend v S X counter bit counterTicks incrementTicks counterPaid incrementPaid child) := by
  constructor
  · change child.receipt.last=finalConfig v S j X (bit::rest)
    rw [hg.last_eq,finalConfig_cons v S counter j X bit rest hj]
  · change counterPaid.charge.public.add
      ((resetCorrectionReceipt (putCounter v (true,none))
        (Function.update S .resetCount counter) X bit).charge.public.add
        (incrementPaid.charge.public.add child.receipt.charge.public))=_
    rw [hcpub,hipub,hg.public_eq]
    change HybridController.zeroPublic.add
      ((⟨0,0,0,(if bit then 1 else 0),1⟩ : HybridController.PublicCharge).add
        (HybridController.zeroPublic.add ⟨0,0,0,ones rest,rest.length⟩))=_
    simp only [HybridController.zeroPublic,HybridController.PublicCharge.add,ones,
      List.length_cons,Nat.add_zero,Nat.zero_add,Nat.add_comm]
  · change outcomes (counterPaid.events++
      ((resetCorrectionReceipt (putCounter v (true,none))
        (Function.update S .resetCount counter) X bit).events++
        (incrementPaid.events++child.receipt.events)))=_
    rw [outcomes_append,outcomes_append,outcomes_append,hco,hio,hg.outcomes_eq,
      correction_outcomes]
    rfl
  · change counterTicks+resetCorrectionTicks bit+incrementTicks+child.elapsed ≤ _
    have hc : resetCorrectionTicks bit ≤ 2 := by cases bit <;> decide
    have hb := budget_step k width wires j hbound
    have hl := hg.elapsed_le
    omega
  · change counterPaid.charge.classical+
      ((resetCorrectionReceipt (putCounter v (true,none))
        (Function.update S .resetCount counter) X bit).charge.classical+
        (incrementPaid.charge.classical+child.receipt.charge.classical)) ≤ _
    change counterPaid.charge.classical+
      (resetCorrectionTicks bit+(incrementPaid.charge.classical+child.receipt.charge.classical)) ≤ _
    have hc : resetCorrectionTicks bit ≤ 2 := by cases bit <;> decide
    have hb := budget_step k width wires j hbound
    have hl := hg.classical_le
    omega

/-- Every real reset history reaches the live mask entry with its own actual
receipt. The remaining-fuel formula is valid for arbitrary following controller
code, so measurement branches of different durations are never synchronized by
pretending that maskInitialize is an absorbing state. -/
theorem execution {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ) (k : ℕ) :
    ∀ (j : ℕ) (v : Local) (S : Store) (input : Bits)
      (X : Operator (HybridController.Dimension n)),
    S .resetCount=input → S (.operand 0)=j.bits → S .counterTemporary=[] →
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input=k → j+k ≤ localPhysicalQubits n →
    ∃ paths : Bits → Leaf n,
      (∀ bits ∈ SamplerTree.histories k,
        Good v S j X (budget k input.length (localPhysicalQubits n)) bits (paths bits)) ∧
      ∀ fuel : ℕ,budget k input.length (localPhysicalQubits n) ≤ fuel →
      HybridController.run lowered B fuel
          (samplerConfig (.decrement .resetCount .borrow) v S X)=
        (SamplerTree.histories k).flatMap (fun bits =>
          (HybridController.run lowered B (fuel-(paths bits).elapsed)
            (paths bits).receipt.last).map
              (HybridController.Frontier.appendReceipt (paths bits).receipt)) := by
  induction k with
  | zero =>
    intro j v S input X hb ha ht hk hj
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
    intro j v S input X hb ha ht hk hj
    have hpos : 0 < Qatlib.Concepts.BitWordCompiler.CanonicalCodec.binaryValue input := by omega
    have hjs : j ≤ localPhysicalQubits n := by omega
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
          Good (v₃ bit) T' (j+1) (X' bit)
            (budget k input.length (localPhysicalQubits n)) bits (paths bits)) ∧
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
        (by simp [T',nextStore,ht]) hvalue' hjnext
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
      exact extend_good v S j k input.length (localPhysicalQubits n) X counter bit rest
        ct (incrementTicks bit) counterPaid (incrementPaid bit) (childPaths bit rest)
        ha hjs (hgoodChild bit rest hrest) hct (hticksI bit) hclockC (hclockI bit)
        rfl rfl (outcomes_classical ct) (outcomes_classical (incrementTicks bit))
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

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeController.ResetTree
