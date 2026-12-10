import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateFrontend
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStatePack
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAccumulate
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinCounters
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

 /-! The complete physical Machin State update in one finite program.

The frontend's four tapes are the actual arithmetic inputs; the packer reads
the actual arithmetic outputs. The final arbitrary arithmetic residue is kept
explicitly for the paid residual compiler, never assumed empty.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateStep

inductive Slot where
  | front (k : PaidMachinStateFrontend.Slot) | accumulate (k : PaidMachinAccumulate.Slot)
  | counters (k : PaidMachinCounters.Slot) | pack (k : PaidMachinStatePack.Slot)
  deriving DecidableEq, Fintype
inductive Label where
  | front (l : PaidMachinStateFrontend.Label) | accumulate (l : PaidMachinAccumulate.Label)
  | counters (l : PaidMachinCounters.Label) | pack (l : PaidMachinStatePack.Label) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.front default⟩
abbrev Local := PaidMachinStateFrontend.Local × PaidMachinAccumulate.Local × PaidMachinCounters.Local × PaidMachinStatePack.Local
instance : Inhabited Local := ⟨(default, default, default, default)⟩
instance : Fintype Local := by
  letI : Fintype PaidMachinAccumulate.Local := inferInstance
  exact inferInstanceAs (Fintype (PaidMachinStateFrontend.Local × PaidMachinAccumulate.Local × PaidMachinCounters.Local × PaidMachinStatePack.Local))
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev outputSlot : Slot := .pack PaidMachinStatePack.outputSlot

def accumulateCode (k : PaidMachinAccumulate.Slot) : Slot :=
  if k = PaidMachinAccumulate.termInputSlot then .front PaidMachinStateFrontend.termSlot
  else if k = PaidMachinAccumulate.accumulatorSlot then .front PaidMachinStateFrontend.accumulatorSlot else .accumulate k
def countersCode (k : PaidMachinCounters.Slot) : Slot :=
  if k = .raw then .front PaidMachinStateFrontend.counterSlot else .counters k
def packCode (k : PaidMachinStatePack.Slot) : Slot :=
  if k = PaidMachinStatePack.countersSlot then .counters .output
  else if k = PaidMachinStatePack.accumulatorSlot then .accumulate PaidMachinAccumulate.outputSlot
  else if k = PaidMachinStatePack.signSlot then .front PaidMachinStateFrontend.signSlot else .pack k

theorem accumulateCode_inj : Function.Injective accumulateCode := by
  intro a b h
  have hn : PaidMachinStateFrontend.termSlot ≠ PaidMachinStateFrontend.accumulatorSlot := by decide
  simp only [accumulateCode] at h
  split_ifs at h <;> simp_all
theorem countersCode_inj : Function.Injective countersCode := by
  intro a b h
  simp only [countersCode] at h
  split_ifs at h <;> simp_all
theorem packCode_inj : Function.Injective packCode := by
  intro a b h
  simp only [packCode] at h
  split_ifs at h <;> simp_all

def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidMachinStateFrontend.Local) : Local := (w, v.2)
def getAccumulate (v : Local) := v.2.1
def putAccumulate (v : Local) (w : PaidMachinAccumulate.Local) : Local := (v.1, w, v.2.2)
def getCounters (v : Local) := v.2.2.1
def putCounters (v : Local) (w : PaidMachinCounters.Local) : Local := (v.1, v.2.1, w, v.2.2.2)
def getPack (v : Local) := v.2.2.2
def putPack (v : Local) (w : PaidMachinStatePack.Local) : Local := (v.1, v.2.1, v.2.2.1, w)
def program (base : ℕ) : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .front l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.accumulate default)
      getFront putFront (PaidMachinStateFrontend.program l)
  | .accumulate l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt accumulateCode Label.accumulate (.counters default)
      getAccumulate putAccumulate (PaidMachinAccumulate.program l)
  | .counters l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt countersCode Label.counters (.pack default)
      getCounters putCounters (PaidMachinCounters.program base l)
  | .pack l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt packCode Label.pack .done getPack putPack (PaidMachinStatePack.program l)
  | .done => .load (fun _ => default) .halt

def encode (s : RedundantMachinRecurrence.State) : Bits := PaidMachinStateFrontend.input s.power s.odd s.negative s.acc
def item (s : RedundantMachinRecurrence.State) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
  RedundantMachinRecurrence.termData s.negative s.power s.odd s.power_pos s.odd_pos
def nextAcc (s : RedundantMachinRecurrence.State) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add s.acc (item s)
def initialStack (s : RedundantMachinRecurrence.State) : Slot → Bits :=
  Function.update (fun _ => []) (.front .raw) (encode s).reverse
noncomputable def afterFront (s : RedundantMachinRecurrence.State) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Slot.front (initialStack s) (PaidMachinStateFrontend.finalState s.power s.odd s.negative s.acc)
noncomputable def afterAccumulate (s : RedundantMachinRecurrence.State) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame accumulateCode (afterFront s) (PaidMachinAccumulate.finalState s.acc (item s))
def counterFinal (base : ℕ) (s : RedundantMachinRecurrence.State) : PaidMachinCounters.Slot → Bits :=
  Function.update (fun _ => []) .output (PaidMachinCounters.output base s.power s.odd).reverse
noncomputable def afterCounters (base : ℕ) (s : RedundantMachinRecurrence.State) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame countersCode (afterAccumulate s) (counterFinal base s)
noncomputable def finalState (base : ℕ) (s : RedundantMachinRecurrence.State) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame packCode (afterCounters base s)
    (PaidMachinStatePack.finalState (s.power * (base * base)) (s.odd + 2) (!s.negative) (nextAcc s))
def budget (base : ℕ) (s : RedundantMachinRecurrence.State) : ℕ :=
  PaidMachinStateFrontend.budget s.power s.odd s.negative s.acc +
    PaidMachinAccumulate.budget s.power s.odd s.negative s.power_pos s.odd_pos s.acc +
    PaidMachinCounters.budget base s.power s.odd +
    PaidMachinStatePack.budget (s.power * (base * base)) (s.odd + 2) (!s.negative) (nextAcc s) + 1

private theorem lift (base : ℕ) {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program base (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S : Slot → Bits) (a b : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, a⟩ ⟨none, last, b⟩ B)
    (hS : ∀ k, S (code k) = a k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base) ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S b⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp M (program base) hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc

private theorem acc_initial (s : RedundantMachinRecurrence.State) :
    (PaidMachinAccumulate.initial s.power s.odd s.negative s.acc).stk =
      Function.update (Function.update (fun _ => []) PaidMachinAccumulate.termInputSlot
        (PaidMachinTerm.input s.power s.odd s.negative).reverse) PaidMachinAccumulate.accumulatorSlot
        (RedundantGridTable.encode s.acc).reverse := by
  funext k
  cases k with
  | term k => cases k with
    | work k => cases k <;> simp [PaidMachinAccumulate.initial, PaidMachinAccumulate.state, PaidMachinAccumulate.termInputSlot, PaidMachinAccumulate.accumulatorSlot]
    | temp => simp [PaidMachinAccumulate.initial, PaidMachinAccumulate.state, PaidMachinAccumulate.termInputSlot, PaidMachinAccumulate.accumulatorSlot]
    | output => simp [PaidMachinAccumulate.initial, PaidMachinAccumulate.state, PaidMachinAccumulate.termInputSlot, PaidMachinAccumulate.accumulatorSlot]
  | addition k => cases k <;> simp [PaidMachinAccumulate.initial, PaidMachinAccumulate.state, PaidMachinAccumulate.termInputSlot, PaidMachinAccumulate.accumulatorSlot]

theorem afterFront_at (s : RedundantMachinRecurrence.State) (k : PaidMachinStateFrontend.Slot) :
    afterFront s (.front k) = PaidMachinStateFrontend.finalState s.power s.odd s.negative s.acc k :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (fun _ _ h => Slot.front.inj h) k
private theorem afterFront_other (s : RedundantMachinRecurrence.State) (j : Slot)
    (h : ∀ k, Slot.front k ≠ j) : afterFront s j = initialStack s j :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
theorem afterAccumulate_at (s : RedundantMachinRecurrence.State) (k : PaidMachinAccumulate.Slot) :
    afterAccumulate s (accumulateCode k) = PaidMachinAccumulate.finalState s.acc (item s) k :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ accumulateCode_inj k
private theorem afterAccumulate_other (s : RedundantMachinRecurrence.State) (j : Slot)
    (h : ∀ k, accumulateCode k ≠ j) : afterAccumulate s j = afterFront s j :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h

private theorem accumulator_input (s : RedundantMachinRecurrence.State) (k : PaidMachinAccumulate.Slot) :
    afterFront s (accumulateCode k) = (PaidMachinAccumulate.initial s.power s.odd s.negative s.acc).stk k := by
  rw [acc_initial]
  by_cases ht : k = PaidMachinAccumulate.termInputSlot
  · subst k
    simp [accumulateCode, afterFront_at, PaidMachinStateFrontend.finalState, PaidMachinStateFrontend.state]
  by_cases ha : k = PaidMachinAccumulate.accumulatorSlot
  · subst k
    simp [accumulateCode, afterFront_at, PaidMachinStateFrontend.finalState, PaidMachinStateFrontend.state]
  rw [show accumulateCode k = .accumulate k by simp [accumulateCode, ht, ha],
    afterFront_other s (.accumulate k) (by intro i; simp)]
  simp [initialStack, ht, ha]

private theorem counter_input (s : RedundantMachinRecurrence.State) (k : PaidMachinCounters.Slot) :
    afterAccumulate s (countersCode k) =
      (TM2.init PaidMachinCounters.Slot.raw (PaidMachinCounters.input s.power s.odd).reverse : PaidMachinCounters.Config).stk k := by
  by_cases hk : k = .raw
  · subst k
    rw [show countersCode .raw = .front PaidMachinStateFrontend.counterSlot by rfl,
      afterAccumulate_other s (.front PaidMachinStateFrontend.counterSlot) (by
        intro i; simp only [accumulateCode]; split_ifs <;> simp [PaidMachinStateFrontend.counterSlot, PaidMachinStateFrontend.termSlot, PaidMachinStateFrontend.accumulatorSlot]),
      afterFront_at]
    rfl
  · rw [show countersCode k = .counters k by simp [countersCode, hk],
      afterAccumulate_other s (.counters k) (by intro i; simp only [accumulateCode]; split_ifs <;> simp),
      afterFront_other s (.counters k) (by intro i; simp)]
    simp [initialStack, TM2.init, hk]

theorem afterCounters_at (base : ℕ) (s : RedundantMachinRecurrence.State) (k : PaidMachinCounters.Slot) :
    afterCounters base s (countersCode k) = counterFinal base s k :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ countersCode_inj k
private theorem afterCounters_other (base : ℕ) (s : RedundantMachinRecurrence.State) (j : Slot)
    (h : ∀ k, countersCode k ≠ j) : afterCounters base s j = afterAccumulate s j :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h

theorem afterCounters_acc (base : ℕ) (s : RedundantMachinRecurrence.State) :
    afterCounters base s (.accumulate PaidMachinAccumulate.outputSlot) = (RedundantGridTable.encode (nextAcc s)).reverse := by
  rw [afterCounters_other base s (.accumulate PaidMachinAccumulate.outputSlot) (by
    intro i; simp only [countersCode]; split_ifs <;> simp)]
  have he : accumulateCode PaidMachinAccumulate.outputSlot = .accumulate PaidMachinAccumulate.outputSlot := by decide
  rw [← he, afterAccumulate_at]
  exact PaidMachinAccumulate.output s.acc (item s)

private theorem pack_input (base : ℕ) (s : RedundantMachinRecurrence.State) (k : PaidMachinStatePack.Slot) :
    afterCounters base s (packCode k) =
      PaidMachinStatePack.initial (s.power * (base * base)) (s.odd + 2) (!s.negative) (nextAcc s) k := by
  by_cases hc : k = PaidMachinStatePack.countersSlot
  · subst k
    rw [show packCode PaidMachinStatePack.countersSlot = .counters .output by rfl]
    have he : countersCode PaidMachinCounters.Slot.output = .counters .output := by rfl
    rw [← he, afterCounters_at]
    rfl
  by_cases ha : k = PaidMachinStatePack.accumulatorSlot
  · subst k
    rw [show packCode PaidMachinStatePack.accumulatorSlot = .accumulate PaidMachinAccumulate.outputSlot by rfl, afterCounters_acc]
    rfl
  by_cases hs : k = PaidMachinStatePack.signSlot
  · subst k
    rw [show packCode PaidMachinStatePack.signSlot = .front PaidMachinStateFrontend.signSlot by rfl,
      afterCounters_other base s (.front PaidMachinStateFrontend.signSlot) (by intro i; simp only [countersCode]; split_ifs <;> simp [PaidMachinStateFrontend.counterSlot, PaidMachinStateFrontend.signSlot]),
      afterAccumulate_other s (.front PaidMachinStateFrontend.signSlot) (by intro i; simp only [accumulateCode]; split_ifs <;> simp [PaidMachinStateFrontend.signSlot, PaidMachinStateFrontend.termSlot, PaidMachinStateFrontend.accumulatorSlot]),
      afterFront_at]
    rfl
  rw [show packCode k = .pack k by simp [packCode, hc, ha, hs],
    afterCounters_other base s (.pack k) (by intro i; simp only [countersCode]; split_ifs <;> simp),
    afterAccumulate_other s (.pack k) (by intro i; simp only [accumulateCode]; split_ifs <;> simp),
    afterFront_other s (.pack k) (by intro i; simp)]
  have hzero : PaidMachinStatePack.initial (s.power * (base * base)) (s.odd + 2) (!s.negative) (nextAcc s) k = [] := by
    cases k with
    | frame k => cases k <;> simp_all [PaidMachinStatePack.initial, PaidMachinStatePack.state, PaidMachinStatePack.countersSlot]
    | sign => exact (hs rfl).elim
    | accumulator => exact (ha rfl).elim
    | copyTemp => rfl
    | output => rfl
  rw [hzero]
  simp [initialStack]

theorem source_prefix (base : ℕ) (s : RedundantMachinRecurrence.State) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base) (TM2.init (.front .raw) (encode s).reverse)
      ⟨some (.counters default), default, afterAccumulate s⟩
      (PaidMachinStateFrontend.budget s.power s.odd s.negative s.acc +
        PaidMachinAccumulate.budget s.power s.odd s.negative s.power_pos s.odd_pos s.acc) := by
  have ef := lift base Slot.front (fun _ _ h => Slot.front.inj h) Label.front (.accumulate default)
    getFront putFront (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidMachinStateFrontend.program (fun _ => rfl) default (initialStack s)
    (PaidMachinStateFrontend.initial s.power s.odd s.negative s.acc).stk
    (PaidMachinStateFrontend.finalState s.power s.odd s.negative s.acc) default default _
    (PaidMachinStateFrontend.source_exec s.power s.odd s.negative s.acc)
    (by
      intro k
      by_cases hk : k = .raw
      · subst k; rfl
      · simp [initialStack, PaidMachinStateFrontend.initial, TM2.init, hk])
  have ea := lift base accumulateCode accumulateCode_inj Label.accumulate (.counters default)
    getAccumulate putAccumulate (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidMachinAccumulate.program (fun _ => rfl) default (afterFront s)
    (PaidMachinAccumulate.initial s.power s.odd s.negative s.acc).stk (PaidMachinAccumulate.finalState s.acc (item s))
    default default _ (PaidMachinAccumulate.source_exec s.power s.odd s.negative s.power_pos s.odd_pos s.acc)
    (accumulator_input s)
  have hlabel : (default : Label) = .front default := rfl
  have hfront : putFront (default : Local) default = default := rfl
  have hacc : putAccumulate (default : Local) default = default := rfl
  simpa only [TM2.init, initialStack, afterFront, afterAccumulate, hlabel, hfront, hacc] using ef.trans ea

theorem source_exec (base : ℕ) (s : RedundantMachinRecurrence.State) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base) (TM2.init (.front .raw) (encode s).reverse)
      ⟨none, default, finalState base s⟩ (budget base s) := by
  have e0 := source_prefix base s
  have e1 := lift base countersCode countersCode_inj Label.counters (.pack default)
    getCounters putCounters (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (PaidMachinCounters.program base) (fun _ => rfl) default (afterAccumulate s)
    (TM2.init PaidMachinCounters.Slot.raw (PaidMachinCounters.input s.power s.odd).reverse : PaidMachinCounters.Config).stk
    (counterFinal base s) default default _ (PaidMachinCounters.source_exec base s.power s.odd) (counter_input s)
  have e2 := lift base packCode packCode_inj Label.pack .done
    getPack putPack (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidMachinStatePack.program (fun _ => rfl) default (afterCounters base s)
    (PaidMachinStatePack.initial (s.power * (base * base)) (s.odd + 2) (!s.negative) (nextAcc s))
    (PaidMachinStatePack.finalState (s.power * (base * base)) (s.odd + 2) (!s.negative) (nextAcc s))
    default default _ (PaidMachinStatePack.source_exec (s.power * (base * base)) (s.odd + 2) (!s.negative) (nextAcc s))
    (pack_input base s)
  have e3 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program base) ⟨some .done, default, finalState base s⟩
      ⟨none, default, finalState base s⟩ 1 := ⟨1, rfl, le_rfl⟩
  simpa only [afterCounters, finalState, budget, putCounters, putPack] using ((e0.trans e1).trans e2).trans e3

theorem output (base : ℕ) (hb : 0 < base) (s : RedundantMachinRecurrence.State) :
    finalState base s outputSlot = (encode (RedundantMachinRecurrence.advance base hb s)).reverse := by
  have he : packCode PaidMachinStatePack.outputSlot = outputSlot := rfl
  rw [← he, finalState, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ packCode_inj, PaidMachinStatePack.output]
  rfl

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinStateStep
