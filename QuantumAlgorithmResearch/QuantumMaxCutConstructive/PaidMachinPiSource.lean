import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinCountPreparation
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinScaledAtan
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSubtraction
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! One physical program for the original precision-to-pi pipeline.
The two actual count tapes are fed to actual fixed branch machines. Their
outputs are the subtraction sources, and arithmetic residue remains explicit.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinPiSource

inductive Slot where
  | front (k : PaidMachinCountPreparation.Slot) | call5 (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
  | call239 (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | sub (k : PaidFractionSubtraction.Slot)
  deriving DecidableEq, Fintype
inductive Label (q5 q239 : ℕ) where
  | front (l : PaidMachinCountPreparation.Label) | call5 (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q5)
  | call239 (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label q239) | sub (l : PaidFractionSubtraction.Label) | done
  deriving DecidableEq, Fintype
instance (q5 q239 : ℕ) : Inhabited (Label q5 q239) := ⟨.front default⟩
abbrev Local := PaidMachinCountPreparation.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidFractionSubtraction.Local
instance : Inhabited Local := ⟨(default, default, default, default)⟩
instance : Fintype Local := by
  letI : Fintype PaidFractionAdditionFullPipeline.Local := inferInstance
  letI : Fintype PaidFractionSubtraction.Local := inferInstance
  exact inferInstanceAs (Fintype (PaidMachinCountPreparation.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local × PaidFractionSubtraction.Local))
abbrev Config (q5 q239 : ℕ) := TM2.Cfg (fun _ : Slot => Bool) (Label q5 q239) Local
abbrev outputSlot : Slot := .sub PaidFractionSubtraction.outputSlot

def left (d : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := PaidMachinScaledAtan.scaled 5 16 (d + 3)
def right (d : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := PaidMachinScaledAtan.scaled 239 4 (d + 3)
def time5 (D n : ℕ) : ℕ := D * PaidMachinScaledAtan.sizeBudget 5 D 3 16 n
def time239 (D n : ℕ) : ℕ := D * PaidMachinScaledAtan.sizeBudget 239 D 8 4 n
def call5Code (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) : Slot :=
  if k = Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot then .front PaidMachinCountPreparation.firstSlot else .call5 k
def call239Code (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) : Slot :=
  if k = Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot then .front PaidMachinCountPreparation.secondSlot else .call239 k
def subCode (k : PaidFractionSubtraction.Slot) : Slot :=
  if k = PaidFractionSubtraction.sourceXSlot then .call5 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot
  else if k = PaidFractionSubtraction.sourceYSlot then .call239 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot else .sub k

theorem call5Code_inj : Function.Injective call5Code := by
  intro a b h; simp only [call5Code] at h; split_ifs at h <;> simp_all
theorem call239Code_inj : Function.Injective call239Code := by
  intro a b h; simp only [call239Code] at h; split_ifs at h <;> simp_all
theorem subCode_inj : Function.Injective subCode := by
  intro a b h; simp only [subCode] at h; split_ifs at h <;> simp_all

def getFront (v : Local) := v.1
def putFront (v : Local) (w : PaidMachinCountPreparation.Local) : Local := (w, v.2)
def get5 (v : Local) := v.2.1
def put5 (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1, w, v.2.2)
def get239 (v : Local) := v.2.2.1
def put239 (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1, v.2.1, w, v.2.2.2)
def getSub (v : Local) := v.2.2.2
def putSub (v : Local) (w : PaidFractionSubtraction.Local) : Local := (v.1, v.2.1, v.2.2.1, w)
def program {q5 q239 : ℕ} (M5 : TM0.Machine Symbol (Fin (q5 + 1)))
    (M239 : TM0.Machine Symbol (Fin (q239 + 1))) :
    Label q5 q239 → TM2.Stmt (fun _ : Slot => Bool) (Label q5 q239) Local
  | .front l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.call5 default) getFront putFront (PaidMachinCountPreparation.program l)
  | .call5 l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt call5Code Label.call5 (.call239 default) get5 put5 (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M5 l)
  | .call239 l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt call239Code Label.call239 (.sub default) get239 put239 (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M239 l)
  | .sub l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt subCode Label.sub .done getSub putSub (PaidFractionSubtraction.program l)
  | .done => .load (fun _ => default) .halt

def initialStack (d : ℕ) : Slot → Bits :=
  Function.update (fun _ => []) (.front PaidMachinCountPreparation.rawSlot) (natBits d).reverse
noncomputable def afterFront (d : ℕ) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Slot.front (initialStack d) (PaidMachinCountPreparation.finalState d)
def call5Final (d : ℕ) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot → Bits :=
  Function.update (fun _ => []) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot (RedundantGridTable.encode (left d)).reverse
def call239Final (d : ℕ) : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot → Bits :=
  Function.update (fun _ => []) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot (RedundantGridTable.encode (right d)).reverse
noncomputable def after5 (d : ℕ) : Slot → Bits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame call5Code (afterFront d) (call5Final d)
noncomputable def after239 (d : ℕ) : Slot → Bits := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame call239Code (after5 d) (call239Final d)
noncomputable def finalState (d : ℕ) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame subCode (after239 d) (PaidFractionSubtraction.finalState (left d) (right d))
def budget (D d : ℕ) : ℕ :=
  PaidMachinCountPreparation.budget d + Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (d + 3)).length (time5 D (d + 3)) +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (d + 3)).length (time239 D (d + 3)) +
    PaidFractionSubtraction.budget (left d) (right d) + 1

private theorem lift {q5 q239 : ℕ}
    (M5 : TM0.Machine Symbol (Fin (q5 + 1))) (M239 : TM0.Machine Symbol (Fin (q239 + 1)))
    {K Λ σ : Type} [DecidableEq K] (code : K → Slot) (hinj : Function.Injective code)
    (labels : Λ → Label q5 q239) (ret : Label q5 q239)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program M5 M239 (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local) (S : Slot → Bits) (a b : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get v, a⟩ ⟨none, last, b⟩ B)
    (hS : ∀ k, S (code k) = a k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M5 M239) ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S b⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P (program M5 M239) hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc

theorem afterFront_at (d : ℕ) (k : PaidMachinCountPreparation.Slot) :
    afterFront d (.front k) = PaidMachinCountPreparation.finalState d k :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (fun _ _ h => Slot.front.inj h) k
private theorem afterFront_other (d : ℕ) (j : Slot) (h : ∀ k, Slot.front k ≠ j) :
    afterFront d j = initialStack d j := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
theorem after5_at (d : ℕ) (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) :
    after5 d (call5Code k) = call5Final d k := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ call5Code_inj k
private theorem after5_other (d : ℕ) (j : Slot) (h : ∀ k, call5Code k ≠ j) :
    after5 d j = afterFront d j := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
theorem after239_at (d : ℕ) (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) :
    after239 d (call239Code k) = call239Final d k := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ call239Code_inj k
private theorem after239_other (d : ℕ) (j : Slot) (h : ∀ k, call239Code k ≠ j) :
    after239 d j = after5 d j := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h

private theorem call5_input (d : ℕ) (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) :
    afterFront d (call5Code k) =
      (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := 0) (natBits (d + 3))).stk k := by
  by_cases hk : k = Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot
  · subst k
    rw [show call5Code Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot = .front PaidMachinCountPreparation.firstSlot by rfl, afterFront_at]
    simp [PaidMachinCountPreparation.finalState, PaidMachinCountPreparation.firstSlot, PaidMachinCountPreparation.secondSlot, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, TM2.init]
  · rw [show call5Code k = .call5 k by simp [call5Code, hk], afterFront_other d (.call5 k) (by intro i; simp)]
    simp [initialStack, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, TM2.init, hk]

private theorem call239_input (d : ℕ) (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) :
    after5 d (call239Code k) =
      (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := 0) (natBits (d + 3))).stk k := by
  by_cases hk : k = Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot
  · subst k
    rw [show call239Code Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot = .front PaidMachinCountPreparation.secondSlot by rfl,
      after5_other d (.front PaidMachinCountPreparation.secondSlot) (by intro i; simp only [call5Code]; split_ifs <;> simp [PaidMachinCountPreparation.firstSlot, PaidMachinCountPreparation.secondSlot]),
      afterFront_at]
    simp [PaidMachinCountPreparation.finalState, PaidMachinCountPreparation.firstSlot, PaidMachinCountPreparation.secondSlot, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, TM2.init]
  · rw [show call239Code k = .call239 k by simp [call239Code, hk],
      after5_other d (.call239 k) (by intro i; simp only [call5Code]; split_ifs <;> simp),
      afterFront_other d (.call239 k) (by intro i; simp)]
    simp [initialStack, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, TM2.init, hk]

private theorem sub_initial (d : ℕ) :
    (PaidFractionSubtraction.initial (left d) (right d)).stk =
      Function.update (Function.update (fun _ => []) PaidFractionSubtraction.sourceXSlot (RedundantGridTable.encode (left d)).reverse)
        PaidFractionSubtraction.sourceYSlot (RedundantGridTable.encode (right d)).reverse := by
  funext k
  cases k with
  | negation k => cases k <;> simp [PaidFractionSubtraction.initial, PaidFractionSubtraction.state, PaidFractionNegation.initial,
      PaidFractionNegation.state, PaidFractionSubtraction.sourceXSlot, PaidFractionSubtraction.sourceYSlot]
  | addition k => simp [PaidFractionSubtraction.initial, PaidFractionSubtraction.state, PaidFractionSubtraction.sourceXSlot, PaidFractionSubtraction.sourceYSlot]
  | source => simp [PaidFractionSubtraction.initial, PaidFractionSubtraction.state, PaidFractionSubtraction.sourceXSlot, PaidFractionSubtraction.sourceYSlot]
  | restore => simp [PaidFractionSubtraction.initial, PaidFractionSubtraction.state, PaidFractionSubtraction.sourceXSlot, PaidFractionSubtraction.sourceYSlot]
  | staging => simp [PaidFractionSubtraction.initial, PaidFractionSubtraction.state, PaidFractionSubtraction.sourceXSlot, PaidFractionSubtraction.sourceYSlot]
  | first => simp [PaidFractionSubtraction.initial, PaidFractionSubtraction.state, PaidFractionSubtraction.sourceXSlot, PaidFractionSubtraction.sourceYSlot]
  | temp b => cases b <;> simp [PaidFractionSubtraction.initial, PaidFractionSubtraction.state, PaidFractionSubtraction.sourceXSlot, PaidFractionSubtraction.sourceYSlot]

private theorem sub_input (d : ℕ) (k : PaidFractionSubtraction.Slot) :
    after239 d (subCode k) = (PaidFractionSubtraction.initial (left d) (right d)).stk k := by
  rw [sub_initial]
  by_cases hx : k = PaidFractionSubtraction.sourceXSlot
  · subst k
    rw [show subCode PaidFractionSubtraction.sourceXSlot = .call5 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot by rfl,
      after239_other d (.call5 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot) (by intro i; simp only [call239Code]; split_ifs <;> simp)]
    have he : call5Code Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot = .call5 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot := by rfl
    rw [← he, after5_at]
    simp [call5Final, PaidFractionSubtraction.sourceXSlot, PaidFractionSubtraction.sourceYSlot]
  by_cases hy : k = PaidFractionSubtraction.sourceYSlot
  · subst k
    rw [show subCode PaidFractionSubtraction.sourceYSlot = .call239 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot by rfl]
    have he : call239Code Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot = .call239 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot := rfl
    rw [← he, after239_at]
    simp [call239Final, PaidFractionSubtraction.sourceXSlot, PaidFractionSubtraction.sourceYSlot]
  rw [show subCode k = .sub k by simp [subCode, hx, hy],
    after239_other d (.sub k) (by intro i; simp only [call239Code]; split_ifs <;> simp),
    after5_other d (.sub k) (by intro i; simp only [call5Code]; split_ifs <;> simp),
    afterFront_other d (.sub k) (by intro i; simp)]
  simp [initialStack, hx, hy]

theorem source_exec {q5 q239 : ℕ}
    (M5 : TM0.Machine Symbol (Fin (q5 + 1))) (M239 : TM0.Machine Symbol (Fin (q239 + 1))) (D : ℕ)
    (h5 : ∀ n, Runs M5 (natBits n) (RedundantGridTable.encode (PaidMachinScaledAtan.scaled 5 16 n)) (time5 D n) (time5 D n))
    (h239 : ∀ n, Runs M239 (natBits n) (RedundantGridTable.encode (PaidMachinScaledAtan.scaled 239 4 n)) (time239 D n) (time239 D n))
    (d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M5 M239) (TM2.init (.front PaidMachinCountPreparation.rawSlot) (natBits d).reverse)
      ⟨none, default, finalState d⟩ (budget D d) := by
  have e0 := lift M5 M239 Slot.front (fun _ _ h => Slot.front.inj h) Label.front (.call5 default)
    getFront putFront (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidMachinCountPreparation.program (fun _ => rfl) default (initialStack d) (PaidMachinCountPreparation.initial d).stk (PaidMachinCountPreparation.finalState d)
    default default _ (PaidMachinCountPreparation.source_exec d)
    (by intro k; by_cases hk : k = PaidMachinCountPreparation.rawSlot
        · subst k; rfl
        · simp [initialStack, PaidMachinCountPreparation.initial, TM2.init, hk])
  have e1 := lift M5 M239 call5Code call5Code_inj Label.call5 (.call239 default)
    get5 put5 (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M5) (fun _ => rfl) default (afterFront d)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := q5) (natBits (d + 3))).stk (call5Final d)
    default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M5 _ _ _ _ (h5 (d + 3))) (call5_input d)
  have e2 := lift M5 M239 call239Code call239Code_inj Label.call239 (.sub default)
    get239 put239 (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M239) (fun _ => rfl) default (after5 d)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := q239) (natBits (d + 3))).stk (call239Final d)
    default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M239 _ _ _ _ (h239 (d + 3))) (call239_input d)
  have e3 := lift M5 M239 subCode subCode_inj Label.sub .done
    getSub putSub (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionSubtraction.program (fun _ => rfl) default (after239 d)
    (PaidFractionSubtraction.initial (left d) (right d)).stk (PaidFractionSubtraction.finalState (left d) (right d))
    default default _ (PaidFractionSubtraction.source_exec (left d) (right d)) (sub_input d)
  have e4 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M5 M239) ⟨some .done, default, finalState d⟩
      ⟨none, default, finalState d⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hlabel : (default : Label q5 q239) = .front default := rfl
  simpa only [TM2.init, initialStack, afterFront, after5, after239, finalState, budget,
    putFront, put5, put239, putSub, hlabel] using (((e0.trans e1).trans e2).trans e3).trans e4

theorem output (d : ℕ) : finalState d outputSlot = (RedundantGridTable.encode (RedundantCayley.pi d)).reverse := by
  have he : subCode PaidFractionSubtraction.outputSlot = outputSlot := by decide
  rw [← he, finalState, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ subCode_inj, PaidFractionSubtraction.output]
  rfl

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinPiSource
