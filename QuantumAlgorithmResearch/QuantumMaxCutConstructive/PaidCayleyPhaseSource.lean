import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInitSource
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPhaseInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyPhaseData
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Original phase production from the four canonical natural input fields.
Initialization, runtime count addition, actual framing, and the fixed loop call
are consecutive physical executions. Initialization and preparation residues
remain in the explicit ledger for the parent's paid residual compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 10000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPhaseSource
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational

inductive Slot where
 | init (k : PaidCayleyInitSource.Slot)
 | prep (k : PaidCayleyPhaseInput.Slot)
 | loop (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot)
 deriving DecidableEq,Fintype
inductive Label (qA qP qV qL : ℕ) where
 | init (l : PaidCayleyInitSource.Label qA qP qV)
 | prep (l : PaidCayleyPhaseInput.Label)
 | loop (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qL)
 | done
 deriving DecidableEq,Fintype
instance (qA qP qV qL : ℕ) : Inhabited (Label qA qP qV qL) := ⟨.init default⟩
abbrev Local := PaidCayleyInitSource.Local × PaidCayleyPhaseInput.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (qA qP qV qL : ℕ) := TM2.Cfg (fun _ : Slot => Bool) (Label qA qP qV qL) Local
abbrev rawSlot : Slot := .init PaidCayleyInitSource.rawSlot
abbrev outputSlot : Slot := .loop Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot

def prepCode (k : PaidCayleyPhaseInput.Slot) : Slot :=
 if k = PaidCayleyPhaseInput.countSlot then .init PaidCayleyInitSource.countSlot
 else if k = PaidCayleyPhaseInput.wordSlot then .init PaidCayleyInitSource.outputSlot
 else if k = PaidCayleyPhaseInput.outputSlot then .loop Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot
 else .prep k

theorem prepCode_inj : Function.Injective prepCode := by
 intro a b h
 simp only [prepCode] at h
 split_ifs at h <;> simp_all [PaidCayleyInitSource.countSlot,PaidCayleyInitSource.outputSlot]

def getInit (v : Local) := v.1
def putInit (v : Local) (w : PaidCayleyInitSource.Local) : Local := (w,v.2)
def getPrep (v : Local) := v.2.1
def putPrep (v : Local) (w : PaidCayleyPhaseInput.Local) : Local := (v.1,w,v.2.2)
def getLoop (v : Local) := v.2.2
def putLoop (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,w)

def program {qA qP qV qL : ℕ}
 (A : TM0.Machine Symbol (Fin (qA+1)))
 (P : TM0.Machine Symbol (Fin (qP+1)))
 (V : TM0.Machine Symbol (Fin (qV+1)))
 (L : TM0.Machine Symbol (Fin (qL+1))) :
 Label qA qP qV qL → TM2.Stmt (fun _ : Slot => Bool) (Label qA qP qV qL) Local
 | .init l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.init Label.init (.prep default)
     getInit putInit (PaidCayleyInitSource.program A P V l)
 | .prep l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt prepCode Label.prep (.loop default)
     getPrep putPrep (PaidCayleyPhaseInput.program l)
 | .loop l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.loop Label.loop .done
     getLoop putLoop (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program L l)
 | .done => .load (fun _ => default) .halt

def input (q r t d : ℕ) : Bits := PaidCayleyInitSource.input q r t d
def initialStack (q r t d : ℕ) : Slot → Bits :=
 Function.update (fun _ => []) rawSlot (input q r t d).reverse
def initial {qA qP qV qL : ℕ} (q r t d : ℕ) : Config qA qP qV qL :=
 TM2.init rawSlot (input q r t d).reverse
theorem initial_state {qA qP qV qL : ℕ} (q r t d : ℕ) :
 (initial (qA:=qA) (qP:=qP) (qV:=qV) (qL:=qL) q r t d).stk = initialStack q r t d := rfl
noncomputable def afterInit (q r t d : ℕ) : Slot → Bits :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Slot.init (initialStack q r t d) (PaidCayleyInitSource.finalState q r t d)
noncomputable def afterPrep (q r t d : ℕ) : Slot → Bits :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame prepCode (afterInit q r t d)
  (PaidCayleyPhaseInput.finalState d (GaussianCodec.encode (CayleyInitData.model q r t d)))
noncomputable def finalState (q r t d : ℕ) : Slot → Bits :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Slot.loop (afterPrep q r t d)
  (Function.update (fun _ => []) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot
   (GaussianCodec.encode (CayleyPhaseData.model q r t d)).reverse)

def loopTime (J G q r t d : ℕ) : ℕ :=
 J*(GaussianIterationSize.sizeBase G (CayleyInitData.pairBound q r t d) (d+3))^2
def budget (D K H J G q r t d : ℕ) : ℕ :=
 PaidCayleyInitSource.budget D K H q r t d +
 PaidCayleyPhaseInput.budget d (GaussianCodec.encode (CayleyInitData.model q r t d)) +
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (CayleyPhaseData.loopInput q r t d).length (loopTime J G q r t d) + 1

private theorem lift {Λ₀ K Λ σ : Type} [DecidableEq K]
 (parent : Λ₀ → TM2.Stmt (fun _ : Slot => Bool) Λ₀ Local)
 (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Λ₀) (ret : Λ₀)
 (get : Local → σ) (put : Local → σ → Local)
 (hg : ∀ v w, get (put v w)=w) (hp : ∀ v w z, put (put v w) z=put v z)
 (hs : ∀ v, put v (get v)=v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
 (hcode : ∀ l,parent (labels l)=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
 (v : Local) (S : Slot → Bits) (a b : K → Bits) (l : Λ) (last : σ) (B : ℕ)
 (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l,get v,a⟩ ⟨none,last,b⟩ B)
 (hS : ∀ k,S (code k)=a k) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution parent ⟨some (labels l),v,S⟩
  ⟨some ret,put v last,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S b⟩ B := by
 obtain ⟨ticks,hr,hc⟩ := e
 obtain ⟨hR,hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
  (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
  (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
  hg hp P parent hcode v ticks _ _ hr
 have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
 refine ⟨ticks,?_,?_⟩
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,Option.map_none,Option.getD_none,hs,hi] using hR
 · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg,Option.map_some,Option.getD_some,hs,hi] using hC.trans_le hc

theorem init_at (q r t d : ℕ) (k : PaidCayleyInitSource.Slot) :
 afterInit q r t d (.init k) = PaidCayleyInitSource.finalState q r t d k :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (fun _ _ h => Slot.init.inj h) k

private theorem init_other (q r t d : ℕ) (j : Slot) (hj : ∀ k,Slot.init k ≠ j) :
 afterInit q r t d j = initialStack q r t d j :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j hj

theorem prep_at (q r t d : ℕ) (k : PaidCayleyPhaseInput.Slot) :
 afterPrep q r t d (prepCode k) =
  PaidCayleyPhaseInput.finalState d (GaussianCodec.encode (CayleyInitData.model q r t d)) k :=
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ prepCode_inj k

private theorem prep_input (q r t d : ℕ) (k : PaidCayleyPhaseInput.Slot) :
 afterInit q r t d (prepCode k) =
 PaidCayleyPhaseInput.initial d (GaussianCodec.encode (CayleyInitData.model q r t d)) k := by
 by_cases hc : k = PaidCayleyPhaseInput.countSlot
 · subst k
   rw [show prepCode PaidCayleyPhaseInput.countSlot = .init PaidCayleyInitSource.countSlot by decide,
     init_at,PaidCayleyInitSource.count_preserved]
   simp [PaidCayleyPhaseInput.initial]
 by_cases hw : k = PaidCayleyPhaseInput.wordSlot
 · subst k
   rw [show prepCode PaidCayleyPhaseInput.wordSlot = .init PaidCayleyInitSource.outputSlot by decide,
     init_at,PaidCayleyInitSource.output]
   simp [PaidCayleyPhaseInput.initial]
 by_cases ho : k = PaidCayleyPhaseInput.outputSlot
 · subst k
   rw [show prepCode PaidCayleyPhaseInput.outputSlot = .loop Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot by decide,
     init_other q r t d _ (by intro i; simp)]
   simp [initialStack,rawSlot,PaidCayleyPhaseInput.initial]
 rw [show prepCode k = .prep k by simp [prepCode,hc,hw,ho],
   init_other q r t d _ (by intro i; simp)]
 simp [initialStack,rawSlot,PaidCayleyPhaseInput.initial,hc,hw]

private theorem loop_input (q r t d : ℕ) (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) :
 afterPrep q r t d (.loop k) =
 Function.update (fun _ => []) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot (CayleyPhaseData.loopInput q r t d).reverse k := by
 by_cases hk : k = Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot
 · subst k
   rw [show Slot.loop Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot = prepCode PaidCayleyPhaseInput.outputSlot by decide,
     prep_at,PaidCayleyPhaseInput.output]
   simp [CayleyPhaseData.loopInput,CayleyPhaseData.initial]
 rw [afterPrep,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ (Slot.loop k) (by
   intro i; simp only [prepCode]; split_ifs <;> simp_all [Ne.symm hk])]
 rw [init_other q r t d _ (by intro i; simp)]
 simp [initialStack,rawSlot,hk]

theorem source_exec {qA qP qV qL : ℕ}
 (A : TM0.Machine Symbol (Fin (qA+1)))
 (P : TM0.Machine Symbol (Fin (qP+1)))
 (V : TM0.Machine Symbol (Fin (qV+1)))
 (L : TM0.Machine Symbol (Fin (qL+1))) (D K H J G : ℕ)
 (hA : ∀ q r t d,Runs A (input q r t d) (RedundantGridTable.encode (CayleyInitData.angle q r t d))
   (PaidCayleyInitSource.angleTime D K H q r t d) (PaidCayleyInitSource.angleTime D K H q r t d))
 (hP : ∀ d,Runs P (natBits d) (RedundantGridTable.encode (CayleyInitData.denominator d))
   (PaidCayleyInitSource.denominatorTime H d) (PaidCayleyInitSource.denominatorTime H d))
 (hV : ∀ x y : Frac,Runs V (RedundantGridTable.encode x++RedundantGridTable.encode y)
   (RedundantGridTable.encode (div x y)) (PaidCayleyInitSource.divTime H x y) (PaidCayleyInitSource.divTime H x y))
 (hL : ∀ n b (z : RedundantCayley.Gaussian),RedundantCayley.PairBound b z →
   Runs L (natBits n++framed (GaussianCodec.encode z)) (GaussianCodec.encode (RedundantCayley.loop z n))
   (J*(GaussianIterationSize.sizeBase G b n)^2) (J*(GaussianIterationSize.sizeBase G b n)^2))
 (q r t d : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A P V L)
 (initial q r t d) ⟨none,default,finalState q r t d⟩ (budget D K H J G q r t d) := by
 have e0 := lift (program A P V L) Slot.init (fun _ _ h => Slot.init.inj h)
   Label.init (.prep default) getInit putInit
   (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (PaidCayleyInitSource.program A P V) (fun _ => rfl)
   default (initialStack q r t d) _ _ default default _
   (PaidCayleyInitSource.source_exec A P V D K H hA hP hV q r t d) (by
     intro k
     change Function.update (fun _ => []) rawSlot (input q r t d).reverse (.init k) =
       Function.update (fun _ => []) PaidCayleyInitSource.rawSlot (input q r t d).reverse k
     by_cases hk : k = PaidCayleyInitSource.rawSlot
     · subst k; simp [rawSlot]
     · rw [Function.update_of_ne (show Slot.init k ≠ rawSlot from fun h => hk (Slot.init.inj h)),
         Function.update_of_ne hk])
 have e1 := lift (program A P V L) prepCode prepCode_inj Label.prep (.loop default) getPrep putPrep
   (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidCayleyPhaseInput.program (fun _ => rfl)
   default (afterInit q r t d) _ _ default default _
   (PaidCayleyPhaseInput.source_exec d (GaussianCodec.encode (CayleyInitData.model q r t d))) (prep_input q r t d)
 have hl := hL (d+3) (CayleyInitData.pairBound q r t d) (CayleyInitData.model q r t d)
   (CayleyInitData.model_bound q r t d)
 have hm : CayleyPhaseData.model q r t d =
   RedundantCayley.loop (CayleyInitData.model q r t d) (d+3) := CayleyPhaseData.model_eq_loop q r t d
 rw [← hm] at hl
 have e2 := lift (program A P V L) Slot.loop (fun _ _ h => Slot.loop.inj h)
   Label.loop .done getLoop putLoop
   (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program L) (fun _ => rfl)
   default (afterPrep q r t d) _ _ default default _
   (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec L _ _ _ _ hl) (loop_input q r t d)
 have e3 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A P V L) ⟨some .done,default,finalState q r t d⟩
   ⟨none,default,finalState q r t d⟩ 1 := ⟨1,rfl,le_rfl⟩
 have hlabel : (default : Label qA qP qV qL) = .init default := rfl
 simpa only [initial,TM2.init,initialStack,afterInit,afterPrep,finalState,budget,loopTime,
   CayleyPhaseData.loopInput,CayleyPhaseData.initial,putInit,putPrep,putLoop,hlabel] using ((e0.trans e1).trans e2).trans e3

theorem output (q r t d : ℕ) :
 finalState q r t d outputSlot =
  (GaussianCodec.encode (CayleyPhaseData.model q r t d)).reverse := by
 rw [finalState,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ (fun _ _ h => Slot.loop.inj h)]
 simp

/-- All initialization banks beyond the two actual preparation inputs survive. -/
theorem init_residual (q r t d : ℕ) (k : PaidCayleyInitSource.Slot)
 (hc : k ≠ PaidCayleyInitSource.countSlot) (ho : k ≠ PaidCayleyInitSource.outputSlot) :
 finalState q r t d (.init k) = PaidCayleyInitSource.finalState q r t d k := by
 rw [finalState,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ (Slot.init k) (by intro i; simp)]
 rw [afterPrep,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ (Slot.init k) (by
   intro i; simp only [prepCode]; split_ifs <;> simp_all [Ne.symm hc,Ne.symm ho])]
 exact init_at q r t d k

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyPhaseSource
