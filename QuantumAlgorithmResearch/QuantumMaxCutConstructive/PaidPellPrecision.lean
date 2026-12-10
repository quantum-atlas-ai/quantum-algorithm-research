import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidClogTwo
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatMultiplication
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionMultiplicationAdditionHandoff
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Actual q and precision production from the sole original positive q word.
Two preserving copies feed intrinsic square and constant multiplication.
The internally constructed clog machine consumes the real positive product;
the original q is retained until the final real handoff. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 10000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecision
inductive Slot where
 | raw | copy (w : Bool) (k : PaidWordCopy.Slot) | hand (k : PaidFractionMultiplicationAdditionHandoff.Slot)
 | square (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot) | scale (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot) | call (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) | join (k : PaidFractionMultiplicationAdditionHandoff.Slot) | output
 deriving DecidableEq,Fintype
inductive Label (qM : ℕ) where
 | copy (w : Bool) (l : PaidWordCopy.Label) | hand (l : PaidFractionMultiplicationAdditionHandoff.Label) | square (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Label)
 | seed | scale (l : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Label) | call (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qM) | join (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
 deriving DecidableEq,Fintype
instance (qM : ℕ) : Inhabited (Label qM) := ⟨.copy false default⟩
abbrev Local := PaidWordCopy.Local × PaidFractionMultiplicationAdditionHandoff.Local × Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Local × Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
abbrev Config (qM : ℕ) := TM2.Cfg (fun _ : Slot => Bool) (Label qM) Local
abbrev rawSlot : Slot := .raw
abbrev outputSlot : Slot := .output
def number (q : ℕ) : ℕ := (q*q)*18000
def precision (q : ℕ) : ℕ := Nat.clog 2 (18000*q^2)
def outputWord (q : ℕ) : Bits := natBits q++natBits (precision q)
theorem number_eq (q : ℕ) : number q=18000*q^2 := by unfold number; ring
def copyCode (w : Bool) (k : PaidWordCopy.Slot) : Slot := if k=PaidWordCopy.sourceSlot then .raw else .copy w k
def handCode : PaidFractionMultiplicationAdditionHandoff.Slot → Slot
 | .first => .copy false .output | .second => .copy true .output | .input => .square .raw | k => .hand k
def scaleCode (k : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot) : Slot := if k=.raw then .square .output else .scale k
def callCode (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) : Slot := if k=.raw then .scale .output else .call k
def joinCode : PaidFractionMultiplicationAdditionHandoff.Slot → Slot | .first => .raw | .second => .call .output | .input => .output | k => .join k
theorem copyCode_inj (w : Bool) : Function.Injective (copyCode w) := by
 intro a b h; simp only [copyCode] at h; split_ifs at h <;> simp_all
theorem handCode_inj : Function.Injective handCode := by intro a b h; cases a <;> cases b <;> simp_all [handCode]
theorem scaleCode_inj : Function.Injective scaleCode := by
 intro a b h; simp only [scaleCode] at h; split_ifs at h <;> simp_all
theorem callCode_inj : Function.Injective callCode := by
 intro a b h; simp only [callCode] at h; split_ifs at h <;> simp_all
theorem joinCode_inj : Function.Injective joinCode := by intro a b h; cases a <;> cases b <;> simp_all [joinCode]
def getCopy (v : Local) := v.1
def putCopy (v : Local) (w : PaidWordCopy.Local) : Local := (w,v.2)
def getHand (v : Local) := v.2.1
def putHand (v : Local) (w : PaidFractionMultiplicationAdditionHandoff.Local) : Local := (v.1,w,v.2.2)
def getMul (v : Local) := v.2.2.1
def putMul (v : Local) (w : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Local) : Local := (v.1,v.2.1,w,v.2.2.2)
def getCall (v : Local) := v.2.2.2
def putCall (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := (v.1,v.2.1,v.2.2.1,w)
def afterCopy {qM : ℕ} (w : Bool) : Label qM := if w then .hand default else .copy true default
def program {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1))) :
 Label qM → TM2.Stmt (fun _ : Slot => Bool) (Label qM) Local
 | .copy w l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (copyCode w) (Label.copy w) (afterCopy w) getCopy putCopy (PaidWordCopy.program l)
 | .hand l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handCode Label.hand (.square default) getHand putHand (PaidFractionMultiplicationAdditionHandoff.program l)
 | .square l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.square Label.square .seed getMul putMul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program l)
 | .seed => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits (.square .output) (natBits 18000) (.goto (fun _ => .scale default))
 | .scale l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt scaleCode Label.scale (.call default) getMul putMul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program l)
 | .call l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt callCode Label.call (.join default) getCall putCall (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M l)
 | .join l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt joinCode Label.join .done getHand putHand (PaidFractionMultiplicationAdditionHandoff.program l)
 | .done => .load (fun _ => default) .halt
def state (raw first second squareRaw squareOut scaledOut callOut output : Bits) : Slot → Bits
 | .raw => raw | .copy false .output => first | .copy true .output => second
 | .square .raw => squareRaw | .square .output => squareOut | .scale .output => scaledOut
 | .call .output => callOut | .output => output | _ => []
def initial {qM : ℕ} (q : ℕ) : Config qM := TM2.init rawSlot (natBits q).reverse
def finalState (q : ℕ) : Slot → Bits := Function.update (fun _ => []) outputSlot (outputWord q).reverse
def callTime (c q : ℕ) := c*(1+(natBits (number q)).length)^6
def budget (c q : ℕ) : ℕ :=
 2*PaidWordCopy.budget (natBits q) + PaidFractionMultiplicationAdditionHandoff.handoffBudget (natBits q).reverse (natBits q).reverse +
 20000*(1+(natBits q++natBits q).length)^3 +
 (1+31*(2*(natBits (q*q)).length+33)) +
 20000*(1+(natBits (q*q)++natBits 18000).length)^3 +
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (number q)).length (callTime c q) +
 PaidFractionMultiplicationAdditionHandoff.handoffBudget (natBits q).reverse (natBits (precision q)).reverse + 1
private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {qM : ℕ} {K Λ σ : Type} [DecidableEq K]
    (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (qM + 1)))
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label qM) (ret : Label qM)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v)
    (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program M (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ) (B : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get v, s⟩ ⟨none, last, t⟩ B)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ B := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P (program M) hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hnc.trans_le hc


private theorem mul_state (bits : Bits) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.state [] [] [] [] [] [] [] [] bits =
 Function.update (fun _ => []) Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.Slot.output bits := by
 funext k; cases k <;> simp [Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.state]
theorem initial_state {qM : ℕ} (q : ℕ) : (initial (qM:=qM) q).stk =
 Function.update (fun _ => []) rawSlot (natBits q).reverse := rfl

private theorem copy_call {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1))) (q : ℕ) (w : Bool) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M)
 ⟨some (.copy w default),default,state (natBits q).reverse (if w then (natBits q).reverse else []) [] [] [] [] [] []⟩
 ⟨some (afterCopy w),default,state (natBits q).reverse (natBits q).reverse (if w then (natBits q).reverse else []) [] [] [] [] []⟩
 (PaidWordCopy.budget (natBits q)) := by
 have e := lift M (copyCode w) (copyCode_inj w) (Label.copy w) (afterCopy w)
  getCopy putCopy (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidWordCopy.program (fun _ => rfl) default
  (state (natBits q).reverse (if w then (natBits q).reverse else []) [] [] [] [] [] [])
  (state (natBits q).reverse (natBits q).reverse (if w then (natBits q).reverse else []) [] [] [] [] [])
  _ _ default default _ (PaidWordCopy.source_exec (natBits q))
  (by intro k; cases w <;> cases k <;> rfl)
  (by intro k; cases w <;> cases k <;> rfl)
  (by
    intro j hj
    cases j with
    | raw => rfl
    | output => rfl
    | square k => cases k <;> rfl
    | scale k => cases k <;> rfl
    | call k => cases k <;> rfl
    | hand k => cases k <;> rfl
    | join k => cases k <;> rfl
    | copy a k => cases w <;> cases a <;> cases k <;> first | rfl | exact (hj .output rfl).elim)
 have hdefault : putCopy (default : Local) default = default := rfl
 simpa only [hdefault] using e


theorem number_positive {q : ℕ} (hq : 0<q) : 0<number q :=
 Nat.mul_pos (Nat.mul_pos hq hq) (by decide)

theorem source_exec {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1))) (c : ℕ)
 (hClog : ∀ N : ℕ,0<N → Runs M (natBits N) (natBits (Nat.clog 2 N))
   (c*(1+(natBits N).length)^6) (c*(1+(natBits N).length)^6))
 (q : ℕ) (hq : 0<q) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial q) ⟨none,default,finalState q⟩ (budget c q) := by
 have e0 := copy_call M q false
 have e1 := copy_call M q true
 have hi : initial (qM:=qM) q=
   ⟨some (.copy false default),default,state (natBits q).reverse [] [] [] [] [] [] []⟩ := by
  unfold initial TM2.init
  congr 1
  funext j
  cases j with
  | copy w k => cases w <;> cases k <;> simp [state,rawSlot]
  | square k => cases k <;> simp [state,rawSlot]
  | scale k => cases k <;> simp [state,rawSlot]
  | call k => cases k <;> simp [state,rawSlot]
  | join k => cases k <;> simp [state,rawSlot]
  | hand k => cases k <;> simp [state,rawSlot]
  | _ => simp [state,rawSlot]
 have eh := PaidFractionMultiplicationAdditionHandoff.source_exec (natBits q).reverse (natBits q).reverse
 simp only [← List.reverse_append] at eh
 have e2 := lift M handCode handCode_inj Label.hand (.square default) getHand putHand
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl) default
  (state (natBits q).reverse (natBits q).reverse (natBits q).reverse [] [] [] [] [])
  (state (natBits q).reverse [] [] (natBits q++natBits q).reverse [] [] [] [])
  _ _ default default _ eh
  (by intro k; cases k <;> rfl) (by intro k; cases k <;> rfl)
  (by
   intro j hj
   cases j with
   | raw => rfl
   | output => rfl
   | copy w k => cases w <;> cases k <;> first | rfl | exact (hj .first rfl).elim | exact (hj .second rfl).elim
   | square k => cases k <;> first | rfl | exact (hj .input rfl).elim
   | scale k => cases k <;> rfl
   | call k => cases k <;> rfl
   | hand k => cases k <;> rfl
   | join k => cases k <;> rfl)
 have e3 := lift M Slot.square (fun _ _ h => Slot.square.inj h) Label.square .seed getMul putMul
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program (fun _ => rfl) default
  (state (natBits q).reverse [] [] (natBits q++natBits q).reverse [] [] [] [])
  (state (natBits q).reverse [] [] [] (natBits (q*q)).reverse [] [] [])
  _ _ default default _ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.source_exec q q)
  (by intro k; cases k <;> rfl) (by intro k; cases k <;> rfl)
  (by
   intro j hj
   cases j with
   | raw => rfl
   | output => rfl
   | copy w k => cases w <;> cases k <;> rfl
   | square k => exact (hj k rfl).elim
   | scale k => cases k <;> rfl
   | call k => cases k <;> rfl
   | hand k => cases k <;> rfl
   | join k => cases k <;> rfl)
 have e4 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M)
  ⟨some .seed,default,state (natBits q).reverse [] [] [] (natBits (q*q)).reverse [] [] []⟩
  ⟨some (.scale default),default,state (natBits q).reverse [] [] [] (natBits (q*q)++natBits 18000).reverse [] [] []⟩
  (1+31*(2*(natBits (q*q)).length+33)) := by
  refine ⟨1,?_,?_⟩
  · simp only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.run_one,TM2.step,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_step,TM2.stepAux]
    congr 2
    funext j
    cases j with
    | square k => cases k <;> simp [state,List.reverse_append]
    | copy w k => cases w <;> cases k <;> simp [state]
    | scale k => cases k <;> simp [state]
    | call k => cases k <;> simp [state]
    | join k => cases k <;> simp [state]
    | hand k => cases k <;> simp [state]
    | _ => simp [state]
  · have hc : (natBits 18000).length=31 := rfl
    simp [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock,program,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.pushBits_clock,state,hc]
 have e5 := lift M scaleCode scaleCode_inj Label.scale (.call default) getMul putMul
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.program (fun _ => rfl) default
  (state (natBits q).reverse [] [] [] (natBits (q*q)++natBits 18000).reverse [] [] [])
  (state (natBits q).reverse [] [] [] [] (natBits (number q)).reverse [] [])
  _ _ default default _ (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.source_exec (q*q) 18000)
  (by intro k; cases k <;> rfl) (by intro k; cases k <;> rfl)
  (by
   intro j hj
   cases j with
   | raw => rfl
   | output => rfl
   | copy w k => cases w <;> cases k <;> rfl
   | square k => cases k <;> first | rfl | exact (hj .raw rfl).elim
   | scale k => cases k <;> first | rfl | exact (hj .output rfl).elim
   | call k => cases k <;> rfl
   | hand k => cases k <;> rfl
   | join k => cases k <;> rfl)
 have hprec : Nat.clog 2 (number q)=precision q := by rw [number_eq]; rfl
 have hc := hClog (number q) (number_positive hq)
 rw [hprec] at hc
 have e6 := lift M callCode callCode_inj Label.call (.join default) getCall putCall
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program M) (fun _ => rfl) default
  (state (natBits q).reverse [] [] [] [] (natBits (number q)).reverse [] [])
  (state (natBits q).reverse [] [] [] [] [] (natBits (precision q)).reverse [])
  _ _ default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec M _ _ _ _ hc)
  (by intro k; cases k <;> rfl) (by intro k; cases k <;> rfl)
  (by
   intro j hj
   cases j with
   | raw => rfl
   | output => rfl
   | copy w k => cases w <;> cases k <;> rfl
   | square k => cases k <;> rfl
   | scale k => cases k <;> first | rfl | exact (hj .raw rfl).elim
   | call k => cases k <;> first | rfl | exact (hj .output rfl).elim
   | hand k => cases k <;> rfl
   | join k => cases k <;> rfl)
 have ej := PaidFractionMultiplicationAdditionHandoff.source_exec (natBits q).reverse (natBits (precision q)).reverse
 simp only [← List.reverse_append] at ej
 have e7 := lift M joinCode joinCode_inj Label.join .done getHand putHand
  (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl) default
  (state (natBits q).reverse [] [] [] [] [] (natBits (precision q)).reverse [])
  (state [] [] [] [] [] [] [] (outputWord q).reverse)
  _ _ default default _ ej
  (by intro k; cases k <;> rfl) (by intro k; cases k <;> rfl)
  (by
   intro j hj
   cases j with
   | raw => exact (hj .first rfl).elim
   | output => exact (hj .input rfl).elim
   | copy w k => cases w <;> cases k <;> rfl
   | square k => cases k <;> rfl
   | scale k => cases k <;> rfl
   | call k => cases k <;> first | rfl | exact (hj .second rfl).elim
   | hand k => cases k <;> rfl
   | join k => cases k <;> rfl)
 have hf : state [] [] [] [] [] [] [] (outputWord q).reverse=finalState q := by
  funext j
  cases j with
  | copy w k => cases w <;> cases k <;> simp [state,finalState,outputSlot]
  | square k => cases k <;> simp [state,finalState,outputSlot]
  | scale k => cases k <;> simp [state,finalState,outputSlot]
  | call k => cases k <;> simp [state,finalState,outputSlot]
  | join k => cases k <;> simp [state,finalState,outputSlot]
  | hand k => cases k <;> simp [state,finalState,outputSlot]
  | _ => simp [state,finalState,outputSlot]
 rw [hf] at e7
 have e8 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some .done,default,finalState q⟩
  ⟨none,default,finalState q⟩ 1 := ⟨1,rfl,le_rfl⟩
 rw [hi]
 simpa only [budget,callTime,putCopy,putHand,putMul,putCall,two_mul,Nat.add_assoc,Bool.false_eq_true,ite_false] using
  (((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8


def width (n : ℕ) : ℕ := 4*n+64
def sourceSize (c n : ℕ) : ℕ :=
 400*(1+width n)^2+40000*(1+width n)^3+31*(2*width n+33)+
 10050*(1+width n+c*(1+width n)^6)^2+2
def sizeBudget (c n : ℕ) : ℕ :=
 (1+n)^2+sourceSize c n+(1+2*width n)^2

theorem sizeBudget_mono (c : ℕ) {m n : ℕ} (hmn : m ≤ n) : sizeBudget c m ≤ sizeBudget c n := by
 unfold sizeBudget sourceSize width
 gcongr

theorem codec_lengths (q : ℕ) :
 (natBits q).length ≤ width (natBits q).length ∧
 (natBits (q*q)).length ≤ width (natBits q).length ∧
 (natBits (number q)).length ≤ width (natBits q).length ∧
 (natBits q++natBits q).length ≤ width (natBits q).length ∧
 (natBits (q*q)++natBits 18000).length ≤ width (natBits q).length := by
 have hs := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.product_bits_length q q
 have hn := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatMultiplication.product_bits_length (q*q) 18000
 have hc : (18000:ℕ).bits.length=15 := rfl
 simp only [hc] at hn
 change (number q).bits.length ≤ (q*q).bits.length+2*15 at hn
 simp only [width,List.length_append,natBits_length]
 exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem precision_length (q : ℕ) (hq : 0<q) :
 (natBits (precision q)).length ≤ width (natBits q).length := by
 have h := PaidClogTwo.output_length (number q) (number_positive hq)
 have hp : Nat.clog 2 (number q)=precision q := by rw [number_eq]; rfl
 rw [hp] at h
 exact h.trans (codec_lengths q).2.2.1

theorem output_length (q : ℕ) (hq : 0<q) :
 (outputWord q).length ≤ 2*width (natBits q).length := by
 have hq' := (codec_lengths q).1
 have hd := precision_length q hq
 simp only [outputWord,List.length_append]
 omega

theorem budget_bound (c q : ℕ) (hq : 0<q) :
 budget c q ≤ sourceSize c (natBits q).length := by
 let w := width (natBits q).length
 obtain ⟨hq',hs,hn,hqq,hsconst⟩ := codec_lengths q
 have hd := precision_length q hq
 have hw := PaidWordCopy.budget_bound (natBits q)
 have hw' : PaidWordCopy.budget (natBits q) ≤ 100*(1+w)^2 :=
  hw.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hq' 1) 2))
 have hh := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths (L:=w) (natBits q).reverse (natBits q).reverse
  (by simpa only [List.length_reverse] using hq') (by simpa only [List.length_reverse] using hq')
 have hj := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths (L:=w) (natBits q).reverse (natBits (precision q)).reverse
  (by simpa only [List.length_reverse] using hq') (by simpa only [List.length_reverse] using hd)
 have hsq := Nat.mul_le_mul_left 20000 (Nat.pow_le_pow_left (Nat.add_le_add_left hqq 1) 3)
 have hscale := Nat.mul_le_mul_left 20000 (Nat.pow_le_pow_left (Nat.add_le_add_left hsconst 1) 3)
 have hseed : 1+31*(2*(natBits (q*q)).length+33) ≤ 1+31*(2*w+33) := by dsimp [w]; omega
 have hcall : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (number q)).length (callTime c q) ≤
 10050*(1+w+c*(1+w)^6)^2 := by
  unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget callTime
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h6 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_left hn 1) 6)
  dsimp [w] at *
  omega
 unfold budget sourceSize
 change 2*PaidWordCopy.budget (natBits q)+
  PaidFractionMultiplicationAdditionHandoff.handoffBudget (natBits q).reverse (natBits q).reverse+
  20000*(1+(natBits q++natBits q).length)^3+
  (1+31*(2*(natBits (q*q)).length+33))+
  20000*(1+(natBits (q*q)++natBits 18000).length)^3+
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits (number q)).length (callTime c q)+
  PaidFractionMultiplicationAdditionHandoff.handoffBudget (natBits q).reverse (natBits (precision q)).reverse+1 ≤
  400*(1+w)^2+40000*(1+w)^3+31*(2*w+33)+10050*(1+w+c*(1+w)^6)^2+2
 change 20000*(1+(natBits q++natBits q).length)^3 ≤ 20000*(1+w)^3 at hsq
 change 20000*(1+(natBits (q*q)++natBits 18000).length)^3 ≤ 20000*(1+w)^3 at hscale
 omega

/-- The actual clog machine is selected internally before the original q. -/
theorem raw_parameters :
 ∃ (states c coefficient : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),
 0<c ∧ 0<coefficient ∧ ∀ q : ℕ,0<q →
 Runs M (natBits q) (natBits q++natBits (Nat.clog 2 (18000*q^2)))
 (coefficient*sizeBudget c (natBits q).length) (coefficient*sizeBudget c (natBits q).length) := by
 obtain ⟨r,c,clog,hc,hClog⟩ := PaidClogTwo.raw_clog
 obtain ⟨states,M,C,hC,hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (program clog) rawSlot outputSlot
 refine ⟨states,c,C,M,hc,hC,?_⟩
 intro q hq
 obtain ⟨ticks,hr,hcost⟩ := source_exec clog c hClog q hq
 have he := hM (natBits q) (outputWord q) ticks default hr
 have hb := hcost.trans (budget_bound c q hq)
 have ho := Nat.pow_le_pow_left (Nat.add_le_add_left (output_length q hq) 1) 2
 have hbound : (1+(natBits q).length)^2+
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (program clog) ticks (initial q)+(1+(outputWord q).length)^2 ≤
  sizeBudget c (natBits q).length := by
  unfold sizeBudget
  omega
 have hm := Nat.mul_le_mul_left C hbound
 exact runs_mono he hm hm

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecision
