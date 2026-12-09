import QuantumAlgorithmResearch.QuantumMaxCutConstructive.CayleyInitData
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordCopy
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual original Cayley initialization, retaining all arithmetic residue.
The three raw machines are fixed before the original natural parameters.
Only the computed numerator/denominator banks are consumed after the core;
the rest of its physical final state is retained in the frame ledger. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInitSource
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational CayleyInitData
abbrev F := PaidCayleyInput.Slot
abbrev R := Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot
abbrev B := PaidBinaryMachineCall.Slot
abbrev N := PaidCayleyNumerators.Slot
abbrev C := PaidWordCopy.Slot
abbrev J := PaidFractionMultiplicationAdditionHandoff.Slot

inductive Slot where
  | front (k : F) | angleCall (k : R) | denominatorCall (k : R) | scale (k : B)
  | core (k : N) | copy (k : C) | real (k : B) | imag (k : B) | hand (k : J)
  deriving DecidableEq, Fintype
inductive Label (qA qP qV : ℕ) where
  | front (l : PaidCayleyInput.Label) | angle (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qA)
  | denominator (l : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Label qP) | scale (l : PaidBinaryMachineCall.Label qV)
  | core (l : PaidCayleyNumerators.Label) | copy (l : PaidWordCopy.Label)
  | real (l : PaidBinaryMachineCall.Label qV) | imag (l : PaidBinaryMachineCall.Label qV)
  | hand (l : PaidFractionMultiplicationAdditionHandoff.Label) | done
  deriving DecidableEq, Fintype
instance (qA qP qV : ℕ) : Inhabited (Label qA qP qV) := ⟨.front default⟩
structure Local where
  front : PaidCayleyInput.Local
  angle : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
  denominator : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local
  scale : PaidBinaryMachineCall.Local
  core : PaidCayleyNumerators.Local
  copy : PaidWordCopy.Local
  real : PaidBinaryMachineCall.Local
  imag : PaidBinaryMachineCall.Local
  hand : PaidFractionMultiplicationAdditionHandoff.Local
noncomputable instance : Fintype Local := by
  letI : Fintype PaidCayleyInput.Local := inferInstance
  letI : Fintype Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local := inferInstance
  letI : Fintype PaidBinaryMachineCall.Local := inferInstance
  letI : Fintype PaidCayleyNumerators.Local := inferInstance
  letI : Fintype PaidWordCopy.Local := inferInstance
  letI : Fintype PaidFractionMultiplicationAdditionHandoff.Local := inferInstance
  exact Fintype.ofInjective (fun v : Local =>
    (v.front, v.angle, v.denominator, v.scale, v.core, v.copy, v.real, v.imag, v.hand)) (by
      intro a b h
      cases a
      cases b
      simpa only [Prod.mk.injEq, Local.mk.injEq] using h)
instance : Inhabited Local := ⟨⟨default, default, default, default, default, default, default, default, default⟩⟩
abbrev Config (qA qP qV : ℕ) := TM2.Cfg (fun _ : Slot => Bool) (Label qA qP qV) Local
abbrev rawSlot : Slot := .front PaidCayleyInput.rawSlot
abbrev countSlot : Slot := .front PaidCayleyInput.countSlot
abbrev outputSlot : Slot := .hand .input

def angleCode (k : R) : Slot :=
  if k = .raw then .front PaidCayleyInput.angleSlot else .angleCall k
def denominatorCode (k : R) : Slot :=
  if k = .raw then .front PaidCayleyInput.denominatorSlot else .denominatorCall k
def scaleCode (k : B) : Slot :=
  if k = PaidBinaryMachineCall.leftSlot then .angleCall .output
  else if k = PaidBinaryMachineCall.rightSlot then .denominatorCall .output else .scale k
def coreCode (k : N) : Slot :=
  if k = PaidCayleyNumerators.inputSlot then .scale PaidBinaryMachineCall.outputSlot else .core k
def copyCode (k : C) : Slot :=
  if k = .source then coreCode PaidCayleyNumerators.denSlot else .copy k
def realCode (k : B) : Slot :=
  if k = PaidBinaryMachineCall.leftSlot then coreCode PaidCayleyNumerators.realNumSlot
  else if k = PaidBinaryMachineCall.rightSlot then coreCode PaidCayleyNumerators.denSlot else .real k
def imagCode (k : B) : Slot :=
  if k = PaidBinaryMachineCall.leftSlot then coreCode PaidCayleyNumerators.imagNumSlot
  else if k = PaidBinaryMachineCall.rightSlot then .copy .output else .imag k
def handCode : J → Slot
  | .first => .real PaidBinaryMachineCall.outputSlot
  | .second => .imag PaidBinaryMachineCall.outputSlot | k => .hand k

theorem angleCode_inj : Function.Injective angleCode := by
  intro a b h; simp only [angleCode] at h; split_ifs at h <;> simp_all
theorem denominatorCode_inj : Function.Injective denominatorCode := by
  intro a b h; simp only [denominatorCode] at h; split_ifs at h <;> simp_all
theorem scaleCode_inj : Function.Injective scaleCode := by
  intro a b h; simp only [scaleCode] at h; split_ifs at h <;> simp_all
theorem coreCode_inj : Function.Injective coreCode := by
  intro a b h; simp only [coreCode] at h; split_ifs at h <;> simp_all
theorem copyCode_inj : Function.Injective copyCode := by
  intro a b h; cases a <;> cases b <;> simp_all [copyCode, coreCode,
    PaidCayleyNumerators.denSlot, PaidCayleyNumerators.inputSlot]
theorem realCode_inj : Function.Injective realCode := by
  intro a b h; simp only [realCode] at h; split_ifs at h <;>
    simp_all [coreCode, PaidCayleyNumerators.realNumSlot, PaidCayleyNumerators.denSlot,
      PaidCayleyNumerators.inputSlot]
theorem imagCode_inj : Function.Injective imagCode := by
  intro a b h; simp only [imagCode] at h; split_ifs at h <;>
    simp_all [coreCode, PaidCayleyNumerators.imagNumSlot, PaidCayleyNumerators.inputSlot]
theorem handCode_inj : Function.Injective handCode := by
  intro a b h; cases a <;> cases b <;> simp_all [handCode]

def putFront (v : Local) (w : PaidCayleyInput.Local) : Local := {v with front := w}
def putAngle (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := {v with angle := w}
def putDenominator (v : Local) (w : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Local) : Local := {v with denominator := w}
def putScale (v : Local) (w : PaidBinaryMachineCall.Local) : Local := {v with scale := w}
def putCore (v : Local) (w : PaidCayleyNumerators.Local) : Local := {v with core := w}
def putCopy (v : Local) (w : PaidWordCopy.Local) : Local := {v with copy := w}
def putReal (v : Local) (w : PaidBinaryMachineCall.Local) : Local := {v with real := w}
def putImag (v : Local) (w : PaidBinaryMachineCall.Local) : Local := {v with imag := w}
def putHand (v : Local) (w : PaidFractionMultiplicationAdditionHandoff.Local) : Local := {v with hand := w}

def program {qA qP qV : ℕ} (A : TM0.Machine Symbol (Fin (qA + 1)))
    (P : TM0.Machine Symbol (Fin (qP + 1))) (V : TM0.Machine Symbol (Fin (qV + 1))) :
    Label qA qP qV → TM2.Stmt (fun _ : Slot => Bool) (Label qA qP qV) Local
  | .front l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.front Label.front (.angle default) Local.front putFront (PaidCayleyInput.program l)
  | .angle l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt angleCode Label.angle (.denominator default) Local.angle putAngle (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program A l)
  | .denominator l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt denominatorCode Label.denominator (.scale default) Local.denominator putDenominator (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program P l)
  | .scale l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt scaleCode Label.scale (.core default) Local.scale putScale (PaidBinaryMachineCall.program V l)
  | .core l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt coreCode Label.core (.copy default) Local.core putCore (PaidCayleyNumerators.program l)
  | .copy l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt copyCode Label.copy (.real default) Local.copy putCopy (PaidWordCopy.program l)
  | .real l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt realCode Label.real (.imag default) Local.real putReal (PaidBinaryMachineCall.program V l)
  | .imag l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt imagCode Label.imag (.hand default) Local.imag putImag (PaidBinaryMachineCall.program V l)
  | .hand l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt handCode Label.hand .done Local.hand putHand (PaidFractionMultiplicationAdditionHandoff.program l)
  | .done => .load (fun _ => default) .halt

def input (q r t d : ℕ) : Bits := PaidCayleyInput.input q r t d
def initialStack (q r t d : ℕ) : Slot → Bits := Function.update (fun _ => []) rawSlot (input q r t d).reverse
def state (raw angleInput precision count a p s : Bits) : Slot → Bits
  | .front (.front .raw) => raw | .front .angle => angleInput | .front .denominator => precision
  | .front (.front .precision) => count | .angleCall .output => a | .denominatorCall .output => p
  | .scale (.call .output) => s | _ => []
def afterFront (q r t d : ℕ) := state [] (input q r t d).reverse (natBits d).reverse (natBits d).reverse [] [] []
def afterAngle (q r t d : ℕ) := state [] [] (natBits d).reverse (natBits d).reverse (RedundantGridTable.encode (angle q r t d)).reverse [] []
def afterDenominator (q r t d : ℕ) := state [] [] [] (natBits d).reverse (RedundantGridTable.encode (angle q r t d)).reverse (RedundantGridTable.encode (denominator d)).reverse []
def afterScale (q r t d : ℕ) := state [] [] [] (natBits d).reverse [] [] (RedundantGridTable.encode (argument q r t d)).reverse
noncomputable def afterCore (q r t d : ℕ) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame coreCode (afterScale q r t d) (PaidCayleyNumerators.finalState (argument q r t d))
noncomputable def afterCopy (q r t d : ℕ) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame copyCode (afterCore q r t d) (PaidWordCopy.finalState (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d))))
noncomputable def afterReal (q r t d : ℕ) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame realCode (afterCopy q r t d) (PaidBinaryMachineCall.finalState (RedundantGridTable.encode (realValue q r t d)))
noncomputable def afterImag (q r t d : ℕ) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame imagCode (afterReal q r t d) (PaidBinaryMachineCall.finalState (RedundantGridTable.encode (imagValue q r t d)))
noncomputable def finalState (q r t d : ℕ) := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame handCode (afterImag q r t d)
  (PaidFractionMultiplicationAdditionHandoff.state [] [] [] []
    ((RedundantGridTable.encode (imagValue q r t d)).reverse ++ (RedundantGridTable.encode (realValue q r t d)).reverse))

def angleTime (D K H q r t d : ℕ) := H * PaidSmallAngleResources.sizeBudget D K q r t d
def denominatorTime (H d : ℕ) := H * (d + 4) ^ 3
def divTime (H : ℕ) (x y : Frac) := H * (1 + (RedundantGridTable.encode x ++ RedundantGridTable.encode y).length) ^ 3
def budget (D K H q r t d : ℕ) : ℕ :=
  PaidCayleyInput.budget q r t d +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (input q r t d).length (angleTime D K H q r t d) +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits d).length (denominatorTime H d) +
  PaidBinaryMachineCall.budget (RedundantGridTable.encode (angle q r t d)) (RedundantGridTable.encode (denominator d)) (divTime H (angle q r t d) (denominator d)) +
  PaidCayleyNumerators.budget (argument q r t d) +
  PaidWordCopy.budget (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d))) +
  PaidBinaryMachineCall.budget (RedundantGridTable.encode (PaidCayleyNumerators.realNum (argument q r t d))) (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d))) (divTime H (PaidCayleyNumerators.realNum (argument q r t d)) (PaidCayleyNumerators.den (argument q r t d))) +
  PaidBinaryMachineCall.budget (RedundantGridTable.encode (PaidCayleyNumerators.imagNum (argument q r t d))) (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d))) (divTime H (PaidCayleyNumerators.imagNum (argument q r t d)) (PaidCayleyNumerators.den (argument q r t d))) +
  PaidFractionMultiplicationAdditionHandoff.handoffBudget (RedundantGridTable.encode (realValue q r t d)).reverse (RedundantGridTable.encode (imagValue q r t d)).reverse + 1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases hj : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using hj)]
    exact (ho j (by simpa using hj)).symm

private theorem lift {Λ₀ K Λ σ : Type} [DecidableEq K]
    (parent : Λ₀ → TM2.Stmt (fun _ : Slot => Bool) Λ₀ Local)
    (code : K → Slot) (hinj : Function.Injective code)
    (labels : Λ → Λ₀) (ret : Λ₀) (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v) (P : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, parent (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (P l))
    (v : Local) (S T : Slot → Bits) (a b : K → Bits) (l : Λ) (last : σ) (fee : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution P ⟨some l, get v, a⟩ ⟨none, last, b⟩ fee)
    (hS : ∀ k, S (code k) = a k) (hT : ∀ k, T (code k) = b k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution parent ⟨some (labels l), v, S⟩ ⟨some ret, put v last, T⟩ fee := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bits => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bits)
    hg hp P parent hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S a hinj hS
  have hf := frame_eq code hinj S T b hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi] using hC.trans_le hc

theorem core_at (q r t d : ℕ) (k : N) :
    afterCore q r t d (coreCode k) = PaidCayleyNumerators.finalState (argument q r t d) k :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ coreCode_inj k
private theorem core_other (q r t d : ℕ) (j : Slot) (h : ∀ k, coreCode k ≠ j) :
    afterCore q r t d j = afterScale q r t d j := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
theorem copy_at (q r t d : ℕ) (k : C) :
    afterCopy q r t d (copyCode k) =
      PaidWordCopy.finalState (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d))) k :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ copyCode_inj k
private theorem copy_other (q r t d : ℕ) (j : Slot) (h : ∀ k, copyCode k ≠ j) :
    afterCopy q r t d j = afterCore q r t d j := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
theorem real_at (q r t d : ℕ) (k : B) :
    afterReal q r t d (realCode k) =
      PaidBinaryMachineCall.finalState (RedundantGridTable.encode (realValue q r t d)) k :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ realCode_inj k
private theorem real_other (q r t d : ℕ) (j : Slot) (h : ∀ k, realCode k ≠ j) :
    afterReal q r t d j = afterCopy q r t d j := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h
theorem imag_at (q r t d : ℕ) (k : B) :
    afterImag q r t d (imagCode k) =
      PaidBinaryMachineCall.finalState (RedundantGridTable.encode (imagValue q r t d)) k :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ imagCode_inj k
private theorem imag_other (q r t d : ℕ) (j : Slot) (h : ∀ k, imagCode k ≠ j) :
    afterImag q r t d j = afterReal q r t d j := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j h

private theorem core_input (q r t d : ℕ) (k : N) :
    afterScale q r t d (coreCode k) =
      (PaidCayleyNumerators.initial (argument q r t d)).stk k := by
  rw [PaidCayleyNumerators.initial_state]
  by_cases hk : k = PaidCayleyNumerators.inputSlot
  · subst k; simp [coreCode, afterScale, state]
  · simp [coreCode, hk, afterScale, state]

private theorem copy_input (q r t d : ℕ) (k : C) :
    afterCore q r t d (copyCode k) =
      (PaidWordCopy.initial (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d)))).stk k := by
  cases k with
  | source =>
    rw [show copyCode .source = coreCode PaidCayleyNumerators.denSlot by rfl, core_at, PaidCayleyNumerators.den_output]
    simp only [PaidWordCopy.initial, PaidWordCopy.state]


  | temporary =>
    rw [show copyCode .temporary = .copy .temporary by rfl, core_other q r t d _ (by intro i; simp only [coreCode]; split_ifs <;> simp)]
    simp only [afterScale, state, PaidWordCopy.initial, PaidWordCopy.state]
  | forward =>
    rw [show copyCode .forward = .copy .forward by rfl, core_other q r t d _ (by intro i; simp only [coreCode]; split_ifs <;> simp)]
    simp only [afterScale, state, PaidWordCopy.initial, PaidWordCopy.state]
  | output =>
    rw [show copyCode .output = .copy .output by rfl, core_other q r t d _ (by intro i; simp only [coreCode]; split_ifs <;> simp)]
    simp only [afterScale, state, PaidWordCopy.initial, PaidWordCopy.state]

private theorem real_input (q r t d : ℕ) (k : B) :
    afterCopy q r t d (realCode k) =
      (PaidBinaryMachineCall.initial (q := 0)
        (RedundantGridTable.encode (PaidCayleyNumerators.realNum (argument q r t d)))
        (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d)))).stk k := by
  by_cases hl : k = PaidBinaryMachineCall.leftSlot
  · subst k
    rw [show realCode PaidBinaryMachineCall.leftSlot = coreCode PaidCayleyNumerators.realNumSlot by rfl,
      copy_other q r t d _ (by intro i; cases i <;> simp [copyCode, coreCode,
        PaidCayleyNumerators.realNumSlot, PaidCayleyNumerators.denSlot, PaidCayleyNumerators.inputSlot]),
      core_at, PaidCayleyNumerators.realNum_output]
    simp only [PaidBinaryMachineCall.initial, PaidBinaryMachineCall.state]
  by_cases hr : k = PaidBinaryMachineCall.rightSlot
  · subst k
    rw [show realCode PaidBinaryMachineCall.rightSlot = copyCode .source by rfl, copy_at]
    simp only [PaidWordCopy.finalState, PaidWordCopy.state, PaidBinaryMachineCall.initial, PaidBinaryMachineCall.state]
  rw [show realCode k = .real k by simp [realCode, hl, hr],
    copy_other q r t d _ (by intro i; cases i <;> simp [copyCode, coreCode]),
    core_other q r t d _ (by intro i; simp only [coreCode]; split_ifs <;> simp)]
  cases k with
  | handoff k => cases k <;> simp_all [afterScale, state, PaidBinaryMachineCall.initial, PaidBinaryMachineCall.state, PaidBinaryMachineCall.leftSlot, PaidBinaryMachineCall.rightSlot]
  | call k => cases k <;> simp_all [afterScale, state, PaidBinaryMachineCall.initial, PaidBinaryMachineCall.state, PaidBinaryMachineCall.leftSlot, PaidBinaryMachineCall.rightSlot]

private theorem imag_input (q r t d : ℕ) (k : B) :
    afterReal q r t d (imagCode k) =
      (PaidBinaryMachineCall.initial (q := 0)
        (RedundantGridTable.encode (PaidCayleyNumerators.imagNum (argument q r t d)))
        (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d)))).stk k := by
  by_cases hl : k = PaidBinaryMachineCall.leftSlot
  · subst k
    rw [show imagCode PaidBinaryMachineCall.leftSlot = coreCode PaidCayleyNumerators.imagNumSlot by rfl,
      real_other q r t d _ (by intro i; simp only [realCode]; split_ifs <;>
        simp [coreCode, PaidCayleyNumerators.imagNumSlot, PaidCayleyNumerators.realNumSlot,
          PaidCayleyNumerators.denSlot, PaidCayleyNumerators.inputSlot]),
      copy_other q r t d _ (by intro i; cases i <;> simp [copyCode, coreCode,
        PaidCayleyNumerators.imagNumSlot, PaidCayleyNumerators.denSlot, PaidCayleyNumerators.inputSlot]),
      core_at, PaidCayleyNumerators.imagNum_output]
    simp only [PaidBinaryMachineCall.initial, PaidBinaryMachineCall.state]
  by_cases hr : k = PaidBinaryMachineCall.rightSlot
  · subst k
    rw [show imagCode PaidBinaryMachineCall.rightSlot = copyCode .output by rfl,
      real_other q r t d _ (by intro i; simp only [realCode]; split_ifs <;> simp [copyCode, coreCode]),
      copy_at]
    simp only [PaidWordCopy.finalState, PaidWordCopy.state, PaidBinaryMachineCall.initial, PaidBinaryMachineCall.state]
  rw [show imagCode k = .imag k by simp [imagCode, hl, hr],
    real_other q r t d _ (by intro i; simp only [realCode]; split_ifs <;> simp [coreCode]),
    copy_other q r t d _ (by intro i; cases i <;> simp [copyCode, coreCode]),
    core_other q r t d _ (by intro i; simp only [coreCode]; split_ifs <;> simp)]
  cases k with
  | handoff k => cases k <;> simp_all [afterScale, state, PaidBinaryMachineCall.initial, PaidBinaryMachineCall.state, PaidBinaryMachineCall.leftSlot, PaidBinaryMachineCall.rightSlot]
  | call k => cases k <;> simp_all [afterScale, state, PaidBinaryMachineCall.initial, PaidBinaryMachineCall.state, PaidBinaryMachineCall.leftSlot, PaidBinaryMachineCall.rightSlot]

private theorem hand_input (q r t d : ℕ) (k : J) :
    afterImag q r t d (handCode k) = PaidFractionMultiplicationAdditionHandoff.state
      (RedundantGridTable.encode (realValue q r t d)).reverse
      (RedundantGridTable.encode (imagValue q r t d)).reverse [] [] [] k := by
  cases k with
  | first =>
    rw [show handCode .first = realCode PaidBinaryMachineCall.outputSlot by rfl,
      imag_other q r t d _ (by intro i; simp only [imagCode]; split_ifs <;> simp [realCode, coreCode]),
      real_at]
    simp only [PaidBinaryMachineCall.finalState, PaidBinaryMachineCall.state, PaidFractionMultiplicationAdditionHandoff.state]
  | second =>
    rw [show handCode .second = imagCode PaidBinaryMachineCall.outputSlot by rfl, imag_at]
    simp only [PaidBinaryMachineCall.finalState, PaidBinaryMachineCall.state, PaidFractionMultiplicationAdditionHandoff.state]
  | tempFirst =>
    rw [show handCode .tempFirst = .hand .tempFirst by rfl,
      imag_other q r t d _ (by intro i; simp only [imagCode]; split_ifs <;> simp [coreCode]),
      real_other q r t d _ (by intro i; simp only [realCode]; split_ifs <;> simp [coreCode]),
      copy_other q r t d _ (by intro i; cases i <;> simp [copyCode, coreCode]),
      core_other q r t d _ (by intro i; simp only [coreCode]; split_ifs <;> simp)]
    simp only [afterScale, state, PaidFractionMultiplicationAdditionHandoff.state]
  | tempSecond =>
    rw [show handCode .tempSecond = .hand .tempSecond by rfl,
      imag_other q r t d _ (by intro i; simp only [imagCode]; split_ifs <;> simp [coreCode]),
      real_other q r t d _ (by intro i; simp only [realCode]; split_ifs <;> simp [coreCode]),
      copy_other q r t d _ (by intro i; cases i <;> simp [copyCode, coreCode]),
      core_other q r t d _ (by intro i; simp only [coreCode]; split_ifs <;> simp)]
    simp only [afterScale, state, PaidFractionMultiplicationAdditionHandoff.state]
  | input =>
    rw [show handCode .input = .hand .input by rfl,
      imag_other q r t d _ (by intro i; simp only [imagCode]; split_ifs <;> simp [coreCode]),
      real_other q r t d _ (by intro i; simp only [realCode]; split_ifs <;> simp [coreCode]),
      copy_other q r t d _ (by intro i; cases i <;> simp [copyCode, coreCode]),
      core_other q r t d _ (by intro i; simp only [coreCode]; split_ifs <;> simp)]
    simp only [afterScale, state, PaidFractionMultiplicationAdditionHandoff.state]




theorem source_exec {qA qP qV : ℕ} (A : TM0.Machine Symbol (Fin (qA + 1)))
    (P : TM0.Machine Symbol (Fin (qP + 1))) (V : TM0.Machine Symbol (Fin (qV + 1)))
    (D K H : ℕ)
    (hA : ∀ q r t d, Runs A (input q r t d) (RedundantGridTable.encode (angle q r t d))
      (angleTime D K H q r t d) (angleTime D K H q r t d))
    (hP : ∀ d, Runs P (natBits d) (RedundantGridTable.encode (denominator d))
      (denominatorTime H d) (denominatorTime H d))
    (hV : ∀ x y : Frac, Runs V (RedundantGridTable.encode x ++ RedundantGridTable.encode y)
      (RedundantGridTable.encode (div x y)) (divTime H x y) (divTime H x y))
    (q r t d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A P V)
      (TM2.init rawSlot (input q r t d).reverse)
      ⟨none, default, finalState q r t d⟩ (budget D K H q r t d) := by
  have e0 := lift (program A P V) Slot.front (fun _ _ h => Slot.front.inj h) Label.front (.angle default)
    Local.front putFront (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidCayleyInput.program (fun _ => rfl) default
    (initialStack q r t d) (afterFront q r t d)
    (PaidCayleyInput.initial q r t d).stk (PaidCayleyInput.finalState q r t d)
    default default _ (PaidCayleyInput.source_exec q r t d)
    (by
      intro k
      cases k with
      | front k => cases k <;> simp [initialStack, rawSlot, input, PaidCayleyInput.initial, TM2.init]
      | _ => simp [initialStack, rawSlot, PaidCayleyInput.initial, TM2.init])
    (by
      intro k
      cases k with
      | front k => cases k <;> simp [afterFront, state, PaidCayleyInput.finalState, PaidCayleyInput.state]
      | _ => simp [afterFront, state, input, PaidCayleyInput.finalState, PaidCayleyInput.state])
    (by
      intro j hj
      cases j with
      | front k => exact (hj k rfl).elim
      | angleCall k => cases k <;> simp [afterFront, state, initialStack, rawSlot]
      | denominatorCall k => cases k <;> simp [afterFront, state, initialStack, rawSlot]
      | scale k => cases k <;> rename_i k <;> cases k <;> simp [afterFront, state, initialStack, rawSlot]
      | core k => simp [afterFront, state, initialStack, rawSlot]
      | copy k => simp [afterFront, state, initialStack, rawSlot]
      | real k => simp [afterFront, state, initialStack, rawSlot]
      | imag k => simp [afterFront, state, initialStack, rawSlot]
      | hand k => simp [afterFront, state, initialStack, rawSlot])

  have e1 := lift (program A P V) angleCode angleCode_inj Label.angle (.denominator default)
    Local.angle putAngle (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program A) (fun _ => rfl) default (afterFront q r t d) (afterAngle q r t d)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := qA) (input q r t d)).stk
    (Function.update (fun _ => []) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot (RedundantGridTable.encode (angle q r t d)).reverse)
    default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec A _ _ _ _ (hA q r t d))
    (by intro k; cases k <;> simp [angleCode, afterFront, state, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, TM2.init])
    (by intro k; cases k <;> simp [angleCode, afterAngle, state])
    (by
      intro j hj
      cases j <;> rename_i k
      all_goals try (solve | simp [afterFront, afterAngle, state])
      all_goals cases k
      all_goals first
        | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot rfl).elim
        | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot rfl).elim
        | solve | simp [afterFront, afterAngle, state]
        | skip
      all_goals rename_i k; cases k
      all_goals first
        | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot rfl).elim
        | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot rfl).elim
        | simp [afterFront, afterAngle, state])

  have e2 := lift (program A P V) denominatorCode denominatorCode_inj Label.denominator (.scale default)
    Local.denominator putDenominator (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.program P) (fun _ => rfl) default (afterAngle q r t d) (afterDenominator q r t d)
    (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := qP) (natBits d)).stk
    (Function.update (fun _ => []) Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot (RedundantGridTable.encode (denominator d)).reverse)
    default default _ (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.source_exec P _ _ _ _ (hP d))
    (by intro k; cases k <;> simp [denominatorCode, afterAngle, state, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, TM2.init])
    (by intro k; cases k <;> simp [denominatorCode, afterDenominator, state])
    (by
      intro j hj
      cases j <;> rename_i k
      all_goals try (solve | simp [afterAngle, afterDenominator, state])
      all_goals cases k
      all_goals first
        | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot rfl).elim
        | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot rfl).elim
        | solve | simp [afterAngle, afterDenominator, state]
        | skip
      all_goals rename_i k; cases k
      all_goals first
        | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot rfl).elim
        | exact (hj Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot rfl).elim
        | simp [afterAngle, afterDenominator, state])

  have e3 := lift (program A P V) scaleCode scaleCode_inj Label.scale (.core default)
    Local.scale putScale (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (PaidBinaryMachineCall.program V) (fun _ => rfl) default (afterDenominator q r t d) (afterScale q r t d)
    (PaidBinaryMachineCall.initial (q := qV) (RedundantGridTable.encode (angle q r t d))
      (RedundantGridTable.encode (denominator d))).stk
    (PaidBinaryMachineCall.finalState (RedundantGridTable.encode (argument q r t d)))
    default default _ (PaidBinaryMachineCall.source_exec V _ _ _ _ _ (hV (angle q r t d) (denominator d)))
    (by intro k; cases k <;> rename_i k <;> cases k <;>
      simp [scaleCode, afterDenominator, state, PaidBinaryMachineCall.initial,
        PaidBinaryMachineCall.state, PaidBinaryMachineCall.leftSlot, PaidBinaryMachineCall.rightSlot])
    (by intro k; cases k <;> rename_i k <;> cases k <;>
      simp [scaleCode, afterScale, state, PaidBinaryMachineCall.finalState,
        PaidBinaryMachineCall.state, PaidBinaryMachineCall.leftSlot, PaidBinaryMachineCall.rightSlot])
    (by
      intro j hj
      cases j <;> rename_i k
      all_goals try (solve | simp [afterDenominator, afterScale, state])
      all_goals cases k
      all_goals first
        | exact (hj PaidBinaryMachineCall.leftSlot rfl).elim
        | exact (hj PaidBinaryMachineCall.rightSlot rfl).elim
        | exact (hj PaidBinaryMachineCall.outputSlot rfl).elim
        | solve | simp [afterDenominator, afterScale, state]
        | skip
      all_goals rename_i k; cases k
      all_goals first
        | exact (hj PaidBinaryMachineCall.leftSlot rfl).elim
        | exact (hj PaidBinaryMachineCall.rightSlot rfl).elim
        | exact (hj PaidBinaryMachineCall.outputSlot rfl).elim
        | simp [afterDenominator, afterScale, state])

  have e4 := lift (program A P V) coreCode coreCode_inj Label.core (.copy default)
    Local.core putCore (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidCayleyNumerators.program (fun _ => rfl) default (afterScale q r t d) (afterCore q r t d)
    (PaidCayleyNumerators.initial (argument q r t d)).stk (PaidCayleyNumerators.finalState (argument q r t d))
    default default _ (PaidCayleyNumerators.source_exec (argument q r t d)) (core_input q r t d)
    (core_at q r t d) (fun j hj => core_other q r t d j hj)
  have e5 := lift (program A P V) copyCode copyCode_inj Label.copy (.real default)
    Local.copy putCopy (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidWordCopy.program (fun _ => rfl) default (afterCore q r t d) (afterCopy q r t d)
    (PaidWordCopy.initial (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d)))).stk
    (PaidWordCopy.finalState (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d))))
    default default _ (PaidWordCopy.source_exec _) (copy_input q r t d)
    (copy_at q r t d) (fun j hj => copy_other q r t d j hj)
  have e6 := lift (program A P V) realCode realCode_inj Label.real (.imag default)
    Local.real putReal (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (PaidBinaryMachineCall.program V) (fun _ => rfl) default (afterCopy q r t d) (afterReal q r t d)
    (PaidBinaryMachineCall.initial (q := qV)
      (RedundantGridTable.encode (PaidCayleyNumerators.realNum (argument q r t d)))
      (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d)))).stk
    (PaidBinaryMachineCall.finalState (RedundantGridTable.encode (realValue q r t d)))
    default default _ (PaidBinaryMachineCall.source_exec V _ _ _ _ _
      (hV (PaidCayleyNumerators.realNum (argument q r t d)) (PaidCayleyNumerators.den (argument q r t d))))
    (real_input q r t d) (real_at q r t d) (fun j hj => real_other q r t d j hj)
  have e7 := lift (program A P V) imagCode imagCode_inj Label.imag (.hand default)
    Local.imag putImag (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (PaidBinaryMachineCall.program V) (fun _ => rfl) default (afterReal q r t d) (afterImag q r t d)
    (PaidBinaryMachineCall.initial (q := qV)
      (RedundantGridTable.encode (PaidCayleyNumerators.imagNum (argument q r t d)))
      (RedundantGridTable.encode (PaidCayleyNumerators.den (argument q r t d)))).stk
    (PaidBinaryMachineCall.finalState (RedundantGridTable.encode (imagValue q r t d)))
    default default _ (PaidBinaryMachineCall.source_exec V _ _ _ _ _
      (hV (PaidCayleyNumerators.imagNum (argument q r t d)) (PaidCayleyNumerators.den (argument q r t d))))
    (imag_input q r t d) (imag_at q r t d) (fun j hj => imag_other q r t d j hj)
  have e8 := lift (program A P V) handCode handCode_inj Label.hand .done
    Local.hand putHand (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFractionMultiplicationAdditionHandoff.program (fun _ => rfl) default (afterImag q r t d) (finalState q r t d)
    _ _ default default _
    (PaidFractionMultiplicationAdditionHandoff.source_exec
      (RedundantGridTable.encode (realValue q r t d)).reverse
      (RedundantGridTable.encode (imagValue q r t d)).reverse)
    (hand_input q r t d)
    (fun k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ handCode_inj k)
    (fun j hj => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside _ _ _ j hj)
  have e9 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program A P V) ⟨some .done, default, finalState q r t d⟩
      ⟨none, default, finalState q r t d⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hlabel : (default : Label qA qP qV) = .front default := rfl
  simpa only [initialStack, budget, TM2.init, hlabel] using ((((((((e0.trans e1).trans e2).trans e3).trans e4).trans e5).trans e6).trans e7).trans e8).trans e9

theorem output (q r t d : ℕ) :
    finalState q r t d outputSlot = (GaussianCodec.encode (model q r t d)).reverse := by
  unfold finalState
  rw [show outputSlot = handCode .input by rfl, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at _ _ _ handCode_inj]
  simp only [PaidFractionMultiplicationAdditionHandoff.state, CayleyInitData.model_eq,
    GaussianCodec.encode, List.reverse_append]

theorem count_preserved (q r t d : ℕ) :
    finalState q r t d countSlot = (natBits d).reverse := by
  unfold finalState
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside handCode _ _ countSlot (by intro i; cases i <;> simp [handCode, countSlot]),
    imag_other q r t d _ (by intro i; simp only [imagCode]; split_ifs <;> simp [coreCode, countSlot]),
    real_other q r t d _ (by intro i; simp only [realCode]; split_ifs <;> simp [coreCode, countSlot]),
    copy_other q r t d _ (by intro i; cases i <;> simp [copyCode, coreCode, countSlot]),
    core_other q r t d _ (by intro i; simp only [coreCode]; split_ifs <;> simp [countSlot])]
  rfl

/-- Every core bank except the three physically consumed result banks survives
unchanged; no residual state is reset when producing the Gaussian output. -/
theorem core_residual (q r t d : ℕ) (k : N)
    (hd : k ≠ PaidCayleyNumerators.denSlot)
    (hr : k ≠ PaidCayleyNumerators.realNumSlot)
    (hi : k ≠ PaidCayleyNumerators.imagNumSlot) :
    finalState q r t d (coreCode k) = PaidCayleyNumerators.finalState (argument q r t d) k := by
  unfold finalState
  rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside handCode _ _ (coreCode k) (by
      intro i
      cases i <;> simp only [handCode, coreCode] <;> split_ifs <;> simp),
    imag_other q r t d _ (by
      intro i
      simp only [imagCode]
      split_ifs
      · exact fun h => hi (coreCode_inj h).symm
      · simp only [coreCode]; split_ifs <;> simp
      · simp only [coreCode]; split_ifs <;> simp),
    real_other q r t d _ (by
      intro i
      simp only [realCode]
      split_ifs
      · exact fun h => hr (coreCode_inj h).symm
      · exact fun h => hd (coreCode_inj h).symm
      · simp only [coreCode]; split_ifs <;> simp),
    copy_other q r t d _ (by
      intro i
      cases i with
      | source =>
        change coreCode PaidCayleyNumerators.denSlot ≠ coreCode k
        exact fun h => hd (coreCode_inj h).symm
      | temporary => simp only [copyCode, coreCode]; split_ifs <;> simp_all
      | forward => simp only [copyCode, coreCode]; split_ifs <;> simp_all
      | output => simp only [copyCode, coreCode]; split_ifs <;> simp_all),
    core_at]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidCayleyInitSource
