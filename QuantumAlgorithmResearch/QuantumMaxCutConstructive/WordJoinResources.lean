import QuantumAlgorithmResearch.QuantumMaxCutConstructive.WordJoinData
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoinRead
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoinAdderCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.CanonicalNatAddition
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSource.DenseHistoryOracleWord
open Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! Resource envelope for joining two framed canonical gate words. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.WordJoinResources
open WordJoinData

namespace Source
open PaidWordJoin

/-- The frame of a transfer updates exactly the source and destination. -/
theorem move_frame (stage : Move) (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame (moveCode stage) saved
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] ((saved (moveCode stage 0)).reverse ++ saved (moveCode stage 1))) =
    Function.update (Function.update saved (moveCode stage 0) []) (moveCode stage 1)
      ((saved (moveCode stage 0)).reverse ++ saved (moveCode stage 1)) := by
  let code := moveCode stage
  let before := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair (saved (code 0)) (saved (code 1))
  let after := Function.update (Function.update before 0 []) 1
    ((saved (code 0)).reverse ++ saved (code 1))
  have hb : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code saved before = saved := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code saved before (moveCode_injective stage)
    intro k
    fin_cases k <;> rfl
  have ha : after = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair [] ((saved (code 0)).reverse ++ saved (code 1)) := by
    funext k
    fin_cases k <;> simp [after, before, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackPair]
  rw [← ha, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code saved _ (moveCode_injective stage),
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code saved _ (moveCode_injective stage), hb]

/-- The checked outer field changes the reader and the payload bank. -/
theorem outer_frame (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (n : ℕ) (tail : Bits)
    (hr : saved (.bank .reader) = natBits n ++ tail)
    (hm : saved (.bank .markers) = []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame outerCode saved
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple tail [] (n.bits.reverse ++ saved (.bank .payload))) =
    Function.update (Function.update saved (.bank .reader) tail) (.bank .payload)
      (n.bits.reverse ++ saved (.bank .payload)) := by
  let before := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple (natBits n ++ tail) [] (saved (.bank .payload))
  let after := Function.update (Function.update before 0 tail) 2
    (n.bits.reverse ++ saved (.bank .payload))
  have hb : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame outerCode saved before = saved := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same outerCode saved before PaidWordJoinRead.outerCode_injective
    intro k
    fin_cases k <;> simp [outerCode, before, hr, hm]
  have ha : after = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple tail [] (n.bits.reverse ++ saved (.bank .payload)) := by
    funext k
    fin_cases k <;> simp [after, before, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Parsing.triple]
  rw [← ha, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update outerCode saved _ PaidWordJoinRead.outerCode_injective,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update outerCode saved _ PaidWordJoinRead.outerCode_injective, hb]
  rfl

/-- The prefix transfer updates only its consumed counter, reader and segment. -/
theorem take_frame (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (bits tail : Bits)
    (ht : saved (.bank .takeTemp) = [])
    (hr : saved (.bank .reader) = bits ++ tail) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame takeCode saved
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad [] [] tail (bits.reverse ++ saved (.bank .segment))) =
    Function.update (Function.update (Function.update saved (.bank .counter) [])
      (.bank .reader) tail) (.bank .segment) (bits.reverse ++ saved (.bank .segment)) := by
  let before := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad (saved (.bank .counter)) [] (bits++tail) (saved (.bank .segment))
  let after := Function.update (Function.update (Function.update before 0 []) 2 tail) 3
    (bits.reverse ++ saved (.bank .segment))
  have hb : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame takeCode saved before = saved := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same takeCode saved before takeCode_injective
    intro k
    fin_cases k <;> simp [takeCode, before, ht, hr]
  have ha : after = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad [] [] tail (bits.reverse ++ saved (.bank .segment)) := by
    funext k
    fin_cases k <;> simp [after, before, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Preparation.quad]
  rw [← ha, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update takeCode saved _ takeCode_injective,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update takeCode saved _ takeCode_injective,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update takeCode saved _ takeCode_injective, hb]
  rfl

/-- Re-emitting an inner header updates only reader, value and header banks. -/
theorem read_frame (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (n : ℕ) (tail : Bits)
    (hr : saved (.bank .reader) = natBits n ++ tail)
    (hm : saved (.bank .markers) = []) (hp : saved (.bank .payload) = [])
    (hc : saved (.bank .counter) = []) (ht : saved (.bank .temp) = []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved
      (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store tail [] [] n.bits [] ((natBits n).reverse ++ saved (.bank .header))) =
    Function.update (Function.update (Function.update saved (.bank .reader) tail)
      (.bank .counter) n.bits) (.bank .header) ((natBits n).reverse ++ saved (.bank .header)) := by
  let before := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store (natBits n ++ tail) [] [] [] [] (saved (.bank .header))
  let after := Function.update (Function.update (Function.update before .reader tail)
    .value n.bits) .output ((natBits n).reverse ++ saved (.bank .header))
  have hb : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved before = saved := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved before PaidWordJoinRead.readCode_injective
    intro k
    cases k <;> simp [QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode, before, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store, hr, hm, hp, hc, ht]
  have ha : after = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store tail [] [] n.bits []
      ((natBits n).reverse ++ saved (.bank .header)) := by
    funext k
    cases k <;> simp [after, before, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store]
  rw [← ha, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved _ PaidWordJoinRead.readCode_injective,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved _ PaidWordJoinRead.readCode_injective,
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.readCode saved _ PaidWordJoinRead.readCode_injective, hb]
  rfl

def transferCost (a b : Bits) : ℕ := a.length*(2*(a.length+b.length)+5)+3
def emptyStore : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits := fun _ => []
def splitStart (x y : Bits) : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits :=
  Function.update emptyStore (.bank .raw) (framed x ++ y).reverse
def splitReader (x y : Bits) : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits :=
  Function.update emptyStore (.bank .reader) (framed x ++ y)
def splitField (x y : Bits) : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits :=
  Function.update (Function.update emptyStore (.bank .reader) (x++y))
    (.bank .payload) x.length.bits.reverse
def splitCounter (x y : Bits) : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits :=
  Function.update (Function.update emptyStore (.bank .reader) (x++y))
    (.bank .counter) x.length.bits
def splitDone (x y : Bits) : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits :=
  Function.update (Function.update emptyStore (.bank .reader) y) (.bank .segment) x.reverse

def splitBudget (x y : Bits) : ℕ :=
  transferCost (framed x ++ y).reverse [] + 50*(1+(framed x ++ y).length)^2 + 1 +
  transferCost x.length.bits.reverse [] +
  150*(x.length+1)*(1+x.length.bits.length+(x++y).length+x.length)^2

set_option linter.unusedSimpArgs false in
/-- The actual first-word delimiter and prefix transfer, including its clock. -/
theorem split_execution {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (x y : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M)
      (TM2.init rawSlot (framed x ++ y).reverse)
      ⟨some (.reset .suffix),putTake default ((false,none),none),splitDone x y⟩
      (splitBudget x y) := by
  have e0 := move_execution M .start default (splitStart x y)
  have e0' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (TM2.init rawSlot (framed x ++ y).reverse)
      ⟨some (.outer .unary),default,splitReader x y⟩
      (transferCost (framed x ++ y).reverse []) := by
    rw [move_frame] at e0
    have hdef : putIO (default : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Local) none = default := rfl
    convert e0 using 1 <;> simp [afterMove, hdef, moveCode, moveBanks, splitStart, splitReader,
      emptyStore, rawSlot, TM2.init, transferCost, Function.update_apply,
      show (default : PaidWordJoin.Label q) = .move .start 0 by rfl]
    all_goals
      funext j
      cases j with
      | bank b => cases b <;> simp [splitStart, splitReader, emptyStore, Function.update_apply]
      | call b => cases b <;> simp [splitStart, splitReader, emptyStore, Function.update_apply]
  have hr : splitReader x y (.bank .reader) = natBits x.length ++ (x++y) := by
    simp [splitReader, emptyStore, framed, List.append_assoc]
  have hm : splitReader x y (.bank .markers) = [] := by simp [splitReader, emptyStore]
  have e1 := PaidWordJoinRead.outer_execution M default (splitReader x y) x.length (x++y) hr hm
  have e1' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.outer .unary),default,splitReader x y⟩
      ⟨some (.reset .counter),putOuter default (true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField x.length.bits none),splitField x y⟩
      (50*(1+(framed x ++ y).length)^2) := by
    rw [outer_frame _ _ _ hr hm] at e1
    convert e1 using 1 <;> simp [splitReader, splitField, emptyStore, framed,
      List.append_assoc, Function.update_apply]
  have e2 := reset_execution M .counter (putOuter default (true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField x.length.bits none)) (splitField x y)
  have e3 := move_execution M .counter default (splitField x y)
  have e3' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.move .counter 0),default,splitField x y⟩
      ⟨some (.take (.counter .borrow)),default,splitCounter x y⟩
      (transferCost x.length.bits.reverse []) := by
    rw [move_frame] at e3
    have hdef : putIO (default : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Local) none = default := rfl
    convert e3 using 1 <;> simp [afterMove, hdef, moveCode, moveBanks, splitField, splitCounter,
      emptyStore, transferCost, Function.update_apply]
    all_goals
      funext j
      cases j with
      | bank b => cases b <;> simp [splitField, splitCounter, emptyStore, Function.update_apply]
      | call b => cases b <;> simp [splitField, splitCounter, emptyStore, Function.update_apply]
  have hc : binaryValue (splitCounter x y (.bank .counter)) = x.length := by
    simp [splitCounter, emptyStore, binaryValue_bits]
  have ht : splitCounter x y (.bank .takeTemp) = [] := by simp [splitCounter, emptyStore]
  have hs : splitCounter x y (.bank .reader) = x++y := by simp [splitCounter, emptyStore]
  have e4 := take_execution M default (splitCounter x y) x y hc ht hs
  have e4' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.take (.counter .borrow)),default,splitCounter x y⟩
      ⟨some (.reset .suffix),putTake default ((false,none),none),splitDone x y⟩
      (150*(x.length+1)*(1+x.length.bits.length+(x++y).length+x.length)^2) := by
    rw [take_frame _ _ _ ht hs] at e4
    convert e4 using 1 <;> simp [splitCounter, splitDone, emptyStore, Function.update_apply]
    all_goals
      funext j
      cases j with
      | bank b => cases b <;> simp [splitCounter, splitDone, emptyStore, Function.update_apply]
      | call b => cases b <;> simp [splitCounter, splitDone, emptyStore, Function.update_apply]
  simpa [splitBudget] using ((((e0'.trans e1').trans e2).trans e3').trans e4')

/-- A compact concrete bank state for the two inner-header reads. -/
def middle (reader segment suffix counter header left right : Bits) : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits
  | .bank .reader => reader | .bank .segment => segment | .bank .suffix => suffix
  | .bank .counter => counter | .bank .header => header | .bank .left => left
  | .bank .right => right | _ => []

def headersBudget (m : ℕ) (p : Bits) (n : ℕ) (r : Bits) : ℕ :=
  let x := natBits m ++ p
  let y := natBits n ++ r
  1 + transferCost y [] + transferCost x.reverse [] + 500*(1+x.length)^2 +
  (m.bits.length^2+3*m.bits.length+3) + 1 + transferCost p [] +
  transferCost y.reverse [] + 500*(1+y.length+(natBits m).length)^2 +
  (n.bits.length^2+3*n.bits.length+3) + 1 + transferCost r []

set_option linter.unusedSimpArgs false in
/-- Actual routing and canonical re-emission of the two inner headers. -/
theorem headers_execution {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (m : ℕ) (p : Bits) (n : ℕ) (r : Bits) (v : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M)
      ⟨some (.reset .suffix),v,splitDone (natBits m ++ p) (natBits n ++ r)⟩
      ⟨some (.call default),default,
        middle [] [] [] [] ((natBits m ++ natBits n).reverse) p.reverse r.reverse⟩
      (headersBudget m p n r) := by
  let x := natBits m ++ p
  let y := natBits n ++ r
  let s0 := middle y x.reverse [] [] [] [] []
  let s1 := middle [] x.reverse y.reverse [] [] [] []
  let s2 := middle x [] y.reverse [] [] [] []
  let s3 := middle p [] y.reverse m.bits (natBits m).reverse [] []
  let s4 := middle p [] y.reverse [] (natBits m).reverse [] []
  let s5 := middle [] [] y.reverse [] (natBits m).reverse p.reverse []
  let s6 := middle y [] [] [] (natBits m).reverse p.reverse []
  let s7 := middle r [] [] n.bits ((natBits m ++ natBits n).reverse) p.reverse []
  let s8 := middle r [] [] [] ((natBits m ++ natBits n).reverse) p.reverse []
  let s9 := middle [] [] [] [] ((natBits m ++ natBits n).reverse) p.reverse r.reverse
  have h0 : splitDone x y = s0 := by
    funext k
    cases k with
    | bank b => cases b <;> simp [splitDone, s0, middle, emptyStore, Function.update_apply]
    | call b => cases b <;> simp [splitDone, s0, middle, emptyStore, Function.update_apply]
  have e0 := reset_execution M .suffix v (splitDone x y)
  rw [h0] at e0
  have defio : putIO (default : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Local) none = default := rfl
  have e1 := move_execution M .suffix default s0
  rw [move_frame] at e1
  have e1' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.move .suffix 0),default,s0⟩
      ⟨some (.move .leftWord 0),default,s1⟩ (transferCost y []) := by
    convert e1 using 1 <;> simp [afterMove, defio, moveCode, moveBanks, s0, s1,
      middle, transferCost, Function.update_apply]
    all_goals
      funext k
      cases k with
      | bank b => cases b <;> simp [s0, s1, middle, Function.update_apply]
      | call b => cases b <;> simp [s0, s1, middle, Function.update_apply]
  have e2 := move_execution M .leftWord default s1
  rw [move_frame] at e2
  have e2' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.move .leftWord 0),default,s1⟩
      ⟨some (.read false (.read .unary)),default,s2⟩ (transferCost x.reverse []) := by
    convert e2 using 1 <;> simp [afterMove, defio, moveCode, moveBanks, s1, s2,
      middle, transferCost, Function.update_apply]
    all_goals
      funext k
      cases k with
      | bank b => cases b <;> simp [s1, s2, middle, Function.update_apply]
      | call b => cases b <;> simp [s1, s2, middle, Function.update_apply]
  have e3 := PaidWordJoinRead.read_execution M false default s2 m p
    (by simp [s2, middle, x]) (by simp [s2, middle]) (by simp [s2, middle])
    (by simp [s2, middle]) (by simp [s2, middle])
  rw [read_frame _ _ _ (by simp [s2,middle,x]) (by simp [s2,middle])
    (by simp [s2,middle]) (by simp [s2,middle]) (by simp [s2,middle])] at e3
  have e3' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.read false (.read .unary)),default,s2⟩
      ⟨some (.drain false 0),putRead default ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField m.bits none),none),s3⟩
      (500*(1+x.length)^2) := by
    convert e3 using 1 <;> simp [s2, s3, middle, x, Function.update_apply]
    all_goals
      funext k
      cases k with
      | bank b => cases b <;> simp [s2,s3,middle,Function.update_apply]
      | call b => cases b <;> simp [s2,s3,middle,Function.update_apply]
  have e4 := drain_execution M false (putRead default ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField m.bits none),none)) s3
  have e4' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M)
      ⟨some (.drain false 0),putRead default ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField m.bits none),none),s3⟩
      ⟨some (.reset .leftPayload),putIO (putRead default ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField m.bits none),none)) none,s4⟩
      (m.bits.length^2+3*m.bits.length+3) := by
    convert e4 using 1 <;> simp [s3,s4,middle,Function.update_apply]
    all_goals
      funext k
      cases k with
      | bank b => cases b <;> simp [s3,s4,middle,Function.update_apply]
      | call b => cases b <;> simp [s3,s4,middle,Function.update_apply]
  have e5 := reset_execution M .leftPayload
    (putIO (putRead default ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField m.bits none),none)) none) s4
  have e6 := move_execution M .leftPayload default s4
  rw [move_frame] at e6
  have e6' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.move .leftPayload 0),default,s4⟩
      ⟨some (.move .rightWord 0),default,s5⟩ (transferCost p []) := by
    convert e6 using 1 <;> simp [afterMove, defio, moveCode, moveBanks, s4, s5,
      middle, transferCost, Function.update_apply]
    all_goals
      funext k
      cases k with
      | bank b => cases b <;> simp [s4,s5,middle,Function.update_apply]
      | call b => cases b <;> simp [s4,s5,middle,Function.update_apply]
  have e7 := move_execution M .rightWord default s5
  rw [move_frame] at e7
  have e7' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.move .rightWord 0),default,s5⟩
      ⟨some (.read true (.read .unary)),default,s6⟩ (transferCost y.reverse []) := by
    convert e7 using 1 <;> simp [afterMove, defio, moveCode, moveBanks, s5, s6,
      middle, transferCost, Function.update_apply]
    all_goals
      funext k
      cases k with
      | bank b => cases b <;> simp [s5,s6,middle,Function.update_apply]
      | call b => cases b <;> simp [s5,s6,middle,Function.update_apply]
  have e8 := PaidWordJoinRead.read_execution M true default s6 n r
    (by simp [s6, middle, y]) (by simp [s6, middle]) (by simp [s6, middle])
    (by simp [s6, middle]) (by simp [s6, middle])
  rw [read_frame _ _ _ (by simp [s6,middle,y]) (by simp [s6,middle])
    (by simp [s6,middle]) (by simp [s6,middle]) (by simp [s6,middle])] at e8
  have e8' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.read true (.read .unary)),default,s6⟩
      ⟨some (.drain true 0),putRead default ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none),s7⟩
      (500*(1+y.length+(natBits m).length)^2) := by
    convert e8 using 1 <;> simp [s6,s7,middle,y,List.reverse_append,Function.update_apply]
    funext k
    cases k with
    | bank b => cases b <;> simp [s6,s7,middle,List.reverse_append,Function.update_apply]
    | call b => cases b <;> simp [s6,s7,middle,List.reverse_append,Function.update_apply]
  have e9 := drain_execution M true (putRead default ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)) s7
  have e9' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M)
      ⟨some (.drain true 0),putRead default ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none),s7⟩
      ⟨some (.reset .rightPayload),putIO (putRead default ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)) none,s8⟩
      (n.bits.length^2+3*n.bits.length+3) := by
    convert e9 using 1 <;> simp [s7,s8,middle,Function.update_apply]
    all_goals
      funext k
      cases k with
      | bank b => cases b <;> simp [s7,s8,middle,Function.update_apply]
      | call b => cases b <;> simp [s7,s8,middle,Function.update_apply]
  have e10 := reset_execution M .rightPayload
    (putIO (putRead default ((true,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none),none)) none) s8
  have e11 := move_execution M .rightPayload default s8
  rw [move_frame] at e11
  have e11' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.move .rightPayload 0),default,s8⟩
      ⟨some (.call default),default,s9⟩ (transferCost r []) := by
    convert e11 using 1 <;> simp [afterMove, defio, moveCode, moveBanks, s8, s9,
      middle, transferCost, Function.update_apply]
    all_goals
      funext k
      cases k with
      | bank b => cases b <;> simp [s8,s9,middle,Function.update_apply]
      | call b => cases b <;> simp [s8,s9,middle,Function.update_apply]
  have e := (((((((((((e0.trans e1').trans e2').trans e3').trans e4').trans e5).trans e6').trans e7').trans e8').trans e9').trans e10).trans e11')
  rw [← h0] at e
  simpa [headersBudget, x, y, s9, Nat.add_assoc] using e

namespace Finish
def s1 (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (p : Bits) :=
  Function.update (Function.update saved (.bank .left) []) (.bank .temp) p
def s2 (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (p h : Bits) :=
  Function.update (Function.update (s1 saved p) (.bank .temp) []) (.bank .output) (h++p).reverse
def s3 (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (p h r : Bits) :=
  Function.update (Function.update (s2 saved p h) (.bank .right) []) (.bank .temp) r
def s4 (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (p h r : Bits) :=
  Function.update (Function.update (s3 saved p h r) (.bank .temp) []) (.bank .output) (h++p++r).reverse
def finishBudget (p h r : Bits) :=
  1 + transferCost p.reverse [] + transferCost p h.reverse +
    transferCost r.reverse [] + transferCost r (h++p).reverse + 1

theorem finish_execution {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (v : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Local) (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (p h r : Bits)
    (hl : saved (.bank .left) = p.reverse) (hr : saved (.bank .right) = r.reverse)
    (ht : saved (.bank .temp) = []) (ho : saved (.bank .output) = h.reverse) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.reset .leftPrepare),v,saved⟩
      ⟨none,default,s4 saved p h r⟩ (finishBudget p h r) := by
  have hdefault : putIO (default : PaidWordJoin.Local) none = default := rfl
  have e0 := reset_execution M .leftPrepare v saved
  have e1 := move_execution M .leftPrepare default saved
  rw [move_frame] at e1
  have e1' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.move .leftPrepare 0),default,saved⟩
      ⟨some (.move .leftEmit 0),default,s1 saved p⟩ (transferCost p.reverse []) := by
    simpa [s1,moveCode,moveBanks,afterMove,hdefault,transferCost,hl,ht] using e1
  have e2 := move_execution M .leftEmit default (s1 saved p)
  rw [move_frame] at e2
  have e2' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.move .leftEmit 0),default,s1 saved p⟩
      ⟨some (.move .rightPrepare 0),default,s2 saved p h⟩ (transferCost p h.reverse) := by
    simpa [s1,s2,moveCode,moveBanks,afterMove,hdefault,transferCost,ho,
      Function.update_apply,List.reverse_append] using e2
  have e3 := move_execution M .rightPrepare default (s2 saved p h)
  rw [move_frame] at e3
  have e3' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.move .rightPrepare 0),default,s2 saved p h⟩
      ⟨some (.move .rightEmit 0),default,s3 saved p h r⟩ (transferCost r.reverse []) := by
    simpa [s1,s2,s3,moveCode,moveBanks,afterMove,hdefault,transferCost,hr,
      Function.update_apply] using e3
  have e4 := move_execution M .rightEmit default (s3 saved p h r)
  rw [move_frame] at e4
  have e4' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) ⟨some (.move .rightEmit 0),default,s3 saved p h r⟩
      ⟨some .done,default,s4 saved p h r⟩ (transferCost r (h++p).reverse) := by
    simpa [s1,s2,s3,s4,moveCode,moveBanks,afterMove,hdefault,transferCost,
      Function.update_apply,List.reverse_append,List.append_assoc] using e4
  have e5 := done_execution M default (s4 saved p h r)
  simpa [finishBudget] using (((((e0.trans e1').trans e2').trans e3').trans e4').trans e5)

theorem output (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (p h r : Bits) :
    s4 saved p h r (.bank .output) = (h++p++r).reverse := by simp [s4]
theorem cleared (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (p h r : Bits) :
    s4 saved p h r (.bank .left) = [] ∧ s4 saved p h r (.bank .right) = [] ∧
      s4 saved p h r (.bank .temp) = [] := by simp [s1,s2,s3,s4]
theorem preserved (saved : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot → Bits) (p h r : Bits) (j : QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidWordJoin.Slot)
    (hl : j ≠ .bank .left) (hr : j ≠ .bank .right)
    (ht : j ≠ .bank .temp) (ho : j ≠ .bank .output) :
    s4 saved p h r j = saved j := by simp [s1,s2,s3,s4, hl, hr, ht, ho]
end Finish

set_option linter.unusedSimpArgs false in
theorem call_after_headers {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (m : ℕ) (p : Bits) (n : ℕ) (r : Bits) (time space : ℕ)
    (h : Runs M (natBits m ++ natBits n) (natBits (m+n)) time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M)
      ⟨some (.call default),default,
        middle [] [] [] [] ((natBits m ++ natBits n).reverse) p.reverse r.reverse⟩
      ⟨some (.reset .leftPrepare),default,
        PaidWordJoinAdderCall.callResult
          (middle [] [] [] [] ((natBits m ++ natBits n).reverse) p.reverse r.reverse) (natBits (m+n))⟩
      (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits m ++ natBits n).length time) := by
  have hi : ∀ k, (middle [] [] [] [] ((natBits m ++ natBits n).reverse) p.reverse r.reverse)
      (callCode k) = (Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial (q := q) (natBits m ++ natBits n)).stk k := by
    intro k
    cases k <;> simp [middle, callCode, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.initial, TM2.init, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.rawSlot]
  have e := PaidWordJoinAdderCall.call_execution M default
    (middle [] [] [] [] ((natBits m ++ natBits n).reverse) p.reverse r.reverse)
    (natBits m ++ natBits n) (natBits (m+n)) time space rfl hi h
  have hdefault : putCall (default : PaidWordJoin.Local) default = default := rfl
  simpa only [hdefault] using e

theorem call_middle_bank (m : ℕ) (p : Bits) (n : ℕ) (r h : Bits) (b : Bank)
    (hb : b ≠ .header) (ho : b ≠ .output) :
    PaidWordJoinAdderCall.callResult
      (middle [] [] [] [] ((natBits m ++ natBits n).reverse) p.reverse r.reverse) h (.bank b) =
    middle [] [] [] [] ((natBits m ++ natBits n).reverse) p.reverse r.reverse (.bank b) := by
  apply PaidWordJoinAdderCall.callResult_preserves
  intro k
  cases k <;> simp [callCode, Ne.symm hb, Ne.symm ho]

theorem call_middle_other (m : ℕ) (p : Bits) (n : ℕ) (r h : Bits) (k : Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.Slot) :
    PaidWordJoinAdderCall.callResult
      (middle [] [] [] [] ((natBits m ++ natBits n).reverse) p.reverse r.reverse) h (.call k) = [] := by
  cases k with
  | raw =>
    rw [PaidWordJoinAdderCall.callResult_preserves _ _ _ (by intro k; cases k <;> simp [callCode])]
    rfl
  | output =>
    rw [PaidWordJoinAdderCall.callResult_preserves _ _ _ (by intro k; cases k <;> simp [callCode])]
    rfl
  | reader =>
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame callCode _ _ (callCode .reader) = _
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at callCode _ _ PaidWordJoinAdderCall.callCode_injective .reader]
    simp [PaidWordJoinAdderCall.childFinal, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
  | temp =>
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame callCode _ _ (callCode .temp) = _
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at callCode _ _ PaidWordJoinAdderCall.callCode_injective .temp]
    simp [PaidWordJoinAdderCall.childFinal, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
  | left =>
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame callCode _ _ (callCode .left) = _
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at callCode _ _ PaidWordJoinAdderCall.callCode_injective .left]
    simp [PaidWordJoinAdderCall.childFinal, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]
  | right =>
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame callCode _ _ (callCode .right) = _
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at callCode _ _ PaidWordJoinAdderCall.callCode_injective .right]
    simp [PaidWordJoinAdderCall.childFinal, Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot]

def sourceBudget (m : ℕ) (p : Bits) (n : ℕ) (r : Bits) (time : ℕ) : ℕ :=
  splitBudget (natBits m ++ p) (natBits n ++ r) + headersBudget m p n r +
  Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits m ++ natBits n).length time +
  Finish.finishBudget p (natBits (m+n)) r

set_option linter.unusedSimpArgs false in
/-- Complete same-run execution with every constituent clock charged. -/
theorem source_exec_sum {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (m : ℕ) (p : Bits) (n : ℕ) (r : Bits) (time space : ℕ)
    (h : Runs M (natBits m ++ natBits n) (natBits (m+n)) time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial m p n r)
      ⟨none,default,finalState m p n r⟩ (sourceBudget m p n r time) := by
  let S := middle [] [] [] [] ((natBits m ++ natBits n).reverse) p.reverse r.reverse
  let T := PaidWordJoinAdderCall.callResult S (natBits (m+n))
  have e0 := split_execution M (natBits m ++ p) (natBits n ++ r)
  have e1 := headers_execution M m p n r (putTake default ((false,none),none))
  have e2 := call_after_headers M m p n r time space h
  have hl : T (.bank .left) = p.reverse := by
    dsimp [T, S]
    rw [call_middle_bank m p n r (natBits (m+n)) .left (by decide) (by decide)]
    rfl
  have hr : T (.bank .right) = r.reverse := by
    dsimp [T, S]
    rw [call_middle_bank m p n r (natBits (m+n)) .right (by decide) (by decide)]
    rfl
  have ht : T (.bank .temp) = [] := by
    dsimp [T, S]
    rw [call_middle_bank m p n r (natBits (m+n)) .temp (by decide) (by decide)]
    rfl
  have ho : T (.bank .output) = (natBits (m+n)).reverse := by
    exact PaidWordJoinAdderCall.callResult_output S (natBits (m+n))
  have hh : T (.bank .header) = [] := PaidWordJoinAdderCall.callResult_raw S (natBits (m+n))
  have hz (b : Bank) (hb : b ≠ .header) (hout : b ≠ .output)
      (hleft : b ≠ .left) (hright : b ≠ .right) : T (.bank b) = [] := by
    dsimp [T,S]
    rw [call_middle_bank m p n r (natBits (m+n)) b hb hout]
    cases b <;> simp_all [middle]
  have e3 := Finish.finish_execution M default T p (natBits (m+n)) r hl hr ht ho
  have hf : Finish.s4 T p (natBits (m+n)) r = finalState m p n r := by
    funext k
    cases k with
    | bank b =>
      cases b <;> simp [Finish.s1, Finish.s2, Finish.s3, Finish.s4, hh, hz,
        finalState, outputSlot,
        PaidWordJoin.output, Function.update_apply]
    | call k =>
      rw [Finish.preserved T p (natBits (m+n)) r (.call k) (by simp) (by simp) (by simp) (by simp)]
      dsimp [T,S]
      rw [call_middle_other m p n r (natBits (m+n)) k]
      simp [finalState, outputSlot]
  rw [hf] at e3
  have e := ((e0.trans e1).trans e2).trans e3
  simpa [S, T, sourceBudget, initial, PaidWordJoin.input, Nat.add_assoc] using e

theorem splitBudget_cubic (x y : Bits) :
    splitBudget x y ≤ 3000 * (1 + (framed x ++ y).length)^3 := by
  let L := (framed x ++ y).length
  let B := 1 + L
  have hx : x.length ≤ L := by dsimp [L]; simp only [framed, List.length_append]; omega
  have hxy : (x ++ y).length ≤ L := by dsimp [L]; simp only [framed, List.length_append]; omega
  have hbits : x.length.bits.length ≤ L := (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Counter.bits_length_le x.length).trans hx
  have hpos : 0 < B := by dsimp [B]; omega
  have hone : 1 ≤ B^2 := Nat.one_le_pow 2 B (by omega)
  have hpow : B^2 ≤ B^3 := Nat.pow_le_pow_right hpos (by decide : 2 ≤ 3)
  have hframe : transferCost (framed x ++ y).reverse [] ≤ 10 * B^2 := by
    simp only [transferCost, List.length_reverse, List.length_nil, Nat.add_zero]
    change L * (2 * L + 5) + 3 ≤ 10 * B^2
    have hl : L ≤ B := by dsimp [B]; omega
    have hf : 2 * L + 5 ≤ 7 * B := by dsimp [B]; omega
    have hm := Nat.mul_le_mul hl hf
    nlinarith [hone]
  have hcounter : transferCost x.length.bits.reverse [] ≤ 10 * B^2 := by
    simp only [transferCost, List.length_reverse, List.length_nil, Nat.add_zero]
    have hl : x.length.bits.length ≤ B := by dsimp [B]; omega
    have hf : 2 * x.length.bits.length + 5 ≤ 7 * B := by dsimp [B]; omega
    have hm := Nat.mul_le_mul hl hf
    nlinarith [hone]
  have ht : x.length + 1 ≤ B := by dsimp [B]; omega
  have hi : 1 + x.length.bits.length + (x ++ y).length + x.length ≤ 4 * B := by dsimp [B]; omega
  have hsquare := Nat.pow_le_pow_left hi 2
  have hproduct := Nat.mul_le_mul ht hsquare
  have htake : 150 * (x.length + 1) *
      (1 + x.length.bits.length + (x ++ y).length + x.length)^2 ≤ 2400 * B^3 := by
    nlinarith only [hproduct]
  change splitBudget x y ≤ 3000 * B^3
  unfold splitBudget
  change transferCost (framed x ++ y).reverse [] + 50 * B^2 + 1 +
    transferCost x.length.bits.reverse [] + 150 * (x.length+1) *
      (1+x.length.bits.length+(x++y).length+x.length)^2 ≤ 3000*B^3
  nlinarith only [hframe, hcounter, htake, hone, hpow]

private theorem transfer_empty_bound (a : Bits) (L : ℕ) (ha : a.length ≤ L) :
    transferCost a [] ≤ 10 * (1 + L)^2 := by
  let B := 1 + L
  have h1 : a.length ≤ B := by dsimp [B]; omega
  have h2 : 2 * a.length + 5 ≤ 7 * B := by dsimp [B]; omega
  have hm := Nat.mul_le_mul h1 h2
  have hone : 1 ≤ B^2 := Nat.one_le_pow 2 B (by dsimp [B]; omega)
  change transferCost a [] ≤ 10 * B^2
  simp only [transferCost, List.length_nil, Nat.add_zero]
  nlinarith [hone]

private theorem drain_bound (k L : ℕ) (hk : k ≤ L) :
    k^2 + 3*k + 3 ≤ 7*(1+L)^2 := by
  let B := 1+L
  have h1 : k ≤ B := by dsimp [B]; omega
  have h2 := Nat.pow_le_pow_left h1 2
  have h3 : B ≤ B^2 := by nlinarith
  have hone : 1 ≤ B^2 := Nat.one_le_pow 2 B (by dsimp [B]; omega)
  change k^2 + 3*k + 3 ≤ 7*B^2
  nlinarith [h2, h3, hone]

theorem headersBudget_quadratic (m : ℕ) (p : Bits) (n : ℕ) (r : Bits) :
    headersBudget m p n r ≤ 10000 * (1 + (WordJoinData.input m p n r).length)^2 := by
  let L := (WordJoinData.input m p n r).length
  let B := 1+L
  let x := natBits m ++ p
  let y := natBits n ++ r
  have hxy : x.length + y.length ≤ L := by
    dsimp [x, y, L, WordJoinData.input, framed]; simp only [List.length_append]; omega
  have hx : x.length ≤ L := by omega
  have hy : y.length ≤ L := by omega
  have hp : p.length ≤ L := by dsimp [x] at hx; simp only [List.length_append] at hx; omega
  have hr : r.length ≤ L := by dsimp [y] at hy; simp only [List.length_append] at hy; omega
  have hmheader : (natBits m).length ≤ L := by dsimp [x] at hx; simp only [List.length_append] at hx; omega
  have hnheader : (natBits n).length ≤ L := by dsimp [y] at hy; simp only [List.length_append] at hy; omega
  have hm : m.bits.length ≤ L := by rw [natBits_length] at hmheader; omega
  have hn : n.bits.length ≤ L := by rw [natBits_length] at hnheader; omega
  have he : y.length + (natBits m).length ≤ L := by
    dsimp [x] at hxy; simp only [List.length_append] at hxy; omega
  have c1 := transfer_empty_bound y L hy
  have c2 := transfer_empty_bound x.reverse L (by simpa using hx)
  have c3 := transfer_empty_bound p L hp
  have c4 := transfer_empty_bound y.reverse L (by simpa using hy)
  have c5 := transfer_empty_bound r L hr
  have d1 := drain_bound m.bits.length L hm
  have d2 := drain_bound n.bits.length L hn
  have hr1 : (1 + x.length)^2 ≤ B^2 := by apply Nat.pow_le_pow_left; dsimp [B]; omega
  have hr2 : (1 + y.length + (natBits m).length)^2 ≤ B^2 := by apply Nat.pow_le_pow_left; dsimp [B]; omega
  have hone : 1 ≤ B^2 := Nat.one_le_pow 2 B (by dsimp [B]; omega)
  change headersBudget m p n r ≤ 10000*B^2
  unfold headersBudget
  change 1 + transferCost y [] + transferCost x.reverse [] + 500*(1+x.length)^2 +
    (m.bits.length^2+3*m.bits.length+3) + 1 + transferCost p [] +
    transferCost y.reverse [] + 500*(1+y.length+(natBits m).length)^2 +
    (n.bits.length^2+3*n.bits.length+3) + 1 + transferCost r [] ≤ 10000*B^2
  change transferCost y [] ≤ 10*B^2 at c1
  change transferCost x.reverse [] ≤ 10*B^2 at c2
  change transferCost p [] ≤ 10*B^2 at c3
  change transferCost y.reverse [] ≤ 10*B^2 at c4
  change transferCost r [] ≤ 10*B^2 at c5
  change m.bits.length^2+3*m.bits.length+3 ≤ 7*B^2 at d1
  change n.bits.length^2+3*n.bits.length+3 ≤ 7*B^2 at d2
  nlinarith only [c1, c2, c3, c4, c5, d1, d2, hr1, hr2, hone]

theorem transferCost_quadratic (a b : Bits) (L : ℕ)
    (ha : a.length ≤ L + 1) (hb : b.length ≤ 2 * (L + 1)) :
    transferCost a b ≤ 20 * (1 + L)^2 := by
  let B := 1 + L
  have ha' : a.length ≤ B := by dsimp [B]; omega
  have hb' : b.length ≤ 2 * B := by dsimp [B]; omega
  have hf : 2 * (a.length + b.length) + 5 ≤ 11 * B := by dsimp [B]; omega
  have hmul := Nat.mul_le_mul ha' hf
  have hone : 1 ≤ B^2 := Nat.one_le_pow 2 B (by dsimp [B]; omega)
  change transferCost a b ≤ 20 * B^2
  unfold transferCost
  nlinarith [hone]

theorem finishBudget_quadratic (p h r : Bits) (L : ℕ)
    (hp : p.length ≤ L) (hr : r.length ≤ L) (hh : h.length ≤ L + 1) :
    Finish.finishBudget p h r ≤ 100 * (1 + L)^2 := by
  have h1 := transferCost_quadratic p.reverse [] L (by simpa using Nat.le_succ_of_le hp) (by simp)
  have h2 := transferCost_quadratic p h.reverse L (Nat.le_succ_of_le hp) (by simp only [List.length_reverse]; omega)
  have h3 := transferCost_quadratic r.reverse [] L (by simpa using Nat.le_succ_of_le hr) (by simp)
  have h4 := transferCost_quadratic r (h ++ p).reverse L (Nat.le_succ_of_le hr) (by
    simp only [List.length_reverse, List.length_append]; omega)
  have hone : 1 ≤ (1 + L)^2 := Nat.one_le_pow 2 (1 + L) (by omega)
  unfold Finish.finishBudget
  nlinarith only [h1, h2, h3, h4, hone]

theorem sourceBudget_bound (m : ℕ) (p : Bits) (n : ℕ) (r : Bits) (time : ℕ) :
    sourceBudget m p n r time ≤
      1000000*(1+(PaidWordJoin.input m p n r).length)^3 +
      Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits m ++ natBits n).length time := by
  let L := (WordJoinData.input m p n r).length
  let B := 1+L
  have hp : p.length ≤ L := by
    dsimp [L, WordJoinData.input, framed]; simp only [List.length_append]; omega
  have hr : r.length ≤ L := by
    dsimp [L, WordJoinData.input, framed]; simp only [List.length_append]; omega
  have hh : (natBits (m+n)).length ≤ L+1 := by
    have h := WordJoinData.output_length_le m p n r
    dsimp [L, WordJoinData.output] at h ⊢
    simp only [List.length_append] at h
    omega
  have hs := splitBudget_cubic (natBits m ++ p) (natBits n ++ r)
  have hd := headersBudget_quadratic m p n r
  have hf := finishBudget_quadratic p (natBits (m+n)) r L hp hr hh
  have hpow : B^2 ≤ B^3 := Nat.pow_le_pow_right (by dsimp [B]; omega) (by decide : 2 ≤ 3)
  change splitBudget (natBits m ++ p) (natBits n ++ r) ≤ 3000*B^3 at hs
  change headersBudget m p n r ≤ 10000*B^2 at hd
  change Finish.finishBudget p (natBits (m+n)) r ≤ 100*B^2 at hf
  change sourceBudget m p n r time ≤ 1000000*B^3 +
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits m ++ natBits n).length time
  unfold sourceBudget
  nlinarith only [hs, hd, hf, hpow]

theorem source_exec {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (m : ℕ) (p : Bits) (n : ℕ) (r : Bits) (time space : ℕ)
    (h : Runs M (natBits m ++ natBits n) (natBits (m+n)) time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (program M) (initial m p n r)
      ⟨none,default,finalState m p n r⟩
      (1000000*(1+(PaidWordJoin.input m p n r).length)^3 +
        Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits m ++ natBits n).length time) :=
  (source_exec_sum M m p n r time space h).mono (sourceBudget_bound m p n r time)

end Source

def additionTime (c n : ℕ) := c*(1+n)^2
def sizeBudget (c n : ℕ) := (1+n)^2 + 1000000*(1+n)^3 +
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (additionTime c n) + (2+n)^2
def polyCoef (c : ℕ) := 1000005+10050*(1+c)^2

private theorem raw_budget_mono {m n t u : ℕ} (hm : m≤n) (ht : t≤u) :
 Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget m t ≤ Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n u := by
 unfold Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget
 gcongr

/-- Charges for compiling a source machine, including its raw adder call
and the actual size of its output. -/
theorem compiler_budget (c n fields out clock : ℕ)
 (hf : fields≤n) (ho : out≤n+1)
 (hc : clock≤1000000*(1+n)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget fields (additionTime c n)) :
 (1+n)^2+clock+(1+out)^2 ≤ sizeBudget c n := by
 have hb:=raw_budget_mono hf (le_refl (additionTime c n))
 have hs:=Nat.pow_le_pow_left (show 1+out≤2+n by omega) 2
 unfold sizeBudget
 omega

/-- The quadratic raw-call simulation is charged for the quadratic-time
adder. The resulting envelope is fourth degree in the actual input length. -/
theorem sizeBudget_four (c n : ℕ) :
 sizeBudget c n ≤ polyCoef c*(1+n)^4 := by
 let B:=1+n
 have hB:1≤B:=by dsimp [B];omega
 have hB2:B≤B^2:=by nlinarith [hB]
 have h24:B^2≤B^4:=Nat.pow_le_pow_right hB (by decide)
 have h34:B^3≤B^4:=Nat.pow_le_pow_right hB (by decide)
 have hi:B+c*B^2 ≤ (1+c)*B^2:=by nlinarith only [hB2]
 have hc:Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (additionTime c n) ≤ 10050*(1+c)^2*B^4:=by
  calc
   _=10050*(B+c*B^2)^2:=rfl
   _≤10050*((1+c)*B^2)^2:=Nat.mul_le_mul_left 10050 (Nat.pow_le_pow_left hi 2)
   _=10050*(1+c)^2*B^4:=by ring
 have hn:2+n≤2*B:=by dsimp [B];omega
 have hn2:(2+n)^2≤4*B^2:=by
  calc
   _≤(2*B)^2:=Nat.pow_le_pow_left hn 2
   _=4*B^2:=by ring
 have hq:=Nat.mul_le_mul_left 5 h24
 have ht:=Nat.mul_le_mul_left 1000000 h34
 change B^2+1000000*B^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget n (additionTime c n)+(2+n)^2 ≤
  (1000005+10050*(1+c)^2)*B^4
 calc
  _≤5*B^2+1000000*B^3+10050*(1+c)^2*B^4:=by omega
  _≤5*B^4+1000000*B^4+10050*(1+c)^2*B^4:=by omega
  _=(1000005+10050*(1+c)^2)*B^4:=by ring

/-- One fixed raw machine physically joins the two counted inputs, including
the actual canonical addition and every source and compilation charge. -/
theorem raw_join :
 ∃ (states c coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
 ∀ (m : ℕ) (p : Bits) (n : ℕ) (r : Bits),
 Runs M (WordJoinData.input m p n r) (WordJoinData.output m p n r)
  (coef*sizeBudget c (WordJoinData.input m p n r).length)
  (coef*sizeBudget c (WordJoinData.input m p n r).length) := by
 obtain ⟨qD,cD,D,_,hD⟩:=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.CanonicalNatAddition.raw_adder
 obtain ⟨states,M,coef,hcoef,hM⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidWordJoin.program D)
  PaidWordJoin.rawSlot PaidWordJoin.outputSlot
 refine ⟨states,cD,coef,M,hcoef,?_⟩
 intro m p n r
 let L:=(WordJoinData.input m p n r).length
 let t:=additionTime cD L
 have hf:=WordJoinData.input_headers_length_le m p n r
 have hfTime:=Nat.mul_le_mul_left cD (Nat.pow_le_pow_left (Nat.add_le_add_left hf 1) 2)
 have hd:Runs D (natBits m ++ natBits n) (natBits (m+n)) t t:=
  runs_mono (hD m n) hfTime hfTime
 obtain ⟨ticks,hr,hclock⟩:=Source.source_exec D m p n r t t hd
 have hi:PaidWordJoin.input m p n r=WordJoinData.input m p n r:=rfl
 have ho:PaidWordJoin.output m p n r=WordJoinData.output m p n r:=by
  simp [PaidWordJoin.output,WordJoinData.output,List.append_assoc]
 simp only [PaidWordJoin.initial,PaidWordJoin.finalState,hi,ho] at hr
 have hh:=hM (WordJoinData.input m p n r) (WordJoinData.output m p n r) ticks default hr
 have hclock' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidWordJoin.program D) ticks
   (TM2.init PaidWordJoin.rawSlot (WordJoinData.input m p n r).reverse) ≤
   1000000*(1+L)^3+Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.budget (natBits m ++ natBits n).length t := by
  simpa only [PaidWordJoin.initial,hi] using hclock
 have hb:=compiler_budget cD L (natBits m ++ natBits n).length
  (WordJoinData.output m p n r).length
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidWordJoin.program D) ticks
   (TM2.init PaidWordJoin.rawSlot (WordJoinData.input m p n r).reverse))
  hf (WordJoinData.output_length_le m p n r) hclock'
 exact runs_mono hh (Nat.mul_le_mul_left coef hb) (Nat.mul_le_mul_left coef hb)

/-- Both time and space have a uniform fourth-degree bound in the full
framed input length; the quadratic simulation of the adder is included. -/
theorem raw_join_polynomial :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
 ∀ (m : ℕ) (p : Bits) (n : ℕ) (r : Bits),
 Runs M (WordJoinData.input m p n r) (WordJoinData.output m p n r)
  (coef*(1+(WordJoinData.input m p n r).length)^4)
  (coef*(1+(WordJoinData.input m p n r).length)^4) := by
 obtain ⟨states,c,coef,M,hcoef,hM⟩:=raw_join
 refine ⟨states,coef*polyCoef c,M,?_,?_⟩
 · exact Nat.mul_pos hcoef (by unfold polyCoef;omega)
 · intro m p n r
   have hb:=Nat.mul_le_mul_left coef (sizeBudget_four c (WordJoinData.input m p n r).length)
   rw [←Nat.mul_assoc] at hb
   exact runs_mono (hM m p n r) hb hb

/-- On actual gate lists, the same run outputs the original codec for the
concatenation, and the original decoder returns those gates in order. -/
theorem raw_gate_words :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))), 0<coef ∧
 ∀ (d : ℕ) (xs ys : List (FixedGateExecution.LocalGate d)),
 let encoded := framed (FiniteAlgorithmContract.wordBits xs) ++ FiniteAlgorithmContract.wordBits ys
 Runs M encoded (FiniteAlgorithmContract.wordBits (xs++ys))
  (coef*(1+encoded.length)^4) (coef*(1+encoded.length)^4) ∧
 FiniteAlgorithmContract.decodeWord d (FiniteAlgorithmContract.wordBits (xs++ys))=some (xs++ys) := by
 obtain ⟨states,coef,M,hcoef,hM⟩:=raw_join_polynomial
 refine ⟨states,coef,M,hcoef,?_⟩
 intro d xs ys
 refine ⟨?_,FiniteAlgorithmContract.decodeWord_wordBits _⟩
 simpa only [WordJoinData.input_words,WordJoinData.output_words] using
  hM xs.length (WordJoinData.payload xs) ys.length (WordJoinData.payload ys)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.WordJoinResources
