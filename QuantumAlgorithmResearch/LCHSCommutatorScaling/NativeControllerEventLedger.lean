import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerExecution
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! The public ledger is reconstructed from the actual event trace. These
identities hold on every retained branch, including zero operators, faults
and already stopped configurations. They do not assert event legality. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.EventLedger
open Matrix

def eventPublic : Event → PublicCharge
  | .coin _ => ⟨1,0,0,0,0⟩
  | .forward => ⟨0,1,0,0,0⟩
  | .backward => ⟨0,0,1,0,0⟩
  | .known _ _ => ⟨0,0,0,1,0⟩
  | .measure _ _ => ⟨0,0,0,0,1⟩
  | _ => zeroPublic

def ledger : List Event → PublicCharge
  | [] => zeroPublic
  | e::es => (eventPublic e).add (ledger es)

theorem public_add_assoc (a b c : PublicCharge) :
    a.add (b.add c)=(a.add b).add c := by
  cases a;cases b;cases c
  simp [PublicCharge.add,Nat.add_assoc]

theorem ledger_append (xs ys : List Event) :
    ledger (xs++ys)=(ledger xs).add (ledger ys) := by
  induction xs with
  | nil =>
    change ledger ys=zeroPublic.add (ledger ys)
    simp only [PublicCharge.add,zeroPublic,Nat.zero_add]
  | cons x xs ih => simp only [List.cons_append,ledger,ih,public_add_assoc]

theorem step_ledger {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (c : Configuration pc bankCount n)
    (e : Execution pc bankCount n) (he : e∈step P B c) :
    ledger e.events=e.charge.public := by
  rcases c with ⟨⟨label,v,S⟩,X,status⟩
  by_cases hstop : status≠.running
  · have heq : e=⟨⟨⟨label,v,S⟩,X,status⟩,{},[]⟩ := by
      simpa only [step,if_pos hstop,List.mem_singleton] using he
    subst e
    rfl
  · have hstatus : status=.running := not_ne_iff.mp hstop
    subst status
    cases label with
    | none =>
      simp only [step,ne_eq,not_true_eq_false,if_false,List.mem_singleton] at he
      subst e
      rfl
    | some q =>
      cases hc : P.code q with
      | classical body =>
        rw [step_classical P B q v S X body hc,List.mem_singleton] at he
        subst e
        rfl
      | coin destination next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_map] at he
        obtain ⟨bit,_,rfl⟩ := he
        rfl
      | forward next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        rfl
      | backward next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        rfl
      | known tag next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        rfl
      | measure zero one =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_map] at he
        obtain ⟨bit,_,rfl⟩ := he
        rfl
      | note mark next =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        rfl
      | halt accepted =>
        simp only [step,ne_eq,not_true_eq_false,if_false,hc,List.mem_singleton] at he
        subst e
        rfl

theorem run_ledger {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ) (c : Configuration pc bankCount n)
    (e : Execution pc bankCount n) (he : e∈run P B ticks c) :
    ledger e.events=e.charge.public := by
  induction ticks generalizing c e with
  | zero =>
    simp only [run,List.mem_singleton] at he
    subst e
    rfl
  | succ ticks ih =>
    simp only [run,List.mem_flatMap,List.mem_map] at he
    obtain ⟨first,hfirst,rest,hrest,rfl⟩ := he
    rw [ledger_append,step_ledger P B c first hfirst,ih first.last rest hrest]
    rfl

theorem ledger_measurements (events : List Event) :
    (ledger events).measurements=(measurementEvents events).length := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    cases e <;> simp [ledger,eventPublic,measurementEvents,PublicCharge.add,zeroPublic,ih,Nat.add_comm]

theorem run_measurements {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ) (c : Configuration pc bankCount n)
    (e : Execution pc bankCount n) (he : e∈run P B ticks c) :
    (measurementEvents e.events).length=e.charge.measurements := by
  rw [←ledger_measurements,run_ledger P B ticks c e he]
  rfl

theorem no_measurements_of_zero {pc bankCount n : ℕ} (P : Program pc bankCount)
    (B : Matrix (Reg n) (Reg n) ℂ) (ticks : ℕ) (c : Configuration pc bankCount n)
    (e : Execution pc bankCount n) (he : e∈run P B ticks c)
    (hz : e.charge.measurements=0) : measurementEvents e.events=[] := by
  exact List.length_eq_zero_iff.mp ((run_measurements P B ticks c e he).trans hz)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.HybridController.EventLedger
