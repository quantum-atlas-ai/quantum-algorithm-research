import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanController
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! A finite prefix of actual silent advances reaches the first external
event. The proof budget is not evaluated or supplied to the runtime loop. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoopTrace
set_option autoImplicit false
open RegisteredScanController
variable {N : ℕ}

inductive FirstEvent (W : List FiniteGateCode) (ws : List (Fin N)) (V : List FiniteGateCode) :
    List (Task N) → ℕ → Event N → State N → Prop where
  | stop {ts : List (Task N)} {event : Event N} {next : State N}
      (step : advance W ws V (.running ts) none=.ok (event,next))
      (external : event≠.silent) : FirstEvent W ws V ts 1 event next
  | silent {ts tail : List (Task N)} {k : ℕ} {event : Event N} {next : State N}
      (step : advance W ws V (.running ts) none=.ok (.silent,.running tail))
      (rest : FirstEvent W ws V tail k event next) : FirstEvent W ws V ts (k+1) event next

variable {W : List FiniteGateCode} {ws : List (Fin N)} {V : List FiniteGateCode}
  {ts : List (Task N)} {k : ℕ} {event : Event N} {next : State N}

theorem positive (h : FirstEvent W ws V ts k event next) : 1≤k := by
  cases h <;> omega

theorem external (h : FirstEvent W ws V ts k event next) : event≠.silent := by
  induction h with
  | stop _ he => exact he
  | silent _ _ ih => exact ih

theorem budget_bound (h : FirstEvent W ws V ts k event next) :
    k ≤ stateBudget W ws V (.running ts) := by
  induction h with
  | stop _ _ => simp only [stateBudget]; omega
  | silent hs _ ih =>
    have hd := advance_budget W ws V _ _ none .silent hs
    omega

theorem execution (h : FirstEvent W ws V ts k event next) :
    Execution W ws V k (.running ts) next := by
  induction h with
  | stop hs _ => exact .step none _ hs (.nil _)
  | silent hs _ ih => exact .step none .silent hs ih

theorem execution_append {a b : ℕ} {s t u : State N}
    (first : Execution W ws V a s t) (second : Execution W ws V b t u) :
    Execution W ws V (a+b) s u := by
  induction first with
  | nil => simpa using second
  | step f e hs _ ih =>
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (Execution.step f e hs (ih second))

theorem execution_snoc {a : ℕ} {s t u : State N} {f : Option (Fin 2)} {e : Event N}
    (first : Execution W ws V a s t) (hs : advance W ws V t f=.ok (e,u)) :
    Execution W ws V (a+1) s u :=
  execution_append first (.step f e hs (.nil _))

/-- Existence needs no supplied outcome or next-state certificate. -/
theorem exists_first (W : List FiniteGateCode) (ws : List (Fin N))
    (V : List FiniteGateCode) (ts : List (Task N)) :
    ∃ k event next, FirstEvent W ws V ts k event next := by
  generalize hfuel : stateBudget W ws V (.running ts)=fuel
  induction fuel using Nat.strong_induction_on generalizing ts with
  | h fuel ih =>
    cases ht : tick W ws V ts with
    | silent tail =>
      have hs : advance W ws V (.running ts) none=.ok (.silent,.running tail) := by
        simp only [advance,ht,tickResult]
      have hd : stateBudget W ws V (.running tail)<fuel := by
        have hdec := advance_budget W ws V _ _ none .silent hs
        omega
      obtain ⟨k,e,t,rest⟩ := ih _ hd tail rfl
      exact ⟨k+1,e,t,.silent hs rest⟩
    | gate g tail =>
      exact ⟨1,.gate g,.running tail,.stop (by simp only [advance,ht,tickResult]) (by simp)⟩
    | measure w tail =>
      exact ⟨1,.measure w,.pending w tail,.stop (by simp only [advance,ht,tickResult]) (by simp)⟩
    | finish =>
      exact ⟨1,.finish,.finished,.stop (by simp only [advance,ht,tickResult]) (by simp)⟩

/-- A binary counter may still cause a number of calls linear in its value. -/
theorem empty_prefix (n : ℕ) :
    FirstEvent [] ([] : List (Fin N)) [] [.repeat n] (4*n+2) .finish .finished := by
  induction n with
  | zero => exact .silent rfl (.stop rfl (by simp))
  | succ n ih =>
    have h := FirstEvent.silent (W:=[]) (ws:=([] : List (Fin N))) (V:=[])
      (ts:=[.repeat (n+1)]) rfl
      (.silent rfl (.silent rfl (.silent rfl ih)))
    simpa [Nat.mul_add,Nat.add_assoc] using h

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanDriverLoopTrace
