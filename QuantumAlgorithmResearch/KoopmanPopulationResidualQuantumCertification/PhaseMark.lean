module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PrefixControl
public import Mathlib.Basic.Complex.Basic

/-!

A conjunction of addressed basis bits selects one of three fixed
diagonal gates. This implements the conditional phases with a clean,
reusable flag bank.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PhaseMark

open PrefixControl

inductive Phase
  | z
  | s
  | sAdjoint

noncomputable def Phase.value : Phase → ℂ
  | .z => -1
  | .s => Complex.I
  | .sAdjoint => -Complex.I

inductive Gate
  | flag (gate : PrefixControl.Gate)
  | phase (flag : ℕ) (phase : Phase)

abbrev State := WireValues × ℂ

noncomputable def applyGate (input : WireValues) (f : State) : Gate → State
  | .flag g => (PrefixControl.applyGate input f.1 g,f.2)
  | .phase flag p => (f.1,if f.1 flag then p.value*f.2 else f.2)

noncomputable def execute (input : WireValues) (word : List Gate) (f : State) : State :=
  word.foldl (applyGate input) f

/-- One flag phase with compute and uncompute. -/
def compile (cs : List Condition) (p : Phase) : List Gate :=
  let ctl := prepare cs
  let flags := ctl.1.map Gate.flag
  flags ++ [.phase ctl.2 p] ++ flags.reverse

private theorem flag_word (input f : WireValues) (l : List PrefixControl.Gate) (a : ℂ) :
    execute input (l.map .flag) (f,a) = (PrefixControl.execute input l f,a) := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih => exact ih (PrefixControl.applyGate input f g)

/-- The actual compiled diagonal word implements the phase on every
    computational coordinate, with all flags clean again. -/
theorem compile_execute (input : WireValues) (cs : List Condition) (p : Phase) (a : ℂ) :
    execute input (compile cs p) (fun _ => false,a) =
      (fun _ => false,if cs.all (Condition.holds input) then p.value*a else a) := by
  let t := prepare cs
  let f : WireValues := fun _ => false
  let g := PrefixControl.execute input t.1 f
  change execute input ((t.1.map .flag ++ [.phase t.2 p]) ++ (t.1.map .flag).reverse)
    (f,a) = _
  simp only [execute, List.foldl_append]
  change execute input (t.1.map Gate.flag).reverse
    (applyGate input (execute input (t.1.map .flag) (f,a)) (.phase t.2 p)) = _
  rw [flag_word]
  change execute input (t.1.map Gate.flag).reverse
    (g,if g t.2 then p.value*a else a) = _
  rw [← List.map_reverse, flag_word, execute_reverse, show g t.2 = _ from prepared_flag input cs]

theorem compile_length (cs : List Condition) (p : Phase) :
    (compile cs p).length = 2*(cs.length+1)+1 := by
  simp only [compile, List.length_append, List.length_reverse, List.length_map,
    (prepare_ledger cs).1, List.length_cons, List.length_nil]
  omega

noncomputable def run (input : WireValues) (cs : List Condition) (p : Phase) (a : ℂ) : ℂ :=
  (execute input (compile cs p) (fun _ => false,a)).2

theorem run_eq (input : WireValues) (cs : List Condition) (p : Phase) (a : ℂ) :
    run input cs p a = if cs.all (Condition.holds input) then p.value*a else a :=
  congrArg Prod.snd (compile_execute input cs p a)

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PhaseMark
