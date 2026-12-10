import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackModel
import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

/-! Fixed lowering of finite bit-stack instructions to genuine TM2 source
statements. The extra boot label precedes the fixed entry, while TM2's outer
none label denotes actual stopping. No runtime program or arithmetic oracle
is placed on the work tapes. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTM2
open Turing


abbrev Label (states : ℕ) := Option (Fin states)
abbrev Local := Option Bool
abbrev Config (states stackCount : ℕ) :=
  TM2.Cfg (fun _ : Fin stackCount => Bool) (Label states) Local
abbrev Statement (states stackCount : ℕ) :=
  TM2.Stmt (fun _ : Fin stackCount => Bool) (Label states) Local

def lowerInstruction {states stackCount : ℕ} :
    BitStackInstruction states stackCount → Statement states stackCount
  | .halt => .halt
  | .push i b next => .push i (fun _ => b) (.goto (fun _ => some next))
  | .pop i empty zero one =>
      .pop i (fun _ head => head)
        (.branch Option.isNone
          (.goto (fun _ => some empty))
          (.branch (fun head => head.getD false)
            (.goto (fun _ => some one)) (.goto (fun _ => some zero))))

/-- `default : Label states` is definitionally `none`, independently of states.
The boot statement pays a source transition to the actual fixed entry. -/
def program {states stackCount : ℕ}
    (P : Fin states → BitStackInstruction states stackCount) (entry : Fin states) :
    Label states → Statement states stackCount
  | none => .goto (fun _ => some entry)
  | some pc => lowerInstruction (P pc)

def real {states stackCount : ℕ} (x : BitStackConfig states stackCount) (v : Local) :
    Config states stackCount := ⟨some (some x.pc),v,x.tapes⟩

def stopped {states stackCount : ℕ} (x : BitStackConfig states stackCount) (v : Local) :
    Config states stackCount := ⟨none,v,x.tapes⟩

def boot {states stackCount : ℕ} (x : BitStackConfig states stackCount) :
    Config states stackCount := ⟨some none,none,x.tapes⟩

/-- Every actual source instruction lowers literally, including empty pop.
TM2 writes [] to an empty popped tape, which must be proved extensionally equal
to the BitStack convention of leaving that empty tape family unchanged. -/
def InstructionSpecification : Prop :=
  ∀ (states stackCount : ℕ) (P : Fin states → BitStackInstruction states stackCount)
    (entry : Fin states),
    (∀ label,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackNodes (program P entry label)≤1) ∧
    (∀ (x : BitStackConfig states stackCount) (v : Local), P x.pc≠.halt →
      ∃ w : Local,
        TM2.step (program P entry) (real x v)=some (real (bitStackStep P x) w)) ∧
    (∀ (x : BitStackConfig states stackCount) (v : Local), P x.pc=.halt →
      TM2.step (program P entry) (real x v)=some (stopped x v)) ∧
    (∀ (x : BitStackConfig states stackCount) (v : Local),
      TM2.step (program P entry) (stopped x v)=none) ∧
    (∀ tapes : Fin stackCount → List Bool,
      TM2.step (program P entry) (boot (⟨entry,tapes⟩ : BitStackConfig states stackCount))=
        some (real (⟨entry,tapes⟩ : BitStackConfig states stackCount) none))

/-- An absorbed BitStack fuel is converted to the first actual TM2 stop.
The clock is the sum of actual outward/return sweeps, not BitStack fuel.
No completeness, nonempty stack alphabet, or entry=default assumption is used.
`j+2` consists of boot, j nonhalt source transitions, then one real halt.
At j+3 and every later fuel, stackRun is none rather than an absorbed result. -/
def FirstStopSpecification : Prop :=
  ∀ (states stackCount : ℕ) (P : Fin states → BitStackInstruction states stackCount)
    (entry : Fin states) (tapes : Fin stackCount → List Bool) (fuel height : ℕ),
    let x : BitStackConfig states stackCount := ⟨entry,tapes⟩
    let M := program P entry
    P (bitStackRun P fuel x).pc=.halt →
    (∀ i≤fuel,bitStackStoredBits (bitStackRun P i x)≤height) →
    ∃ (j : ℕ) (v : Local),
      j≤fuel ∧ bitStackRun P j x=bitStackRun P fuel x ∧
      (∀ i<j,P (bitStackRun P i x).pc≠.halt) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M (j+2) (boot x)=some (stopped (bitStackRun P fuel x) v) ∧
      TM2.step M (stopped (bitStackRun P fuel x) v)=none ∧
      (∀ i<j+2,∃ c : Config states stackCount,
        Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M i (boot x)=some c ∧ c.l≠none) ∧
      (∀ extra,Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun M (j+3+extra) (boot x)=none) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock M (j+2) (boot x)≤(j+2)*(2*height+5) ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxClock M (j+2) (boot x)≤2*height+5 ∧
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunMaxHeight M (j+2) (boot x)≤height

def AdapterSpecification : Prop := InstructionSpecification ∧ FirstStopSpecification

end QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTM2
