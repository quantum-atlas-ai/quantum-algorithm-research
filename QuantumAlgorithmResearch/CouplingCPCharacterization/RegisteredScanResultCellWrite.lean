import Qatlib.Concepts.BitWordCompiler.CanonicalCodec.BitWordCompiler
open Qatlib.Concepts.ClassicalTape.TapeCompilation
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! A conditional native write at an already reserved result cell.
The two entry labels explicitly represent an externally latched bit. This
module does not generate that bit, select its entry label from a quantum
measurement, or extend a deterministic `Runs` across a measurement pause.
The actual instruction writes without moving the head; it must not be
replaced by a left move and a change of the coordinate origin. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanResultCellWrite
set_option autoImplicit false
open Turing

/-- A fixed three-state table, independent of the packet and outcome.
State 0 writes zero, state 1 writes one, state 2 halts. -/
def program : TM0.Machine Symbol (Fin 3)
  | 0,_ => some (2,.write (some false))
  | 1,_ => some (2,.write (some true))
  | _,_ => none

/-- The source of this latched label remains an external obligation. -/
def latched (b : Bool) : Fin 3 := if b then 1 else 0

theorem write_reserved (tail : Bits) (b : Bool) :
    (Tape.mk₁ ((false::tail).map some)).write (some b) =
      Tape.mk₁ ((b::tail).map some) := by
  rfl

/-- One real native instruction, with zero displacement and no residual
symbols on the left. The initial control label is explicitly latched. -/
theorem run_write (tail : Bits) (b : Bool) :
    run program 1 ⟨latched b,Tape.mk₁ ((false::tail).map some)⟩ =
      some ⟨2,Tape.mk₁ ((b::tail).map some)⟩ ∧
    offset program ⟨latched b,Tape.mk₁ ((false::tail).map some)⟩ 1 = 0 ∧
    TM0.step program ⟨2,Tape.mk₁ ((b::tail).map some)⟩ = none := by
  cases b <;> exact ⟨rfl,rfl,rfl⟩

/-- A clean raw receipt supplies an actual tape at its original absolute
origin. The separate, explicitly latched write acts on that same tape.
This conclusion is deliberately not `Runs M input (b::tail)`: it is a
different instruction table after a still-external control handoff. -/
theorem after_runs {q : ℕ} (M : TM0.Machine Symbol (Fin (q+1)))
    (input tail : Bits) (time space : ℕ)
    (h : Runs M input (false::tail) time space) (b : Bool) :
    ∃ t cfg,
      t ≤ time ∧ BitMachineAfter M (input.map some) t = some cfg ∧
      TM0.step M cfg = none ∧ headPosition M input t = 0 ∧
      cfg.Tape = Tape.mk₁ ((false::tail).map some) ∧
      run program 1 ⟨latched b,cfg.Tape⟩ =
        some ⟨2,Tape.mk₁ ((b::tail).map some)⟩ ∧
      offset program ⟨latched b,cfg.Tape⟩ 1 = 0 ∧
      TM0.step program ⟨2,Tape.mk₁ ((b::tail).map some)⟩ = none := by
  rcases h with ⟨_,t,cfg,ht,hr,hstop,hpos,hout,hleft,_⟩
  have hT := tape_eq_output cfg.Tape (false::tail) hout hleft
  refine ⟨t,cfg,ht,hr,hstop,hpos,hT,?_⟩
  rw [hT]
  exact run_write tail b

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanResultCellWrite
