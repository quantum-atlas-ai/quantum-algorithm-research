import QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerAssemblyModel
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerAssembly
open Turing

/-- Reindexing a store changes names only, with no simulated runtime step. -/
def reindexStore {Bank Bank' : Type} (banks : Bank ≃ Bank')
    (S : Bank → List Bool) : Bank' → List Bool := fun k => S (banks.symm k)

theorem reindexStore_update {Bank Bank' : Type} [DecidableEq Bank] [DecidableEq Bank']
    (banks : Bank ≃ Bank') (S : Bank → List Bool) (k : Bank) (bits : List Bool) :
    reindexStore banks (Function.update S k bits) =
      Function.update (reindexStore banks S) (banks k) bits := by
  funext j
  by_cases h : j = banks k
  · subst j
    change Function.update S k bits (banks.symm (banks k)) =
      Function.update (reindexStore banks S) (banks k) bits (banks k)
    rw [banks.symm_apply_apply]
    simp only [Function.update_self]
  · have hj : banks.symm j ≠ k := by
      intro he
      apply h
      simpa using congrArg banks he
    simp [reindexStore, h, hj]

def mapConfig {Bank Bank' Label Label' : Type} (banks : Bank ≃ Bank')
    (labels : Label → Label') (c : TM2.Cfg (fun _ : Bank => Bool) Label Local) :
    TM2.Cfg (fun _ : Bank' => Bool) Label' Local :=
  ⟨c.l.map labels, c.var, reindexStore banks c.stk⟩

theorem mapStmt_step {Bank Bank' Label Label' : Type}
    [DecidableEq Bank] [DecidableEq Bank'] (banks : Bank ≃ Bank')
    (labels : Label → Label') (q : TM2.Stmt (fun _ : Bank => Bool) Label Local)
    (v : Local) (S : Bank → List Bool) :
    TM2.stepAux (mapStmt banks labels q) v (reindexStore banks S) =
      mapConfig banks labels (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simpa only [mapStmt, TM2.stepAux, reindexStore, Equiv.symm_apply_apply,
      ← reindexStore_update] using ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simpa only [mapStmt, TM2.stepAux, reindexStore, Equiv.symm_apply_apply]
      using ih (f v (S k).head?) S
  | pop k f q ih =>
    simpa only [mapStmt, TM2.stepAux, reindexStore, Equiv.symm_apply_apply,
      ← reindexStore_update] using ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih => simpa only [mapStmt, TM2.stepAux] using ih (f v) S
  | branch f a b iha ihb =>
    cases h : f v
    · simpa only [mapStmt, TM2.stepAux, h, cond_false] using ihb v S
    · simpa only [mapStmt, TM2.stepAux, h, cond_true] using iha v S
  | goto f => rfl
  | halt => rfl

/-- Static assembly preserves the original measured tape-sweep cost exactly. -/
theorem mapStmt_clock {Bank Bank' Label Label' : Type}
    [DecidableEq Bank] [DecidableEq Bank'] (banks : Bank ≃ Bank')
    (labels : Label → Label') (q : TM2.Stmt (fun _ : Bank => Bool) Label Local)
    (v : Local) (S : Bank → List Bool) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock
      (mapStmt banks labels q) v (reindexStore banks S) =
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock q v S := by
  induction q generalizing v S with
  | push k f q ih =>
    simpa only [mapStmt, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      reindexStore, Equiv.symm_apply_apply, ← reindexStore_update] using
      congrArg (fun n => 2 * (S k).length + 3 + n)
        (ih v (Function.update S k (f v :: S k)))
  | peek k f q ih =>
    simpa only [mapStmt, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      reindexStore, Equiv.symm_apply_apply] using
      congrArg (fun n => 2 * (S k).length + 2 + n) (ih (f v (S k).head?) S)
  | pop k f q ih =>
    simpa only [mapStmt, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
      reindexStore, Equiv.symm_apply_apply, ← reindexStore_update] using
      congrArg (fun n => (S k).length + (S k).tail.length + 2 + n)
        (ih (f v (S k).head?) (Function.update S k (S k).tail))
  | load f q ih =>
    simpa only [mapStmt, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock]
      using ih (f v) S
  | branch f a b iha ihb =>
    cases h : f v
    · simpa only [mapStmt, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
        h, Bool.false_eq_true, ite_false] using ihb v S
    · simpa only [mapStmt, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackClock,
        h, ite_true] using iha v S
  | goto f => rfl
  | halt => rfl

end QuantumAlgorithmResearch.LCHSCommutatorScaling.NativeControllerAssembly
