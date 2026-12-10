import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquare
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution

/-! A clean raw TM0 square on canonical four-field fraction codecs.

The source square preserves its input. This shell actually drains that source
before halting, leaving only the product output, so the raw compiler's clean
tape contract can be used by a subsequent runtime-counted iteration.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquareRaw

abbrev Slot := PaidFractionSquare.Slot
inductive Label where
  | square (l : PaidFractionSquare.Label)
  | drain (l : Fin 1)
  | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.square default⟩
abbrev Local := PaidFractionSquare.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev sourceSlot : Slot := .inr 0
abbrev outputSlot : Slot := .inl .output
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .square l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt id Label.square (.drain 0)
      id (fun _ w => w) (PaidFractionSquare.program l)
  | .drain l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (fun _ : Fin 1 => sourceSlot) Label.drain .done
      PaidFractionSquare.getIO PaidFractionSquare.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .done => .load (fun _ => default) .halt

def budget (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  PaidFractionSquare.budget x + (RedundantGridTable.encode x).length ^ 2 +
    3 * (RedundantGridTable.encode x).length + 3 + 1

theorem initial_state (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    (PaidFractionSquare.initial x).stk =
      Function.update (fun _ => []) sourceSlot (RedundantGridTable.encode x).reverse := by
  funext k
  cases k with
  | inl k => simp [PaidFractionSquare.initial, PaidFractionSquare.state,
      PaidFractionSquare.childInput, sourceSlot]
  | inr i => fin_cases i <;> simp [PaidFractionSquare.initial, PaidFractionSquare.state,
      sourceSlot]

theorem final_state (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Function.update (PaidFractionSquare.finalState x) sourceSlot [] =
      Function.update (fun _ => []) outputSlot
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)).reverse := by
  funext k
  cases k with
  | inl k => cases k <;> simp [PaidFractionSquare.finalState, PaidFractionSquare.state,
      sourceSlot, outputSlot]
  | inr i => fin_cases i <;> simp [PaidFractionSquare.finalState, PaidFractionSquare.state,
      sourceSlot, outputSlot]

theorem source_exec (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init sourceSlot (RedundantGridTable.encode x).reverse)
      ⟨none, default, Function.update (fun _ => []) outputSlot
        (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)).reverse⟩ (budget x) := by
  obtain ⟨n, hr, hc⟩ := PaidFractionSquare.source_exec x
  obtain ⟨hs, hsc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution id Label.square (.drain 0) id
    (fun _ w => w) id (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    PaidFractionSquare.program program (fun _ => rfl) default n _ _ hr
  have hi : (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg Label.square (.drain 0) (fun _ w => w) id
      (default : Local) (PaidFractionSquare.initial x) : Config) =
      TM2.init sourceSlot (RedundantGridTable.encode x).reverse := by
    change (⟨some (.square default), default, (PaidFractionSquare.initial x).stk⟩ : Config) = _
    rw [initial_state]
    rfl
  have es : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init sourceSlot (RedundantGridTable.encode x).reverse)
      ⟨some (.drain 0), default, PaidFractionSquare.finalState x⟩
      (PaidFractionSquare.budget x) := by
    refine ⟨n, ?_, ?_⟩
    · rw [hi] at hs
      simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_none, Option.getD_none, id_eq] using hs
    · rw [hi] at hsc
      exact hsc.trans_le hc
  let bits := (RedundantGridTable.encode x).reverse
  let S := PaidFractionSquare.finalState x
  let code : Fin 1 → Slot := fun _ => sourceSlot
  have hinj : Function.Injective code := fun _ _ _ => Subsingleton.elim _ _
  have hframe : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits) = S := by
    apply Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same _ _ _ hinj
    intro k
    fin_cases k
    rfl
  have hframe' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []) =
      Function.update S sourceSlot [] := by
    have h := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack bits) hinj 0 []
    simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack_update, hframe, code] using h
  obtain ⟨hd, hdc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code Label.drain .done
    PaidFractionSquare.getIO PaidFractionSquare.putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k word => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k word)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram program (fun _ => rfl) (default : Local)
    (bits.length + 1) _ _ (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run bits none)
  have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.drain 0), default, S⟩
      ⟨some .done, default, Function.update S sourceSlot []⟩
      (bits.length ^ 2 + 3 * bits.length + 3) := by
    have hdefault : PaidFractionSquare.putIO (default : Local) none = default := rfl
    refine ⟨bits.length + 1, ?_, ?_⟩
    · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
        Option.getD_none, hframe, hframe', hdefault] using hd
    · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hframe,
        hdefault] using hdc.trans_le (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock bits none).le
  have done : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, default, Function.update S sourceSlot []⟩
      ⟨none, default, Function.update S sourceSlot []⟩ 1 := ⟨1, rfl, le_rfl⟩
  have run := (es.trans ed).trans done
  rw [show Function.update S sourceSlot [] = _ from final_state x] at run
  simpa only [budget, bits, List.length_reverse, Nat.add_assoc] using run

theorem budget_length_bound (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    budget x ≤ 41000000 * (1 + (RedundantGridTable.encode x).length) ^ 3 := by
  let n := (RedundantGridTable.encode x).length
  have hbase : 1 + 2 * n ≤ 2 * (1 + n) := by omega
  have hcube := Nat.pow_le_pow_left hbase 3
  have hsmall : 21 * n ^ 2 + 37 * n + 23 ≤ 1000000 * (1 + n) ^ 3 := by
    nlinarith [Nat.zero_le (n ^ 3)]
  have he : budget x = 5000000 * (1 + 2 * n) ^ 3 + (21 * n ^ 2 + 37 * n + 23) := by
    simp only [budget, PaidFractionSquare.budget, PaidFractionSquare.prepareBudget_closed_form,
      List.length_reverse]
    dsimp [n]
    ring
  rw [he]
  dsimp [n] at hcube hsmall ⊢
  nlinarith only [hcube, hsmall]

theorem output_length (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)).length ≤
      8 * (RedundantGridTable.encode x).length + 4 := by
  have h := PaidFractionMultiplication.output_length
    x.num.1 x.num.2 x.den.1 x.den.2 x.num.1 x.num.2 x.den.1 x.den.2
  rw [PaidFractionMultiplication.output_encode_mul] at h
  have hi := congrArg List.length (PaidFractionSquare.square_input x)
  simp only [List.length_reverse, List.length_append] at hi
  omega

theorem raw_square :
    ∃ (q coef : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < coef ∧
      ∀ x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac,
        Runs M (RedundantGridTable.encode x)
          (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x))
          (coef * (1 + (RedundantGridTable.encode x).length) ^ 3)
          (coef * (1 + (RedundantGridTable.encode x).length) ^ 3) := by
  obtain ⟨q, M, C, hC, hM⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler program sourceSlot outputSlot
  refine ⟨q, 42000000 * C, M, Nat.mul_pos (by decide) hC, ?_⟩
  intro x
  obtain ⟨steps, hr, hc⟩ := source_exec x
  have hraw := hM (RedundantGridTable.encode x)
    (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)) steps default hr
  have hlen : 1 + (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)).length ≤
      9 * (1 + (RedundantGridTable.encode x).length) := by
    have h := output_length x
    omega
  have hsq := Nat.pow_le_pow_left hlen 2
  have h23 : (1 + (RedundantGridTable.encode x).length) ^ 2 ≤
      (1 + (RedundantGridTable.encode x).length) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  have hb := budget_length_bound x
  have hsum : (1 + (RedundantGridTable.encode x).length) ^ 2 +
      Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock program steps (TM2.init sourceSlot (RedundantGridTable.encode x).reverse) +
      (1 + (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x)).length) ^ 2 ≤
        42000000 * (1 + (RedundantGridTable.encode x).length) ^ 3 := by
    nlinarith only [hc, hb, hsq, h23]
  have ht := (Nat.mul_le_mul_left C hsum).trans_eq
    (show C * (42000000 * (1 + (RedundantGridTable.encode x).length) ^ 3) =
      42000000 * C * (1 + (RedundantGridTable.encode x).length) ^ 3 by ring)
  exact runs_mono hraw ht ht

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSquareRaw
