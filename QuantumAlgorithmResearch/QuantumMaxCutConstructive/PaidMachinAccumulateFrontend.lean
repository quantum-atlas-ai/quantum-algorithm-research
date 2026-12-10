import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAccumulate
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A real raw-input frontend for one exact Machin accumulation.

The frame header is actually parsed by Frozen's FramedTake. The supplied term
state and original accumulator are routed to the actual term-plus-add source.
Arithmetic residuals are kept here for the paid residual compiler to clear.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAccumulateFrontend

inductive Slot where
  | raw | extract (k : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Slot) | core (k : PaidMachinAccumulate.Slot)
  deriving DecidableEq, Fintype
inductive Label where
  | start (l : Fin 1) | extract (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Label) | reset
  | transfer (l : Fin 1) | core (l : PaidMachinAccumulate.Label) | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local × PaidMachinAccumulate.Local × Symbol
instance : Inhabited Local := ⟨(default, default, none)⟩
instance : Fintype Local := by
  letI : Fintype PaidMachinAccumulate.Local := inferInstance
  exact inferInstanceAs (Fintype (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local × PaidMachinAccumulate.Local × Symbol))
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev outputSlot : Slot := .core PaidMachinAccumulate.outputSlot

def extractCode : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Slot → Slot
  | .output => .core PaidMachinAccumulate.termInputSlot
  | k => .extract k
def startCode : Fin 2 → Slot | 0 => .raw | _ => .extract .reader
def transferCode : Fin 2 → Slot | 0 => .extract .reader | _ => .core PaidMachinAccumulate.accumulatorSlot
def getExtract (v : Local) := v.1
def putExtract (v : Local) (w : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.Local) : Local := (w, v.2)
def getCore (v : Local) := v.2.1
def putCore (v : Local) (w : PaidMachinAccumulate.Local) : Local := (v.1, w, v.2.2)
def getIO (v : Local) := v.2.2
def putIO (v : Local) (w : Symbol) : Local := (v.1, v.2.1, w)
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.extract default)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .extract l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt extractCode Label.extract .reset
      getExtract putExtract (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program l)
  | .reset => .load (fun _ => default) (.goto (fun _ => .transfer 0))
  | .transfer l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt transferCode Label.transfer (.core default)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .core l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.core Label.core .done
      getCore putCore (PaidMachinAccumulate.program l)
  | .done => .load (fun _ => default) .halt
def state (raw reader : Bits) (core : PaidMachinAccumulate.Slot → Bits) : Slot → Bits
  | .raw => raw | .extract .reader => reader | .extract _ => []
  | .core k => core k
def input (power odd : ℕ) (negative : Bool) (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Bits :=
  framed (PaidMachinTerm.input power odd negative) ++ RedundantGridTable.encode acc
def finalState (acc item : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  state [] [] (PaidMachinAccumulate.finalState acc item)
def budget (power odd : ℕ) (negative : Bool) (hp : 0 < power) (ho : 0 < odd)
    (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  20 * (1 + (input power odd negative acc).length) ^ 2 +
    (5000 * ((PaidMachinTerm.input power odd negative).length + 1) *
      (1 + (input power odd negative acc).length) ^ 2 + 1) +
    20 * (1 + (RedundantGridTable.encode acc).length) ^ 2 +
    PaidMachinAccumulate.budget power odd negative hp ho acc + 1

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

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code) (labels : Λ → Label)
    (ret : Label) (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ)
    (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ allowance := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none, hs, hi, hf] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hC.trans_le hc

theorem extractCode_inj : Function.Injective extractCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [extractCode]
private theorem startCode_inj : Function.Injective startCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [startCode]
private theorem transferCode_inj : Function.Injective transferCode := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [transferCode]

theorem start_call (bits : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init Slot.raw bits.reverse)
      ⟨some (.extract default), default, state [] bits (fun _ => [])⟩
      (20 * (1 + bits.length) ^ 2) := by
  have hi : (TM2.init Slot.raw bits.reverse : Config) =
      ⟨some (.start 0), default, state bits.reverse [] (fun _ => [])⟩ := by
    change (⟨some (.start 0), default, Function.update (fun _ => []) Slot.raw bits.reverse⟩ : Config) = _
    congr 1
    funext k
    cases k with
    | raw => simp [state]
    | extract k => cases k <;> simp [state]
    | core k => simp [state]
  rw [hi]
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO default)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO default)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_nil, Nat.add_zero] at hr hc
  refine lift startCode startCode_inj Label.start (.extract default)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) default _ _ _ _ _ _ _
    ⟨bits.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | raw => exact (hj 0 rfl).elim
    | extract k => cases k <;> first | rfl | exact (hj 1 rfl).elim
    | core k => rfl

theorem extract_call (bits tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.extract default), default, state [] (framed bits ++ tail) (fun _ => [])⟩
      ⟨some (.transfer 0), default, state [] tail
        (Function.update (fun _ => []) PaidMachinAccumulate.termInputSlot bits.reverse)⟩
      (5000 * (bits.length + 1) * (1 + (framed bits ++ tail).length) ^ 2 + 1) := by
  obtain ⟨ticks, last, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.complete bits tail [] default
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  let S := state [] (framed bits ++ tail) (fun _ => [])
  let T := state [] tail (Function.update (fun _ => []) PaidMachinAccumulate.termInputSlot bits.reverse)
  have e := lift extractCode extractCode_inj Label.extract .reset
    getExtract putExtract (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.program (fun _ => rfl) default S T
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store (framed bits ++ tail) [] [] [])
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store tail [] [] bits.reverse) default last _
    ⟨ticks, hr, hc⟩
    (by intro k; cases k <;> rfl)
    (by intro k; cases k <;> simp [T, state, extractCode, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.FramedTake.store])
    (by
      intro j hj
      cases j with
      | raw => rfl
      | extract k =>
        cases k with
        | output => rfl
        | reader => exact (hj .reader rfl).elim
        | markers => exact (hj .markers rfl).elim
        | payload => exact (hj .payload rfl).elim
        | count => exact (hj .count rfl).elim
        | temporary => exact (hj .temporary rfl).elim
        | header => exact (hj .header rfl).elim
      | core k =>
        have hk : k ≠ PaidMachinAccumulate.termInputSlot := by
          intro h; subst k; exact hj .output rfl
        simp [S, T, state, hk])
  have er : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .reset, putExtract default last, T⟩
      ⟨some (.transfer 0), default, T⟩ 1 := ⟨1, rfl, le_rfl⟩
  exact e.trans er

theorem transfer_call (bits acc : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.transfer 0), default, state [] acc
        (Function.update (fun _ => []) PaidMachinAccumulate.termInputSlot bits)⟩
      ⟨some (.core default), default, state [] []
        (Function.update (Function.update (fun _ => []) PaidMachinAccumulate.termInputSlot bits)
          PaidMachinAccumulate.accumulatorSlot acc.reverse)⟩
      (20 * (1 + acc.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run acc [] (getIO default)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock acc [] (getIO default)
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at hr hc
  refine lift transferCode transferCode_inj Label.transfer (.core default)
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) default _ _ _ _ _ _ _
    ⟨acc.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j with
    | raw => rfl
    | extract k => cases k <;> first | rfl | exact (hj 0 rfl).elim
    | core k =>
      have hk : k ≠ PaidMachinAccumulate.accumulatorSlot := by
        intro h; subst k; exact hj 1 rfl
      simp [state, hk]

theorem source_exec (power odd : ℕ) (negative : Bool) (hp : 0 < power) (ho : 0 < odd)
    (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init Slot.raw (input power odd negative acc).reverse)
      ⟨none, default, finalState acc (RedundantMachinRecurrence.termData negative power odd hp ho)⟩
      (budget power odd negative hp ho acc) := by
  let item := RedundantMachinRecurrence.termData negative power odd hp ho
  have e0 := start_call (input power odd negative acc)
  have e1 := extract_call (PaidMachinTerm.input power odd negative) (RedundantGridTable.encode acc)
  have e2 := transfer_call (PaidMachinTerm.input power odd negative).reverse (RedundantGridTable.encode acc)
  have hi : Function.update (Function.update (fun _ => []) PaidMachinAccumulate.termInputSlot
      (PaidMachinTerm.input power odd negative).reverse) PaidMachinAccumulate.accumulatorSlot
      (RedundantGridTable.encode acc).reverse =
      (PaidMachinAccumulate.initial power odd negative acc).stk := by
    funext k
    cases k with
    | term k => cases k with
      | work k => cases k <;> simp [PaidMachinAccumulate.initial, PaidMachinAccumulate.state,
          PaidMachinAccumulate.termInputSlot, PaidMachinAccumulate.accumulatorSlot]
      | temp => simp [PaidMachinAccumulate.initial, PaidMachinAccumulate.state,
          PaidMachinAccumulate.termInputSlot, PaidMachinAccumulate.accumulatorSlot]
      | output => simp [PaidMachinAccumulate.initial, PaidMachinAccumulate.state,
          PaidMachinAccumulate.termInputSlot, PaidMachinAccumulate.accumulatorSlot]
    | addition k => cases k <;> simp [PaidMachinAccumulate.initial, PaidMachinAccumulate.state,
        PaidMachinAccumulate.termInputSlot, PaidMachinAccumulate.accumulatorSlot]
  rw [hi] at e2
  have e3 := lift Slot.core (fun _ _ h => Slot.core.inj h) Label.core .done
    getCore putCore (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidMachinAccumulate.program (fun _ => rfl) default
    (state [] [] (PaidMachinAccumulate.initial power odd negative acc).stk) (finalState acc item)
    (PaidMachinAccumulate.initial power odd negative acc).stk (PaidMachinAccumulate.finalState acc item)
    default default _ (PaidMachinAccumulate.source_exec power odd negative hp ho acc)
    (by intro k; rfl) (by intro k; rfl)
    (by intro j hj; cases j with
      | raw => rfl
      | extract k => cases k <;> rfl
      | core k => exact (hj k rfl).elim)
  have e4 : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, finalState acc item⟩
      ⟨none, default, finalState acc item⟩ 1 := ⟨1, rfl, le_rfl⟩
  simpa only [input, budget, putCore, getCore, item] using
    (((e0.trans e1).trans e2).trans e3).trans e4

theorem output (acc item : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    finalState acc item outputSlot =
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add acc item)).reverse :=
  PaidMachinAccumulate.output acc item

def budgetCoefficient : ℕ := 1000000000000

theorem budget_bound (power odd : ℕ) (negative : Bool) (hp : 0 < power) (ho : 0 < odd)
    (acc : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    budget power odd negative hp ho acc ≤
      budgetCoefficient * (1 + (input power odd negative acc).length) ^ 3 := by
  let item := RedundantMachinRecurrence.termData negative power odd hp ho
  let N := (input power odd negative acc).length
  let t := (PaidMachinTerm.input power odd negative).length
  let a := (RedundantGridTable.encode acc).length
  let i := (RedundantGridTable.encode item).length
  have ht : t ≤ N := by
    dsimp [N, t, input]
    simp only [framed, List.length_append]
    omega
  have ha : a ≤ N := by
    dsimp [N, a, input]
    simp only [List.length_append]
    omega
  have hi : i ≤ 3 * t + 6 := by
    have h := PaidMachinTerm.output_length power odd negative
    rw [PaidMachinTerm.output_termData power odd negative hp ho] at h
    exact h
  have hlen : 1 + a + i ≤ 10 * (1 + N) := by omega
  have hterm := PaidMachinTerm.budget_bound power odd negative
  have hterm' : PaidMachinTerm.budget power odd ≤ 100000 * (1 + N) ^ 3 :=
    hterm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change 1 + t ≤ _; omega) 3))
  have hh := PaidFractionMultiplicationAdditionHandoff.handoffBudget_bound_lengths
    (L := a + i) (RedundantGridTable.encode acc).reverse (RedundantGridTable.encode item).reverse
    (by simp only [List.length_reverse]; change a ≤ a + i; omega)
    (by simp only [List.length_reverse]; change i ≤ a + i; omega)
  have he : (PaidFractionAdditionProducts.input acc.num.1 acc.num.2 acc.den.1 acc.den.2
      item.num.1 item.num.2 item.den.1 item.den.2).length = a + i := by
    have h := congrArg List.length (PaidFractionAdditionFullPipeline.inputOfFractions_eq_products acc item)
    simp only [PaidFractionAdditionFullPipeline.inputOfFractions,
      List.length_reverse, List.length_append] at h
    exact h.symm
  have hfull := PaidFractionAdditionFullPipeline.fullBudget_input_length_bound
    acc.num.1 acc.num.2 acc.den.1 acc.den.2 item.num.1 item.num.2 item.den.1 item.den.2
  rw [he] at hfull
  have hlin : 1 + (a + i) ≤ 10 * (1 + N) := by omega
  have h2 := Nat.pow_le_pow_left hlin 2
  have h3 := Nat.pow_le_pow_left hlin 3
  have ht2 := Nat.pow_le_pow_left (show 1 + a ≤ 1 + N by omega) 2
  have hpow : (1 + N) ^ 2 ≤ (1 + N) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  have htake : 5000 * (t + 1) * (1 + N) ^ 2 ≤ 5000 * (1 + N) ^ 3 := by
    calc
      _ ≤ 5000 * (1 + N) * (1 + N) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5000 (by omega : t + 1 ≤ 1 + N))
      _ = _ := by ring
  change 20 * (1 + N) ^ 2 + (5000 * (t + 1) * (1 + N) ^ 2 + 1) +
      20 * (1 + a) ^ 2 +
      (PaidMachinTerm.budget power odd +
        (PaidFractionMultiplicationAdditionHandoff.handoffBudget
          (RedundantGridTable.encode acc).reverse (RedundantGridTable.encode item).reverse +
          PaidFractionAdditionFullPipeline.budgetOfFractions acc item + 1) + 1) + 1 ≤ _
  change PaidFractionAdditionFullPipeline.budgetOfFractions acc item ≤ _ at hfull
  dsimp only [budgetCoefficient]
  nlinarith only [hterm', hh, hfull, h2, h3, ht2, hpow, htake,
    Nat.one_le_pow 3 (1 + N) (by omega)]

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMachinAccumulateFrontend
