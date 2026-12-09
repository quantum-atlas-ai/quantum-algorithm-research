import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFractionSubtraction
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidEntryFromDifferences
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Produce an entry distance from four original fraction tapes.

Both coordinate differences are computed by the actual subtraction program.
Their physical outputs are the two square sources of the entry producer.
All original inputs and subtraction residuals are retained in disjoint frames.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidEntryFromCoordinates

inductive Slot where
  | subtraction (bank : Bool) (k : PaidFractionSubtraction.Slot)
  | entry (k : PaidEntryFromDifferences.Slot)
  deriving DecidableEq, Fintype
inductive Label where
  | subtraction (bank : Bool) (l : PaidFractionSubtraction.Label)
  | entry (l : PaidEntryFromDifferences.Label)
  | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.subtraction false default⟩
abbrev Local := (Bool → PaidFractionSubtraction.Local) × PaidEntryFromDifferences.Local
instance : Inhabited Local :=
  ⟨((fun _ => (default : PaidFractionSubtraction.Local)),
    (default : PaidEntryFromDifferences.Local))⟩
instance : Fintype Local := by
  letI : Fintype PaidFractionSubtraction.Local := inferInstance
  letI : Fintype PaidEntryFromDifferences.Local := inferInstance
  exact inferInstanceAs (Fintype ((Bool → PaidFractionSubtraction.Local) ×
    PaidEntryFromDifferences.Local))
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def subtractionCode (bank : Bool) : PaidFractionSubtraction.Slot → Slot := .subtraction bank
def entryCode : PaidEntryFromDifferences.Slot → Slot
  | .square bank (.inr 0) => .subtraction bank PaidFractionSubtraction.outputSlot
  | k => .entry k
def afterSubtraction (bank : Bool) : Label :=
  if bank then .entry default else .subtraction true default
def getSubtraction (bank : Bool) (v : Local) := v.1 bank
def putSubtraction (bank : Bool) (v : Local) (w : PaidFractionSubtraction.Local) : Local :=
  (Function.update v.1 bank w, v.2)
def getEntry (v : Local) := v.2
def putEntry (v : Local) (w : PaidEntryFromDifferences.Local) : Local := (v.1, w)

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .subtraction bank l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (subtractionCode bank) (Label.subtraction bank)
      (afterSubtraction bank) (getSubtraction bank) (putSubtraction bank)
      (PaidFractionSubtraction.program l)
  | .entry l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt entryCode Label.entry .done
      getEntry putEntry (PaidEntryFromDifferences.program l)
  | .done => .load (fun _ => default) .halt

def state (sub : Bool → PaidFractionSubtraction.Slot → Bits)
    (entry : PaidEntryFromDifferences.Slot → Bits) : Slot → Bits
  | .subtraction bank k => sub bank k
  | .entry k => entry k
def inputs (a b c d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (bank : Bool) :
    PaidFractionSubtraction.Slot → Bits :=
  (PaidFractionSubtraction.initial (if bank then c else a) (if bank then d else b)).stk
def subFinal (a b c d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (bank : Bool) :
    PaidFractionSubtraction.Slot → Bits :=
  PaidFractionSubtraction.finalState (if bank then c else a) (if bank then d else b)
def entryRest (data : PaidEntryFromDifferences.Slot → Bits) :
    PaidEntryFromDifferences.Slot → Bits
  | .square _ (.inr 0) => []
  | k => data k
def initial (a b c d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Config :=
  ⟨some default, default, state (inputs a b c d) (fun _ => [])⟩
def finalState (a b c d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : Slot → Bits :=
  state (subFinal a b c d) (entryRest (PaidEntryFromDifferences.finalState
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub a b) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub c d)))
def budget (a b c d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) : ℕ :=
  PaidFractionSubtraction.budget a b + PaidFractionSubtraction.budget c d +
    PaidEntryFromDifferences.budget (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub a b) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub c d) + 1

private theorem frame_eq {K : Type} [DecidableEq K] (code : K → Slot)
    (hinj : Function.Injective code) (S T : Slot → Bits) (data : K → Bits)
    (hi : ∀ k, T (code k) = data k)
    (ho : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S data = T := by
  classical
  funext j
  by_cases h : ∃ k, code k = j
  · obtain ⟨k, rfl⟩ := h
    rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k, hi]
  · rw [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside code S data j (by simpa using h)]
    exact (ho j (by simpa using h)).symm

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


private theorem subtractionCode_inj (bank : Bool) : Function.Injective (subtractionCode bank) := by
  intro a b h
  exact Slot.subtraction.inj h |>.2

private theorem entryCode_inj : Function.Injective entryCode := by
  intro a b h
  cases a with
  | square i a =>
    cases a with
    | inl a =>
      cases b with
      | square j b => cases b with
        | inl b => simpa [entryCode] using h
        | inr b => fin_cases b <;> simp [entryCode] at h
      | addition _ | temp _ => simp [entryCode] at h
    | inr a =>
      fin_cases a <;> cases b with
      | square j b => cases b with
        | inl b => simp [entryCode] at h
        | inr b => fin_cases b <;> simp_all [entryCode]
      | addition _ | temp _ => simp [entryCode] at h
  | addition a =>
    cases b with
    | square j b => cases b with
      | inl b => simp [entryCode] at h
      | inr b => fin_cases b <;> simp [entryCode] at h
    | addition b => simpa [entryCode] using h
    | temp _ => simp [entryCode] at h
  | temp a =>
    cases b with
    | square j b => cases b with
      | inl b => simp [entryCode] at h
      | inr b => fin_cases b <;> simp [entryCode] at h
    | addition _ => simp [entryCode] at h
    | temp b => simpa [entryCode] using h

private theorem putSubtraction_get (bank : Bool) (v : Local) :
    putSubtraction bank v (getSubtraction bank v) = v := by
  simp [putSubtraction, getSubtraction]
private theorem putSubtraction_default (bank : Bool) :
    putSubtraction bank default default = default := by
  change (Function.update (fun _ => (default : PaidFractionSubtraction.Local)) bank default,
    (default : PaidEntryFromDifferences.Local)) = ((fun _ => default), default)
  congr 1
  funext k
  simp [Function.update]

theorem source_exec (a b c d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial a b c d)
      ⟨none, default, finalState a b c d⟩ (budget a b c d) := by
  let x := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub a b
  let y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub c d
  let S0 := state (inputs a b c d) (fun _ => [])
  let S1 := state (fun bank => if bank then inputs a b c d true else subFinal a b c d false)
    (fun _ => [])
  let S2 := state (subFinal a b c d) (fun _ => [])
  let S3 := finalState a b c d
  have ex := lift (subtractionCode false) (subtractionCode_inj false) (Label.subtraction false)
    (afterSubtraction false) (getSubtraction false) (putSubtraction false)
    (by intros; simp [getSubtraction, putSubtraction])
    (by intros; simp [putSubtraction]) (putSubtraction_get false)
    PaidFractionSubtraction.program (fun _ => rfl) default S0 S1
    (PaidFractionSubtraction.initial a b).stk (PaidFractionSubtraction.finalState a b)
    default default _ (PaidFractionSubtraction.source_exec a b)
    (by intro k; rfl) (by intro k; rfl)
    (by
      intro j hj
      cases j with
      | subtraction bank k =>
        cases bank
        · exact (hj k rfl).elim
        · rfl
      | entry _ => rfl)
  have ey := lift (subtractionCode true) (subtractionCode_inj true) (Label.subtraction true)
    (afterSubtraction true) (getSubtraction true) (putSubtraction true)
    (by intros; simp [getSubtraction, putSubtraction])
    (by intros; simp [putSubtraction]) (putSubtraction_get true)
    PaidFractionSubtraction.program (fun _ => rfl) default S1 S2
    (PaidFractionSubtraction.initial c d).stk (PaidFractionSubtraction.finalState c d)
    default default _ (PaidFractionSubtraction.source_exec c d)
    (by intro k; rfl) (by intro k; rfl)
    (by
      intro j hj
      cases j with
      | subtraction bank k =>
        cases bank
        · rfl
        · exact (hj k rfl).elim
      | entry _ => rfl)
  have ex' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.subtraction false default), default, S0⟩
      ⟨some (.subtraction true default), default, S1⟩ (PaidFractionSubtraction.budget a b) := by
    simpa only [afterSubtraction, Bool.false_eq_true, if_false, putSubtraction_default] using ex
  have ey' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.subtraction true default), default, S1⟩
      ⟨some (.entry default), default, S2⟩ (PaidFractionSubtraction.budget c d) := by
    simpa only [afterSubtraction, if_true, putSubtraction_default] using ey
  have eEntry := lift entryCode entryCode_inj Label.entry .done
    getEntry putEntry (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidEntryFromDifferences.program (fun _ => rfl) default S2 S3
    (PaidEntryFromDifferences.initial x y).stk (PaidEntryFromDifferences.finalState x y)
    default default _ (PaidEntryFromDifferences.source_exec x y)
    (by
      intro k
      cases k with
      | square bank k =>
        cases k with
        | inl k =>
          cases bank <;> simp [S2, state, entryCode, PaidEntryFromDifferences.initial,
            PaidEntryFromDifferences.state, PaidEntryFromDifferences.inputs,
            PaidFractionSquare.initial, PaidFractionSquare.state, PaidFractionSquare.childInput]
        | inr k =>
          fin_cases k <;> cases bank <;>
            simp [S2, state, entryCode, subFinal, PaidFractionSubtraction.output,
              PaidEntryFromDifferences.initial, PaidEntryFromDifferences.state,
              PaidEntryFromDifferences.inputs, PaidFractionSquare.initial,
              PaidFractionSquare.state, x, y]
      | addition _ | temp _ => rfl)
    (by
      intro k
      cases k with
      | square bank k =>
        cases k with
        | inl k => rfl
        | inr k =>
          fin_cases k <;> cases bank <;>
            simp [S3, finalState, state, entryCode, entryRest, subFinal,
              PaidFractionSubtraction.output, PaidEntryFromDifferences.finalState,
              PaidEntryFromDifferences.state, PaidEntryFromDifferences.squaresCleared,
              PaidEntryFromDifferences.squaresFinal, PaidEntryFromDifferences.squareOutput,
              PaidFractionSquare.finalState, PaidFractionSquare.state, x, y]
      | addition _ | temp _ => rfl)
    (by
      intro j hj
      cases j with
      | subtraction _ _ => rfl
      | entry k =>
        cases k with
        | square bank k =>
          cases k with
          | inl k => exact (hj (.square bank (.inl k)) rfl).elim
          | inr k =>
            fin_cases k
            · rfl
            · exact (hj (.square bank (.inr 1)) rfl).elim
            · exact (hj (.square bank (.inr 2)) rfl).elim
        | addition k => exact (hj (.addition k) rfl).elim
        | temp bank => exact (hj (.temp bank) rfl).elim)
  have done : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, S3⟩
      ⟨none, default, S3⟩ 1 := ⟨1, rfl, le_rfl⟩
  have hlabel : (default : Label) = .subtraction false default := rfl
  simpa only [initial, budget, S0, S3, x, y, putEntry, hlabel] using
    ((ex'.trans ey').trans eEntry).trans done

theorem output (a b c d : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    finalState a b c d (.entry (.addition (.emit .output))) =
      (RedundantGridTable.encode (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub a b) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub a b))
        (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub c d) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub c d)))).reverse :=
  PaidEntryFromDifferences.output _ _

def inputBudget (b c : ℕ) : ℕ :=
  2 * PaidFractionSubtraction.inputBudget b c +
    PaidEntryFromDifferences.inputBudget (b + c + 2) + 1

theorem budget_bound {b c : ℕ} {a₁ a₂ b₁ b₂ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac}
    (ha₁ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b a₁) (ha₂ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound b a₂)
    (hb₁ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c b₁) (hb₂ : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Bound c b₂) :
    budget a₁ b₁ a₂ b₂ ≤ inputBudget b c := by
  have h₁ := PaidFractionSubtraction.budget_bound ha₁ hb₁
  have h₂ := PaidFractionSubtraction.budget_bound ha₂ hb₂
  have he := PaidEntryFromDifferences.budget_bound
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound ha₁ hb₁) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound ha₂ hb₂)
  dsimp only [budget, inputBudget]
  omega

theorem entry_source_exec {b c : ℕ} {A B : RedundantPellSelection.Qubit}
    (hA : RedundantPellSelection.MatrixBound b A)
    (hB : RedundantPellSelection.MatrixBound c B) (i j : Fin 2) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (initial (A i j).1 (B i j).1 (A i j).2 (B i j).2)
      ⟨none, default, finalState (A i j).1 (B i j).1 (A i j).2 (B i j).2⟩
      (inputBudget b c) :=
  (source_exec _ _ _ _).mono (budget_bound (hA i j).1 (hA i j).2 (hB i j).1 (hB i j).2)

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidEntryFromCoordinates
