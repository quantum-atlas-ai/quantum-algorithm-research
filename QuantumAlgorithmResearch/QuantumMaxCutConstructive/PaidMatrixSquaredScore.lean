import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixPairInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatrixScoreBankRouting
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! A whole squared-distance program from two original matrix words.
The actual parser materializes all sixteen original fraction banks. Its output
banks are the actual coordinate inputs of the existing score machine.
The source retains those inputs and all arithmetic residue; the raw consumer
must really clear that residue before returning a sole output word.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixSquaredScore

inductive Slot where
  | parse (k : PaidMatrixPairInput.Slot)
  | score (k : PaidSquaredScore.Slot)
  deriving DecidableEq, Fintype
inductive Label where
  | parse (l : PaidMatrixPairInput.Label)
  | score (l : PaidSquaredScore.Label)
  | done
  deriving DecidableEq, Fintype
instance : Inhabited Label := ⟨.parse default⟩
abbrev Local := PaidMatrixPairInput.Local × PaidSquaredScore.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local
abbrev rawSlot : Slot := .parse PaidMatrixPairInput.rawSlot

def scoreCode (k : PaidSquaredScore.Slot) : Slot :=
  match MatrixScoreBankRouting.decode k with
  | some bank => .parse (.bank bank)
  | none => .score k

theorem parseCode_injective : Function.Injective Slot.parse := fun _ _ h => Slot.parse.inj h

theorem scoreCode_injective : Function.Injective scoreCode := by
  intro a b h
  cases ha : MatrixScoreBankRouting.decode a with
  | none =>
    cases hb : MatrixScoreBankRouting.decode b with
    | none => simpa only [scoreCode, ha, hb, Slot.score.injEq] using h
    | some bank => simp [scoreCode, ha, hb] at h
  | some ba =>
    cases hb : MatrixScoreBankRouting.decode b with
    | none => simp [scoreCode, ha, hb] at h
    | some bb =>
      have he : ba = bb := by simpa only [scoreCode, ha, hb, Slot.parse.injEq,
        PaidMatrixPairInput.Slot.bank.injEq] using h
      have hia := MatrixScoreBankRouting.decode_some ha
      have hib := MatrixScoreBankRouting.decode_some hb
      rw [← hia, ← hib, he]

abbrev outputSlot : Slot := scoreCode PaidSquaredScore.outputSlot
def getParse (v : Local) := v.1
def putParse (v : Local) (w : PaidMatrixPairInput.Local) : Local := (w, v.2)
def getScore (v : Local) := v.2
def putScore (v : Local) (w : PaidSquaredScore.Local) : Local := (v.1, w)
def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .parse l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt Slot.parse Label.parse (.score default)
      getParse putParse (PaidMatrixPairInput.program l)
  | .score l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt scoreCode Label.score .done
      getScore putScore (PaidSquaredScore.program l)
  | .done => .load (fun _ => default) .halt

def initial (A B : MatrixCodec.Matrix) : Config :=
  TM2.init rawSlot (MatrixCodec.pairInput A B).reverse

noncomputable def afterParse (A B : MatrixCodec.Matrix) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame Slot.parse (initial A B).stk (PaidMatrixPairInput.finalState A B)

noncomputable def finalState (A B : MatrixCodec.Matrix) : Slot → Bits :=
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame scoreCode (afterParse A B) (PaidSquaredScore.finalState A B)

def budget (A B : MatrixCodec.Matrix) : ℕ :=
  PaidMatrixPairInput.budget A B + PaidSquaredScore.budget A B + 1

private theorem lift {K Λ σ : Type} [DecidableEq K]
    (code : K → Slot) (hinj : Function.Injective code)
    (labels : Λ → Label) (ret : Label)
    (get : Local → σ) (put : Local → σ → Local)
    (hg : ∀ v w, get (put v w) = w) (hp : ∀ v w z, put (put v w) z = put v z)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ)
    (allowance : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ allowance)
    (hS : ∀ k, S (code k) = s k) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S t⟩ allowance := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hR, hC⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S) (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k bit => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k bit)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some,
      Option.map_none, Option.getD_none, hs, hi] using hR
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hC.trans_le hc

theorem parse_call (A B : MatrixCodec.Matrix) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial A B)
      ⟨some (.score default), default, afterParse A B⟩ (PaidMatrixPairInput.budget A B) := by
  have h := lift Slot.parse parseCode_injective Label.parse (.score default) getParse putParse
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidMatrixPairInput.program (fun _ => rfl) default (initial A B).stk
    (PaidMatrixPairInput.initial A B).stk (PaidMatrixPairInput.finalState A B) default default _
    (PaidMatrixPairInput.source_exec A B) (by
      intro k
      cases k <;> simp [initial, PaidMatrixPairInput.initial, TM2.init, rawSlot,
        PaidMatrixPairInput.rawSlot, PaidMatrixPairInput.input])
  have hlabel : (default : Label) = .parse default := rfl
  have hput : putParse (default : Local) default = default := rfl
  simpa only [initial, TM2.init, rawSlot, afterParse, hlabel, hput] using h

theorem score_input (A B : MatrixCodec.Matrix) (k : PaidSquaredScore.Slot) :
    afterParse A B (scoreCode k) = (PaidSquaredScore.initial A B).stk k := by
  cases hd : MatrixScoreBankRouting.decode k with
  | some bank =>
    have hk := MatrixScoreBankRouting.decode_some hd
    subst k
    rw [scoreCode, hd]
    rw [afterParse, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at Slot.parse (initial A B).stk
      (PaidMatrixPairInput.finalState A B) parseCode_injective (.bank bank)]
    exact (MatrixScoreBankRouting.initial_bank A B bank).symm
  | none =>
    rw [scoreCode, hd]
    rw [afterParse, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator.frame_outside Slot.parse (initial A B).stk
      (PaidMatrixPairInput.finalState A B) (.score k) (by intro x h; cases h)]
    rw [MatrixScoreBankRouting.initial_outside A B k hd]
    rfl

theorem score_call (A B : MatrixCodec.Matrix) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.score default), default, afterParse A B⟩
      ⟨some .done, default, finalState A B⟩ (PaidSquaredScore.budget A B) := by
  have h := lift scoreCode scoreCode_injective Label.score .done getScore putScore
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidSquaredScore.program (fun _ => rfl) default (afterParse A B)
    (PaidSquaredScore.initial A B).stk (PaidSquaredScore.finalState A B) default default _
    (PaidSquaredScore.source_exec A B) (score_input A B)
  have hput : putScore (default : Local) default = default := rfl
  simpa only [hput, finalState] using h

theorem source_exec (A B : MatrixCodec.Matrix) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (initial A B) ⟨none, default, finalState A B⟩ (budget A B) := by
  have done : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, default, finalState A B⟩
      ⟨none, default, finalState A B⟩ 1 := ⟨1, rfl, le_rfl⟩
  exact ((parse_call A B).trans (score_call A B)).trans done

theorem output (A B : MatrixCodec.Matrix) : finalState A B outputSlot =
    (RedundantGridTable.encode (RedundantPellSelection.squared A B)).reverse := by
  rw [finalState, outputSlot, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at scoreCode (afterParse A B)
    (PaidSquaredScore.finalState A B) scoreCode_injective PaidSquaredScore.outputSlot]
  exact PaidSquaredScore.output A B

theorem input_preserved (A B : MatrixCodec.Matrix) (bank : MatrixCodec.Bank) :
    finalState A B (scoreCode (MatrixScoreBankRouting.inputSlot bank)) =
      (RedundantGridTable.encode (MatrixCodec.bankValue A B bank)).reverse := by
  rw [finalState, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at scoreCode (afterParse A B)
    (PaidSquaredScore.finalState A B) scoreCode_injective (MatrixScoreBankRouting.inputSlot bank)]
  exact MatrixScoreBankRouting.preserved_bank A B bank

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixSquaredScore
