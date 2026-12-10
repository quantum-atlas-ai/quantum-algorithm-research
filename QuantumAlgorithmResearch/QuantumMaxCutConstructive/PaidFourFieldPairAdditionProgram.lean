import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairRouting
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPairAdditionCore
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! One finite-program shell for the routed four-field pair additions.

The shell gives the route and the two paid PairAdd calls a shared finite slot
space and a product Local.  Its execution theorem composes the checked frame
bridges and both nested calls; the raw parser remains outside this ABI.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairAdditionProgram
open PaidFourFieldPairRouting PaidPairAdditionCore

inductive Slot where
  | route (k : PaidFourFieldPairRouting.Slot)
  | leftWork (k : PaidPairAdditionCore.Slot)
  | rightWork (k : PaidPairAdditionCore.Slot)
  deriving DecidableEq, Fintype

inductive Label where
  | route (l : PaidFourFieldPairRouting.Label)
  | routeDone
  | leftAdd (l : PaidPairAdditionCore.Label)
  | afterLeft
  | rightAdd (l : PaidPairAdditionCore.Label)
  | done
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.route (.emit 0 .count)⟩

abbrev Local := Symbol × PaidPairAdditionCore.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def state (args : Fin 4 → Bits) (left right leftOut rightOut : Bits) : Slot → Bits
  | .route k => PaidFourFieldPairRouting.state args left right k
  | .leftWork .output => leftOut
  | .rightWork .output => rightOut
  | .leftWork _ | .rightWork _ => []

def routeCode (k : PaidFourFieldPairRouting.Slot) : Slot := .route k
def leftCode : PaidPairAdditionCore.Slot → Slot
  | .raw => .route .left
  | k => .leftWork k
def rightCode : PaidPairAdditionCore.Slot → Slot
  | .raw => .route .right
  | k => .rightWork k

def getRoute (v : Local) : Symbol := v.1
def putRoute (v : Local) (x : Symbol) : Local := (x, v.2)
def getPair (v : Local) : PaidPairAdditionCore.Local := v.2
def putPair (v : Local) (x : PaidPairAdditionCore.Local) : Local := (v.1, x)

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .route l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt routeCode Label.route .routeDone
      getRoute putRoute (PaidFourFieldPairRouting.program l)
  | .routeDone => .goto (fun _ => .leftAdd (.run (.start 0)))
  | .leftAdd l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt leftCode Label.leftAdd .afterLeft
      getPair putPair (PaidPairAdditionCore.program l)
  | .afterLeft => .goto (fun _ => .rightAdd (.run (.start 0)))
  | .rightAdd l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt rightCode Label.rightAdd .done
      getPair putPair (PaidPairAdditionCore.program l)
  | .done => .load (fun _ => default) .halt

private theorem routeCode_inj : Function.Injective routeCode := by
  intro x y h
  exact Slot.route.inj h

private theorem leftCode_inj : Function.Injective leftCode := by
  intro x y h
  cases x <;> cases y <;> simp_all [leftCode]

private theorem rightCode_inj : Function.Injective rightCode := by
  intro x y h
  cases x <;> cases y <;> simp_all [rightCode]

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

private theorem liftRoute (v : Local) (S T : Slot → Bits)
    (s t : PaidFourFieldPairRouting.Slot → Bits) (last : Symbol) (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFourFieldPairRouting.program
      ⟨some (.emit 0 .count), getRoute v, s⟩ ⟨none, last, t⟩ budget)
    (hS : ∀ k, S (routeCode k) = s k)
    (hT : ∀ k, T (routeCode k) = t k)
    (ho : ∀ j, (∀ k, routeCode k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.route (.emit 0 .count)), v, S⟩
      ⟨some .routeDone, putRoute v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution routeCode Label.route .routeDone
    getRoute putRoute (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame routeCode S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at routeCode S data routeCode_inj k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update routeCode S data routeCode_inj k b)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    PaidFourFieldPairRouting.program program (fun _ => rfl) v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same routeCode S s routeCode_inj hS
  have hf := frame_eq routeCode routeCode_inj S T t hT ho
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hi, hf, getRoute, putRoute] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hi, getRoute, putRoute]
      using hnc.trans_le hc

private theorem liftLeft (v : Local) (S T : Slot → Bits)
    (s t : PaidPairAdditionCore.Slot → Bits) (last : PaidPairAdditionCore.Local)
    (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPairAdditionCore.program
      ⟨some (.run (.start 0)), getPair v, s⟩ ⟨none, last, t⟩ budget)
    (hS : ∀ k, S (leftCode k) = s k)
    (hT : ∀ k, T (leftCode k) = t k)
    (ho : ∀ j, (∀ k, leftCode k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.leftAdd (.run (.start 0))), v, S⟩
      ⟨some .afterLeft, putPair v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution leftCode Label.leftAdd .afterLeft
    getPair putPair (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame leftCode S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at leftCode S data leftCode_inj k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update leftCode S data leftCode_inj k b)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    PaidPairAdditionCore.program program (fun _ => rfl) v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same leftCode S s leftCode_inj hS
  have hf := frame_eq leftCode leftCode_inj S T t hT ho
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hi, hf, getPair, putPair] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hi, getPair, putPair]
      using hnc.trans_le hc

private theorem liftRight (v : Local) (S T : Slot → Bits)
    (s t : PaidPairAdditionCore.Slot → Bits) (last : PaidPairAdditionCore.Local)
    (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPairAdditionCore.program
      ⟨some (.run (.start 0)), getPair v, s⟩ ⟨none, last, t⟩ budget)
    (hS : ∀ k, S (rightCode k) = s k)
    (hT : ∀ k, T (rightCode k) = t k)
    (ho : ∀ j, (∀ k, rightCode k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (.rightAdd (.run (.start 0))), v, S⟩
      ⟨some .done, putPair v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution rightCode Label.rightAdd .done
    getPair putPair (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame rightCode S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at rightCode S data rightCode_inj k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update rightCode S data rightCode_inj k b)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    PaidPairAdditionCore.program program (fun _ => rfl) v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same rightCode S s rightCode_inj hS
  have hf := frame_eq rightCode rightCode_inj S T t hT ho
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hi, hf, getPair, putPair] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hi, getPair, putPair]
      using hnc.trans_le hc

private theorem route_done_step (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .routeDone, v, S⟩
      ⟨some (.leftAdd (.run (.start 0))), v, S⟩ 1 := ⟨1, rfl, le_rfl⟩

private theorem after_left_step (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .afterLeft, v, S⟩
      ⟨some (.rightAdd (.run (.start 0))), v, S⟩ 1 := ⟨1, rfl, le_rfl⟩

private theorem done_step (S : Slot → Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some .done, v, S⟩
      ⟨none, default, S⟩ 1 := ⟨1, rfl, le_rfl⟩

set_option maxHeartbeats 5000000 in
theorem source_exec (a b c d : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.route (.emit 0 .count)), default,
        state (operands a.bits b.bits c.bits d.bits) [] [] [] []⟩
      ⟨none, default,
        state (operands [] [] [] []) [] []
          (natBits (a + c)).reverse (natBits (b + d)).reverse⟩
      (1000000 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2) := by
  let args0 := operands a.bits b.bits c.bits d.bits
  let argsE := operands [] [] [] []
  let li := (PaidFourFieldPairRouting.output a b c d).1
  let ri := (PaidFourFieldPairRouting.output a b c d).2
  let lo := (natBits (a + c)).reverse
  let ro := (natBits (b + d)).reverse
  let rs := PaidFourFieldPairRouting.state args0 [] []
  let rt := PaidFourFieldPairRouting.state argsE li ri
  let S0 := state args0 [] [] [] []
  let T0 := state argsE li ri [] []
  have eraw := PaidFourFieldPairRouting.source_exec a b c d
  have er := liftRoute (default, default) S0 T0 rs rt none
    (100000 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2) eraw
    (by intro k; cases k <;> rfl)
    (by intro k; cases k <;> rfl)
    (by
      intro j hj
      cases j with
      | route k => exact (hj k rfl).elim
      | leftWork k => cases k <;> rfl
      | rightWork k => cases k <;> rfl)
  have er' := er.trans (route_done_step T0 (none, default))
  let SL := state argsE li ri [] []
  let TL := state argsE [] ri lo []
  have elraw := PaidPairAdditionCore.source_exec a c
  have elraw' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPairAdditionCore.program
      ⟨some (.run (.start 0)), default,
        PaidPairAdditionCore.state li [] [] [] [] [] [] [] []⟩
      ⟨none, default,
        PaidPairAdditionCore.state [] [] [] [] [] [] [] [] lo⟩
      (10000 * (1 + li.length) ^ 2 + 1) := by
    have he : (TM2.init PaidPairAdditionCore.Slot.raw
        (natBits a ++ natBits c).reverse : PaidPairAdditionCore.Config) =
        ⟨some (.run (.start 0)), default,
          PaidPairAdditionCore.state (natBits a ++ natBits c).reverse
            [] [] [] [] [] [] [] []⟩ := by
      change (⟨some (.run (.start 0)), default,
        Function.update (fun _ => []) PaidPairAdditionCore.Slot.raw
          (natBits a ++ natBits c).reverse⟩ : PaidPairAdditionCore.Config) = _
      congr 1
      funext j
      cases j <;> simp [PaidPairAdditionCore.state]
    rw [he] at elraw
    simpa [li, lo, PaidFourFieldPairRouting.output, List.length_append, Nat.add_comm] using elraw
  have el := liftLeft (none, default) SL TL
    (PaidPairAdditionCore.state li [] [] [] [] [] [] [] [])
    (PaidPairAdditionCore.state [] [] [] [] [] [] [] [] lo) default
    (10000 * (1 + li.length) ^ 2 + 1) elraw'
    (by intro k; cases k <;> rfl)
    (by intro k; cases k <;> rfl)
    (by
      intro j hj
      cases j with
      | route k =>
        cases k with
        | arg i => simp [state, SL, TL, PaidFourFieldPairRouting.state]
        | temp => simp [state, SL, TL, PaidFourFieldPairRouting.state]
        | left => exact (hj .raw rfl).elim
        | right => simp [state, SL, TL, PaidFourFieldPairRouting.state]
      | leftWork k =>
        cases k with
        | raw => simp [state, SL, TL]
        | reader => exact (hj .reader rfl).elim
        | markers => exact (hj .markers rfl).elim
        | payload => exact (hj .payload rfl).elim
        | first => exact (hj .first rfl).elim
        | second => exact (hj .second rfl).elim
        | result => exact (hj .result rfl).elim
        | temp => exact (hj .temp rfl).elim
        | output => exact (hj .output rfl).elim
      | rightWork k => cases k <;> rfl)
  have el' := er'.trans el
  have el'' := el'.trans (after_left_step TL (none, default))
  let SR := state argsE [] ri lo []
  let TR := state argsE [] [] lo ro
  have eraw2 := PaidPairAdditionCore.source_exec b d
  have eraw2' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPairAdditionCore.program
      ⟨some (.run (.start 0)), default,
        PaidPairAdditionCore.state ri [] [] [] [] [] [] [] []⟩
      ⟨none, default,
        PaidPairAdditionCore.state [] [] [] [] [] [] [] [] ro⟩
      (10000 * (1 + ri.length) ^ 2 + 1) := by
    have he : (TM2.init PaidPairAdditionCore.Slot.raw
        (natBits b ++ natBits d).reverse : PaidPairAdditionCore.Config) =
        ⟨some (.run (.start 0)), default,
          PaidPairAdditionCore.state (natBits b ++ natBits d).reverse
            [] [] [] [] [] [] [] []⟩ := by
      change (⟨some (.run (.start 0)), default,
        Function.update (fun _ => []) PaidPairAdditionCore.Slot.raw
          (natBits b ++ natBits d).reverse⟩ : PaidPairAdditionCore.Config) = _
      congr 1
      funext j
      cases j <;> simp [PaidPairAdditionCore.state]
    rw [he] at eraw2
    simpa [ri, ro, PaidFourFieldPairRouting.output, List.length_append, Nat.add_comm] using eraw2
  have er2 := liftRight (none, default) SR TR
    (PaidPairAdditionCore.state ri [] [] [] [] [] [] [] [])
    (PaidPairAdditionCore.state [] [] [] [] [] [] [] [] ro) default
    (10000 * (1 + ri.length) ^ 2 + 1) eraw2'
    (by intro k; cases k <;> rfl)
    (by intro k; cases k <;> rfl)
    (by
      intro j hj
      cases j with
      | route k =>
        cases k with
        | arg i => simp [state, SR, TR, PaidFourFieldPairRouting.state]
        | temp => simp [state, SR, TR, PaidFourFieldPairRouting.state]
        | left => simp [state, SR, TR, PaidFourFieldPairRouting.state]
        | right => exact (hj .raw rfl).elim
      | leftWork k => cases k <;> rfl
      | rightWork k =>
        cases k with
        | raw => simp [state, SR, TR]
        | reader => exact (hj .reader rfl).elim
        | markers => exact (hj .markers rfl).elim
        | payload => exact (hj .payload rfl).elim
        | first => exact (hj .first rfl).elim
        | second => exact (hj .second rfl).elim
        | result => exact (hj .result rfl).elim
        | temp => exact (hj .temp rfl).elim
        | output => exact (hj .output rfl).elim)
  have er3 := el''.trans er2
  have er4 := er3.trans (done_step TR (none, default))
  have hbudget :
      100000 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2 +
          (10000 * (1 + li.length) ^ 2 + 1) +
          (10000 * (1 + ri.length) ^ 2 + 1) + 4 ≤
        1000000 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2 := by
    have hli : li.length ≤ 3 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) := by
      simp [li, PaidFourFieldPairRouting.output, List.length_append, natBits_length]
      omega
    have hri : ri.length ≤ 3 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) := by
      simp [ri, PaidFourFieldPairRouting.output, List.length_append, natBits_length]
      omega
    have hli' : 1 + li.length ≤
        4 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) := by omega
    have hri' : 1 + ri.length ≤
        4 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) := by omega
    have hpl := Nat.pow_le_pow_left hli' 2
    have hpr := Nat.pow_le_pow_left hri' 2
    nlinarith [hpl, hpr,
      show 0 ≤ (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2 by positivity]
  apply er4.mono
  omega

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairAdditionProgram
