import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairRouting
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.WordValidator

/-! Paid canonical four-field input front end for the physical route.

The wrapper consumes four consecutive `natBits` fields, drains each parser
output, and passes the four value stacks directly to the already checked
`PaidFourFieldPairRouting` program.  It stops at the two Pair-input ABI; the
two Pair additions are deliberately left to the next consumer.
-/

set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairRoutingFrontend
open PaidFourFieldPairRouting

inductive Slot where
  | raw | reader | markers | payload | encoded | temp
  | arg (i : Fin 4)
  | route (k : PaidFourFieldPairRouting.Slot)
  deriving DecidableEq, Fintype

inductive Label where
  | start (l : Fin 1)
  | read (i : Fin 4) (l : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Label)
  | drain (i : Fin 4) (l : Fin 1)
  | route (l : PaidFourFieldPairRouting.Label)
  | done
  deriving DecidableEq, Fintype

instance : Inhabited Label := ⟨.start 0⟩
abbrev Local := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local × PaidFourFieldPairRouting.Local
abbrev Config := TM2.Cfg (fun _ : Slot => Bool) Label Local

def operands (a b c d : Bits) : Fin 4 → Bits
  | 0 => a | 1 => b | 2 => c | _ => d

def input (a b c d : ℕ) : Bits :=
  natBits a ++ (natBits b ++ (natBits c ++ natBits d))

def state (raw reader encoded temp : Bits) (args : Fin 4 → Bits)
    (left right : Bits) : Slot → Bits
  | .raw => raw | .reader => reader | .markers => [] | .payload => []
  | .encoded => encoded | .temp => temp | .arg i => args i
  | .route k => PaidFourFieldPairRouting.state (fun _ => []) left right k

def readLast (n : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local :=
  ((true, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.CheckedNat.lastField n.bits none), none)
def getRead (v : Local) := v.1
def putRead (v : Local) (x : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Local) : Local := (x, v.2)
def getRoute (v : Local) := v.2
def putRoute (v : Local) (x : PaidFourFieldPairRouting.Local) : Local := (v.1, x)
def getIO (v : Local) : Symbol := v.1.2
def putIO (v : Local) (x : Symbol) : Local := ((v.1.1, x), v.2)

def startCode : Fin 2 → Slot
  | 0 => .raw | _ => .reader

def argCode (i : Fin 4) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.Slot → Slot
  | .reader => .reader | .markers => .markers | .payload => .payload
  | .value => .arg i | .temporary => .temp | .output => .encoded

def drainCode (_i : Fin 4) : Fin 1 → Slot := fun _ => .encoded
def routeCode : PaidFourFieldPairRouting.Slot → Slot
  | .arg i => .arg i
  | k => .route k

def afterRead (i : Fin 4) : Label := .drain i 0
def afterDrain (i : Fin 4) : Label :=
  if h : i.val + 1 < 4 then .read ⟨i.val + 1, h⟩ (.read .unary)
  else .route (.emit 0 .count)

def program : Label → TM2.Stmt (fun _ : Slot => Bool) Label Local
  | .start l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt startCode Label.start (.read 0 (.read .unary))
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram l)
  | .read i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (argCode i) (Label.read i) (afterRead i)
      getRead putRead (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program l)
  | .drain i l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt (drainCode i) (Label.drain i) (afterDrain i)
      getIO putIO (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram l)
  | .route l => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt routeCode Label.route .done
      getRoute putRoute (PaidFourFieldPairRouting.program l)
  | .done => .load (fun _ => default) .halt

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
    (hg : ∀ v x, get (put v x) = x) (hp : ∀ v x y, put (put v x) y = put v y)
    (hs : ∀ v, put v (get v) = v)
    (M : Λ → TM2.Stmt (fun _ : K => Bool) Λ σ)
    (hcode : ∀ l, program (labels l) = Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.stmt code labels ret get put (M l))
    (v : Local) (S T : Slot → Bits) (s t : K → Bits) (l : Λ) (last : σ)
    (budget : ℕ)
    (e : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution M ⟨some l, get v, s⟩ ⟨none, last, t⟩ budget)
    (hS : ∀ k, S (code k) = s k) (hT : ∀ k, T (code k) = t k)
    (hout : ∀ j, (∀ k, code k ≠ j) → T j = S j) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program ⟨some (labels l), v, S⟩
      ⟨some ret, put v last, T⟩ budget := by
  obtain ⟨ticks, hr, hc⟩ := e
  obtain ⟨hn, hnc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.execution code labels ret get put
    (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame code S)
    (fun data k => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_at code S data hinj k)
    (fun data k b => Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_update code S data hinj k b)
    hg hp M program hcode v ticks _ _ hr
  have hi := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.frame_same code S s hinj hS
  have hf := frame_eq code hinj S T t hT hout
  refine ⟨ticks, ?_, ?_⟩
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, Option.map_none,
      Option.getD_none, hs, hi, hf] using hn
  · simpa only [Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.StackCall.cfg, Option.map_some, Option.getD_some, hs, hi]
      using hnc.trans_le hc

private theorem startCode_inj : Function.Injective startCode := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [startCode]

private theorem argCode_inj (i : Fin 4) : Function.Injective (argCode i) := by
  intro x y h
  cases x <;> cases y <;> simp_all [argCode]

private theorem routeCode_inj : Function.Injective routeCode := by
  intro x y h
  cases x with
  | arg i =>
    cases y with
    | arg j => cases h; rfl
    | temp | left | right => cases h
  | temp | left | right =>
    cases y with
    | arg j => cases h
    | temp | left | right => cases h <;> rfl

private theorem start_call (bits : Bits) (v : Local) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.start 0), v, state bits.reverse [] [] [] (operands [] [] [] []) [] []⟩
      ⟨some (.read 0 (.read .unary)), putIO v none,
        state [] bits [] [] (operands [] [] [] []) [] []⟩
      (20 * (1 + bits.length) ^ 2) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_run bits.reverse [] (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transfer_clock bits.reverse [] (getIO v)
  simp only [List.length_reverse, List.length_nil, Nat.add_zero, List.reverse_reverse,
    List.append_nil] at hr hc
  refine lift startCode startCode_inj Label.start (.read 0 (.read .unary))
    getIO putIO (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.transferProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨bits.length + 1, hr, hc.le.trans (by nlinarith)⟩ ?_ ?_ ?_
  · intro k; fin_cases k <;> rfl
  · intro k; fin_cases k <;> rfl
  · intro j hj
    cases j <;> first
    | rfl
    | exact (hj 0 rfl).elim
    | exact (hj 1 rfl).elim

private theorem read_call (i : Fin 4) (n : ℕ) (tail : Bits)
    (args : Fin 4 → Bits) (v : Local) (harg : args i = []) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.read i (.read .unary)), v,
        state [] (natBits n ++ tail) [] [] args [] []⟩
      ⟨some (.drain i 0), putRead v (readLast n),
        state [] tail (natBits n).reverse [] (Function.update args i n.bits) [] []⟩
      (500 * (1 + (natBits n ++ tail).length) ^ 2) := by
  obtain ⟨ticks, hr, hc⟩ := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.complete n tail [] (getRead v)
  refine lift (argCode i) (argCode_inj i) (Label.read i) (afterRead i)
    getRead putRead (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.program (fun _ => rfl) v _ _ _ _ _ _ _ ⟨ticks, hr, hc⟩ ?_ ?_ ?_
  · intro k; cases k <;> simp [argCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store, harg]
  · intro k; cases k <;> simp [argCode, state, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.NatReadEmit.store]
  · intro j hj
    cases j with
    | raw => rfl
    | reader => exact (hj .reader rfl).elim
    | markers => exact (hj .markers rfl).elim
    | payload => exact (hj .payload rfl).elim
    | encoded => exact (hj .output rfl).elim
    | temp => exact (hj .temporary rfl).elim
    | arg k =>
      by_cases hki : k = i
      · exact (hj .value (by simp [argCode, hki])).elim
      · change Function.update args i n.bits k = args k
        simp [Function.update, hki]
    | route k => rfl

private theorem drain_call (i : Fin 4) (reader : Bits) (args : Fin 4 → Bits)
    (v : Local) (n : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.drain i 0), v, state [] reader (natBits n).reverse [] args [] []⟩
      ⟨some (afterDrain i), putIO v none, state [] reader [] [] args [] []⟩
      ((natBits n).length ^ 2 + 3 * (natBits n).length + 3) := by
  have hr := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_run (natBits n).reverse (getIO v)
  have hc := Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drain_clock (natBits n).reverse (getIO v)
  have hr' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram ((natBits n).length + 1)
      ⟨some 0, getIO v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack ((natBits n).reverse)⟩ =
      some ⟨none, none, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack []⟩ := by
    simpa only [List.length_reverse] using hr
  have hc' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram ((natBits n).length + 1)
      ⟨some 0, getIO v, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.singleStack ((natBits n).reverse)⟩ =
      ((natBits n).length ^ 2 + 3 * (natBits n).length + 3) := by
    simpa only [List.length_reverse] using hc
  refine lift (drainCode i) (fun _ _ _ => Subsingleton.elim _ _)
    (Label.drain i) (afterDrain i) getIO putIO
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Normalization.drainProgram (fun _ => rfl) v _ _ _ _ _ _ _
    ⟨(natBits n).length + 1, hr', hc'.le⟩ ?_ ?_ ?_
  · intro k; fin_cases k; rfl
  · intro k; fin_cases k; rfl
  · intro j hj
    cases j <;> first
    | rfl
    | exact (hj 0 rfl).elim

private theorem route_call (a b c d : ℕ) (v : Local) (hv : getRoute v = default)
    (args : Fin 4 → Bits) (hargs : args = operands a.bits b.bits c.bits d.bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some (.route (.emit 0 .count)), v, state [] [] [] [] args [] []⟩
      ⟨some .done, putRoute v none,
        state [] [] [] [] (fun _ => [])
          (PaidFourFieldPairRouting.output a b c d).1
          (PaidFourFieldPairRouting.output a b c d).2⟩
      (100000 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2) := by
  subst args
  have e := PaidFourFieldPairRouting.source_exec a b c d
  have hop (x y z w : Bits) : operands x y z w =
      PaidFourFieldPairRouting.operands x y z w := by
    funext i
    fin_cases i <;> rfl
  have e' : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidFourFieldPairRouting.program
      ⟨some (.emit 0 .count), getRoute v,
        PaidFourFieldPairRouting.state (operands a.bits b.bits c.bits d.bits) [] []⟩
      ⟨none, none,
        PaidFourFieldPairRouting.state (operands [] [] [] [])
          (PaidFourFieldPairRouting.output a b c d).1
          (PaidFourFieldPairRouting.output a b c d).2⟩
      (100000 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2) := by
    simpa [hv, hop, state, PaidFourFieldPairRouting.state] using e
  refine lift routeCode routeCode_inj Label.route .done getRoute putRoute
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    PaidFourFieldPairRouting.program (fun _ => rfl) v _ _ _ _ _ _ _ e' ?_ ?_ ?_
  · intro k
    cases k with
    | arg i => fin_cases i <;> rfl
    | temp | left | right => simp [state, routeCode, PaidFourFieldPairRouting.state]
  · intro k
    cases k with
    | arg i => fin_cases i <;> rfl
    | temp | left | right => simp [state, routeCode, PaidFourFieldPairRouting.state]
  · intro j hj
    cases j with
    | raw | reader | markers | payload | encoded | temp => rfl
    | arg i => exact (hj (.arg i) rfl).elim
    | route k =>
      cases k with
      | arg i => rfl
      | temp => exact (hj .temp rfl).elim
      | left => exact (hj .left rfl).elim
      | right => exact (hj .right rfl).elim

theorem source_exec (a b c d : ℕ) :
    ∃ budget, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      (TM2.init Slot.raw (input a b c d).reverse)
      ⟨none, default,
        state [] [] [] [] (fun _ => [])
          (PaidFourFieldPairRouting.output a b c d).1
          (PaidFourFieldPairRouting.output a b c d).2⟩
      budget := by
  let bits := input a b c d
  let args0 : Fin 4 → Bits := operands [] [] [] []
  let args1 := Function.update args0 0 a.bits
  let args2 := Function.update args1 1 b.bits
  let args3 := Function.update args2 2 c.bits
  let args4 := Function.update args3 3 d.bits
  let v0 : Local := default
  let u0 := putIO v0 none
  let v1 := putRead u0 (readLast a)
  let u1 := putIO v1 none
  let v2 := putRead u1 (readLast b)
  let u2 := putIO v2 none
  let v3 := putRead u2 (readLast c)
  let u3 := putIO v3 none
  let v4 := putRead u3 (readLast d)
  let u4 := putIO v4 none
  have e0 := start_call bits v0
  have e1 := read_call 0 a (natBits b ++ (natBits c ++ natBits d)) args0 u0 (by rfl)
  have e2 := read_call 1 b (natBits c ++ natBits d) args1 u1 (by rfl)
  have e3 := read_call 2 c (natBits d) args2 u2 (by rfl)
  have e4 := read_call 3 d [] args3 u3 (by rfl)
  have d0 := drain_call 0 (natBits b ++ (natBits c ++ natBits d)) args1 v1 a
  have d1 := drain_call 1 (natBits c ++ natBits d) args2 v2 b
  have d2 := drain_call 2 (natBits d) args3 v3 c
  have d3 := drain_call 3 [] args4 v4 d
  simp [afterDrain, args0, args1, args2, args3, args4,
    u0, u1, u2, u3, v1, v2, v3, v4, readLast] at e1 e2 e3 e4 d0 d1 d2 d3
  have e01 := e0.trans e1
  have e02 := e01.trans d0
  have e03 := e02.trans e2
  have e04 := e03.trans d1
  have e05 := e04.trans e3
  have e06 := e05.trans d2
  have e07 := e06.trans e4
  have e08 := e07.trans d3
  have er := e08.trans (route_call a b c d u4 (by rfl) args4
    (by funext i; fin_cases i <;> rfl))
  have ed : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
      ⟨some .done, putRoute u4 none,
          state [] [] [] [] (fun _ => [])
          (PaidFourFieldPairRouting.output a b c d).1
          (PaidFourFieldPairRouting.output a b c d).2⟩
      ⟨none, default,
          state [] [] [] [] (fun _ => [])
          (PaidFourFieldPairRouting.output a b c d).1
          (PaidFourFieldPairRouting.output a b c d).2⟩ 1 :=
    ⟨1, rfl, le_rfl⟩
  have all := er.trans ed
  have hi : (TM2.init Slot.raw bits.reverse : Config) =
      ⟨some (.start 0), default,
        state bits.reverse [] [] [] args0 [] []⟩ := by
    change (⟨some (.start 0), default,
      Function.update (fun _ => []) Slot.raw bits.reverse⟩ : Config) = _
    congr 1
    funext j
    cases j with
    | raw | reader | markers | payload | encoded | temp => rfl
    | arg i => fin_cases i <;> rfl
    | route k => cases k <;> rfl
  change ∃ budget, Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program (TM2.init Slot.raw bits.reverse) _ budget
  rw [hi]
  exact ⟨_, all⟩

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairRoutingFrontend
