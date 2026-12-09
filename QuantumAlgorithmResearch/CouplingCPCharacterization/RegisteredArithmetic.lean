import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredRoot
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountProgram
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThreshold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGConditionalSubtract
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGConditionalSubtractData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! Actual arithmetic fields for the registered rotation's append-only
backend. A fixed register program retains the raw roots before deriving its
parity controls, and computes full-width threshold selectors. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped BigOperators
namespace RegisteredArithmetic
open GrandDAGBlock GrandDAGCounts

def lo (w : ℕ) (i : Fin w) : Fin (2*w) := ⟨i.val,by have := i.isLt; omega⟩
def hi (w : ℕ) (i : Fin w) : Fin (2*w) := ⟨w+i.val,by have := i.isLt; omega⟩

def subBlock (w : ℕ) : GrandDAGBlock (2*w) (Fin w) :=
  ⟨7*w+1+3*w+1,booleanWordCondSubDAG w,
    fun j => booleanWordCondSubSelect w j.castSucc⟩

private theorem sub_value (w : ℕ) (a b : Reg w) :
    booleanWordLSBValue w ((subBlock w).value (booleanWordAdderInput w a b)) =
      if booleanWordLSBValue w b ≤ booleanWordLSBValue w a then
        booleanWordLSBValue w a-booleanWordLSBValue w b else booleanWordLSBValue w a :=
  (boolean_word_cond_sub_value w a b).2

def addBlock (w : ℕ) : GrandDAGBlock (2*w) (Fin w) :=
  ⟨5*w+1,booleanWordAdderDAG w,fun j => booleanWordAdderSelect w j.castSucc⟩

private theorem add_value (w : ℕ) (a b : Reg w) :
    booleanWordLSBValue w ((addBlock w).value (booleanWordAdderInput w a b)) =
      (booleanWordLSBValue w a+booleanWordLSBValue w b)%2^w := by
  change booleanWordLSBValue w (booleanWordLow (w+1) w (by omega) (booleanWordAdderResult w a b))=_
  rw [boolean_word_low_value,boolean_word_adder_value]

def halfBlock (b : ℕ) : GrandDAGBlock (b+1) (Fin (b+1)) :=
  let g := (GrandDAGBlock.input (b+1)).push (.constant false)
  g.select (Fin.lastCases (.inr ()) (fun j => .inl j.succ))

private theorem half_value (b : ℕ) (a : Reg (b+1)) :
    booleanWordLSBValue (b+1) ((halfBlock b).value a)=booleanWordLSBValue (b+1) a/2 := by
  have hs : booleanWordLSBValue (b+1) a =
      (if a 0 then 1 else 0)+2*booleanWordLSBValue b (fun j => a j.succ) := by
    rw [boolean_word_lsb_value,Fin.sum_univ_succ,boolean_word_lsb_value,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have ho : booleanWordLSBValue (b+1) ((halfBlock b).value a)=
      booleanWordLSBValue b (fun j => a j.succ) := by
    rw [boolean_word_lsb_value,Fin.sum_univ_castSucc,boolean_word_lsb_value]
    simp [halfBlock,Op.value]
  rw [ho,hs]
  cases a 0 <;> simp [Nat.add_div]

def rootBlock (w b : ℕ) : GrandDAGBlock (2*w) (Fin b) :=
  (RegisteredRoot.quarter (GrandDAGBlock.input (2*w)) (lo w) (hi w) b).select Sum.inr

private theorem root_value (w b : ℕ) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (x ∘ hi w))
    (hu : booleanWordLSBValue w (x ∘ lo w)≤booleanWordLSBValue w (x ∘ hi w)) (hb : 0<b) :
    booleanWordLSBValue b ((rootBlock w b).value x) =
      Dyadic.rootCount (2^b/2) ((booleanWordLSBValue w (x ∘ lo w) : ℚ)/
        (booleanWordLSBValue w (x ∘ hi w) : ℚ)) :=
  RegisteredRoot.value_quarter_rootCount (GrandDAGBlock.input (2*w)) (lo w) (hi w) b x hv hu hb

def xorBlock : GrandDAGBlock 2 (Fin 1) :=
  ((GrandDAGBlock.input 2).push (.xor 0 1)).select (fun _ => .inr ())

def andNotBlock : GrandDAGBlock 2 (Fin 1) :=
  let a := (GrandDAGBlock.input 2).push (.neg 1)
  (a.push (.conj (.inl 0) (.inr ()))).select (fun _ => .inr ())

inductive Signal (w b : ℕ) where
  | old (i : Fin (2*w))
  | constant (v : Bool)
  | complement (i : Fin w)
  | rawCos (i : Fin b)
  | rawSin (i : Fin b)
  | odd | nonzero | decrementC | decrementS
  | cosine (i : Fin b)
  | sine (i : Fin b)
  | slack (i : Fin (b+1))
  | half (i : Fin (b+1))
  | boundary0 (i : Fin (b+1))
  | boundary1 (i : Fin (b+1))
  deriving DecidableEq

inductive Field (b : ℕ) where
  | cosine (i : Fin b)
  | sine (i : Fin b)
  | boundary0 (i : Fin (b+1))
  | boundary1 (i : Fin (b+1))
  | scale (i : Fin (b+1))
  deriving DecidableEq

private def initialValue {w b : ℕ} (x : Reg (2*w)) : Signal w b → Bool
  | .old i => x i | .constant v => v | _ => false

def initial (w b : ℕ) : GrandDAGBlock (2*w) (Signal w b) :=
  let g := ((GrandDAGBlock.input (2*w)).push (.constant false)).push (.constant true)
  g.select (fun s => match s with
    | .old i => .inl (.inl i)
    | .constant false => .inl (.inr ())
    | .constant true => .inr ()
    | _ => .inl (.inr ()))

private theorem value_initial {w b : ℕ} (x : Reg (2*w)) :
    (initial w b).value x=initialValue (b:=b) x := by
  funext s
  cases s with
  | constant v => cases v <;> simp [initial,initialValue,Op.value]
  | _ => simp [initial,initialValue,Op.value]

def putComplement {w b : ℕ} : Signal w b → Option (Fin w)
  | .complement i => some i | _ => none
def putRawCos {w b : ℕ} : Signal w b → Option (Fin b)
  | .rawCos i => some i | _ => none
def putRawSin {w b : ℕ} : Signal w b → Option (Fin b)
  | .rawSin i => some i | _ => none
def putOdd {w b : ℕ} : Signal w b → Option (Fin 1)
  | .odd => some 0 | _ => none
def putNonzero {w b : ℕ} : Signal w b → Option Unit
  | .nonzero => some () | _ => none
def putDecrementC {w b : ℕ} : Signal w b → Option Unit
  | .decrementC => some () | _ => none
def putDecrementS {w b : ℕ} : Signal w b → Option (Fin 1)
  | .decrementS => some 0 | _ => none
def putCosine {w b : ℕ} : Signal w b → Option (Fin b)
  | .cosine i => some i | _ => none
def putSine {w b : ℕ} : Signal w b → Option (Fin b)
  | .sine i => some i | _ => none
def putSlack {w b : ℕ} : Signal w b → Option (Fin (b+1))
  | .slack i => some i | _ => none
def putHalf {w b : ℕ} : Signal w b → Option (Fin (b+1))
  | .half i => some i | _ => none
def putBoundary0 {w b : ℕ} : Signal w b → Option (Fin (b+1))
  | .boundary0 i => some i | _ => none
def putBoundary1 {w b : ℕ} : Signal w b → Option (Fin (b+1))
  | .boundary1 i => some i | _ => none

def single {w b : ℕ} (c : Signal w b) : Fin b → Signal w b :=
  fun j => if j.val=0 then c else .constant false

def wide {w b : ℕ} (a : Fin b → Signal w b) : Fin (b+1) → Signal w b :=
  pad b (b+1) a (.constant false)

def scale {w b : ℕ} : Fin (b+1) → Signal w b :=
  fun j => .constant (decide (j.val=b))

def program (w b : ℕ) (hb : 0<b) : List (GrandDAGCounts.Step (Signal w b)) :=
  [.call (subBlock w) (pair w (Signal.old ∘ hi w) (Signal.old ∘ lo w)) putComplement,
   .call (rootBlock w b) (pair w (Signal.old ∘ lo w) (Signal.old ∘ hi w)) putRawSin,
   .call (rootBlock w b) (pair w Signal.complement (Signal.old ∘ hi w)) putRawCos,
   .call xorBlock ![.rawCos ⟨0,hb⟩,.rawSin ⟨0,hb⟩] putOdd,
   .nonzero Signal.rawCos putNonzero,
   .conj .odd .nonzero putDecrementC,
   .call andNotBlock ![.odd,.nonzero] putDecrementS,
   .call (subBlock b) (pair b Signal.rawCos (single .decrementC)) putCosine,
   .call (subBlock b) (pair b Signal.rawSin (single .decrementS)) putSine,
   .call (subBlock (b+1)) (pair (b+1) scale (wide Signal.cosine)) putSlack,
   .call (subBlock (b+1)) (pair (b+1) Signal.slack (wide Signal.sine)) putSlack,
   .call (halfBlock b) Signal.slack putHalf,
   .call (addBlock (b+1)) (pair (b+1) (wide Signal.cosine) Signal.half) putBoundary0,
   .call (subBlock (b+1)) (pair (b+1) scale (wide Signal.sine)) putBoundary1]

def arithmetic (w b : ℕ) (hb : 0<b) : GrandDAGBlock (2*w) (Field b) :=
  (run (initial w b) (program w b hb)).select (fun f => match f with
    | .cosine j => .cosine j | .sine j => .sine j
    | .boundary0 j => .boundary0 j | .boundary1 j => .boundary1 j
    | .scale j => scale j)



attribute [local irreducible] rootBlock subBlock addBlock halfBlock

private def complementBits (w : ℕ) (x : Reg (2*w)) : Reg w :=
  (subBlock w).value (booleanWordAdderInput w (x ∘ hi w) (x ∘ lo w))
private def rawSinBits (w b : ℕ) (x : Reg (2*w)) : Reg b :=
  (rootBlock w b).value (booleanWordAdderInput w (x ∘ lo w) (x ∘ hi w))
private def rawCosBits (w b : ℕ) (x : Reg (2*w)) : Reg b :=
  (rootBlock w b).value (booleanWordAdderInput w (complementBits w x) (x ∘ hi w))
private def oddBit (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) : Bool :=
  rawCosBits w b x ⟨0,hb⟩ ^^ rawSinBits w b x ⟨0,hb⟩
private def nonzeroBit (w b : ℕ) (x : Reg (2*w)) : Bool :=
  decide (booleanWordLSBValue b (rawCosBits w b x) ≠ 0)
private def singleBits (b : ℕ) (c : Bool) : Reg b := fun j => if j.val=0 then c else false
private def wideBits (b : ℕ) (a : Reg b) : Reg (b+1) := pad b (b+1) a false
private def scaleBits (b : ℕ) : Reg (b+1) := fun j => decide (j.val=b)
private def cosineBits (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) : Reg b :=
  (subBlock b).value (booleanWordAdderInput b (rawCosBits w b x)
    (singleBits b (oddBit w b hb x && nonzeroBit w b x)))
private def sineBits (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) : Reg b :=
  (subBlock b).value (booleanWordAdderInput b (rawSinBits w b x)
    (singleBits b (oddBit w b hb x && !(nonzeroBit w b x))))
private def slackBits (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) : Reg (b+1) :=
  let a := (subBlock (b+1)).value (booleanWordAdderInput (b+1) (scaleBits b)
    (wideBits b (cosineBits w b hb x)))
  (subBlock (b+1)).value (booleanWordAdderInput (b+1) a (wideBits b (sineBits w b hb x)))
private def boundary0Bits (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) : Reg (b+1) :=
  (addBlock (b+1)).value (booleanWordAdderInput (b+1) (wideBits b (cosineBits w b hb x))
    ((halfBlock b).value (slackBits w b hb x)))
private def boundary1Bits (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) : Reg (b+1) :=
  (subBlock (b+1)).value (booleanWordAdderInput (b+1) (scaleBits b) (wideBits b (sineBits w b hb x)))
private def outputValue (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) : Field b → Bool
  | .cosine i => cosineBits w b hb x i
  | .sine i => sineBits w b hb x i
  | .boundary0 i => boundary0Bits w b hb x i
  | .boundary1 i => boundary1Bits w b hb x i
  | .scale i => scaleBits b i

private theorem singleBits_fun (b : ℕ) (c : Bool) :
    singleBits b c=(fun j : Fin b => decide (j.val=0) && c) := by
  funext j
  by_cases h : j.val=0 <;> simp [singleBits,h]
private theorem scaleBits_fun (b : ℕ) :
    scaleBits b=(fun j : Fin (b+1) => decide (j.val=b)) := rfl
private theorem pad_fun (w v : ℕ) (a : Reg w) (z : Bool) :
    pad w v a z=(fun j : Fin v => if h : j.val<w then a ⟨j.val,h⟩ else z) := rfl

-- Structural correspondence of the ACTUAL fourteen steps and all five fields.
-- This equation is internal; numeric root/parity/boundary conclusions follow
-- by separately applying the primitive arithmetic theorems.
private theorem value_arithmetic_fields (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) :
    (arithmetic w b hb).value x=outputValue w b hb x := by
  funext f
  cases f <;>
    simp only [arithmetic,value_select,Function.comp_apply,value_run,value_initial] <;>
    simp only [program,eval,GrandDAGCounts.Step.eval,pair_map] <;>
    simp only [single,wide,scale,pad,Function.comp_def,apply_ite,apply_dite] <;>
    simp only [update,putComplement,putRawCos,putRawSin,putOdd,putNonzero,
      putDecrementC,putDecrementS,putCosine,putSine,putSlack,putHalf,putBoundary0,putBoundary1,
      Option.elim_none,Option.elim_some,initialValue] <;>
    dsimp only [outputValue,cosineBits,sineBits,slackBits,boundary0Bits,boundary1Bits,
      singleBits,wideBits,scaleBits,oddBit,nonzeroBit,
      rawCosBits,rawSinBits,complementBits] <;>
    simp only [singleBits_fun,scaleBits_fun,pad_fun] <;>
    simp [xorBlock,andNotBlock,Op.value,Function.comp_def]


private theorem lo_input (w : ℕ) (a b : Reg w) :
    booleanWordAdderInput w a b ∘ lo w=a := by
  funext i
  simp [lo,booleanWordAdderInput,i.isLt]
private theorem hi_input (w : ℕ) (a b : Reg w) :
    booleanWordAdderInput w a b ∘ hi w=b := by
  funext i
  simp [hi,booleanWordAdderInput,show ¬w+i.val<w from by omega]

private theorem low_parity (b : ℕ) (hb : 0<b) (a : Reg b) :
    booleanWordLSBValue b a%2=(if a ⟨0,hb⟩ then 1 else 0) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have hs : booleanWordLSBValue (k+1) a =
      (if a 0 then 1 else 0)+2*booleanWordLSBValue k (fun j => a j.succ) := by
    rw [boolean_word_lsb_value,Fin.sum_univ_succ,boolean_word_lsb_value,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  cases ha : a 0 <;> simp [ha,Nat.add_mod]

private theorem singleBits_value (b : ℕ) (hb : 0<b) (c : Bool) :
    booleanWordLSBValue b (singleBits b c)=(if c then 1 else 0) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  rw [boolean_word_lsb_value,Fin.sum_univ_succ]
  simp [singleBits]

private theorem wideBits_value (b : ℕ) (a : Reg b) :
    booleanWordLSBValue (b+1) (wideBits b a)=booleanWordLSBValue b a := by
  rw [boolean_word_lsb_value,Fin.sum_univ_castSucc,boolean_word_lsb_value]
  simp [wideBits,pad]

private theorem scaleBits_value (b : ℕ) : booleanWordLSBValue (b+1) (scaleBits b)=2^b := by
  rw [boolean_word_lsb_value,Fin.sum_univ_castSucc]
  have h (i : Fin b) : i.val≠b := by
    have := i.isLt
    omega
  simp [scaleBits,h]

private theorem complement_value (w : ℕ) (x : Reg (2*w))
    (hu : booleanWordLSBValue w (x ∘ lo w)≤booleanWordLSBValue w (x ∘ hi w)) :
    booleanWordLSBValue w (complementBits w x)=
      booleanWordLSBValue w (x ∘ hi w)-booleanWordLSBValue w (x ∘ lo w) := by
  rw [complementBits,sub_value,if_pos hu]

private theorem rawSin_value (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (x ∘ hi w))
    (hu : booleanWordLSBValue w (x ∘ lo w)≤booleanWordLSBValue w (x ∘ hi w)) :
    booleanWordLSBValue b (rawSinBits w b x)=
      Dyadic.rootCount (2^b/2) ((booleanWordLSBValue w (x ∘ lo w) : ℚ)/
        (booleanWordLSBValue w (x ∘ hi w) : ℚ)) := by
  simpa only [rawSinBits,lo_input,hi_input] using
    (root_value w b (booleanWordAdderInput w (x ∘ lo w) (x ∘ hi w))
      (by simpa only [hi_input] using hv)
      (by simpa only [lo_input,hi_input] using hu) hb)

private theorem rawCos_value (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (x ∘ hi w))
    (hu : booleanWordLSBValue w (x ∘ lo w)≤booleanWordLSBValue w (x ∘ hi w)) :
    booleanWordLSBValue b (rawCosBits w b x)=
      Dyadic.rootCount (2^b/2) (1-(booleanWordLSBValue w (x ∘ lo w) : ℚ)/
        (booleanWordLSBValue w (x ∘ hi w) : ℚ)) := by
  have hc := complement_value w x hu
  have hroot := root_value w b (booleanWordAdderInput w (complementBits w x) (x ∘ hi w))
    (by simpa only [hi_input] using hv)
    (by rw [lo_input,hi_input,hc]; exact Nat.sub_le _ _) hb
  rw [lo_input,hi_input,hc] at hroot
  have hvQ : (booleanWordLSBValue w (x ∘ hi w) : ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hv
  have hr : ((booleanWordLSBValue w (x ∘ hi w)-booleanWordLSBValue w (x ∘ lo w) : ℕ) : ℚ)/
      (booleanWordLSBValue w (x ∘ hi w) : ℚ) =
      1-(booleanWordLSBValue w (x ∘ lo w) : ℚ)/(booleanWordLSBValue w (x ∘ hi w) : ℚ) := by
    rw [Nat.cast_sub hu]
    field_simp [hvQ]
  rw [hr] at hroot
  exact hroot


private theorem xor_parity (b : ℕ) (hb : 0<b) (a c : Reg b) :
    (a ⟨0,hb⟩ ^^ c ⟨0,hb⟩)=decide ((booleanWordLSBValue b a+booleanWordLSBValue b c)%2≠0) := by
  rw [Nat.add_mod,low_parity b hb a,low_parity b hb c]
  cases a ⟨0,hb⟩ <;> cases c ⟨0,hb⟩ <;> decide

private def repairCounts (A B : ℕ) : ℕ × ℕ :=
  if (A+B)%2=0 then (A,B) else if A=0 then (A,B-1) else (A-1,B)

private theorem repairCounts_int (A B : ℕ) :
    (((repairCounts A B).1 : ℤ),((repairCounts A B).2 : ℤ))=
      Dyadic.parityRepair (A : ℤ) (B : ℤ) := by
  unfold repairCounts Dyadic.parityRepair Dyadic.towardZero
  split_ifs <;> apply Prod.ext <;> dsimp only <;> omega

private theorem repaired_values (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) :
    (booleanWordLSBValue b (cosineBits w b hb x),booleanWordLSBValue b (sineBits w b hb x)) =
      repairCounts (booleanWordLSBValue b (rawCosBits w b x))
        (booleanWordLSBValue b (rawSinBits w b x)) := by
  let A := booleanWordLSBValue b (rawCosBits w b x)
  let B := booleanWordLSBValue b (rawSinBits w b x)
  have ho : oddBit w b hb x=decide ((A+B)%2≠0) := xor_parity b hb _ _
  simp only [cosineBits,sineBits,sub_value,singleBits_value b hb,ho,nonzeroBit]
  change ((if (if decide ((A+B)%2≠0) && decide (A≠0) then 1 else 0)≤A then
      A-(if decide ((A+B)%2≠0) && decide (A≠0) then 1 else 0) else A),
    (if (if decide ((A+B)%2≠0) && !(decide (A≠0)) then 1 else 0)≤B then
      B-(if decide ((A+B)%2≠0) && !(decide (A≠0)) then 1 else 0) else B))=repairCounts A B
  by_cases he : (A+B)%2=0
  · simp [repairCounts,he]
  · by_cases hA : A=0
    · have hBp : 1≤B := by omega
      have h1 : B%2=1 := by omega
      simp only [hA,zero_add,repairCounts]
      simp [h1,hBp]
    · have hAp : 1≤A := by omega
      simp [repairCounts,he,hA,hAp]


private theorem repaired_pair (w b : ℕ) (hb : 0<b) (x : Reg (2*w)) :
    ((booleanWordLSBValue b (cosineBits w b hb x) : ℤ),
      (booleanWordLSBValue b (sineBits w b hb x) : ℤ)) =
      Dyadic.parityRepair (booleanWordLSBValue b (rawCosBits w b x) : ℤ)
        (booleanWordLSBValue b (rawSinBits w b x) : ℤ) := by
  have hp := repaired_values w b hb x
  have hc := congrArg Prod.fst hp
  have hs := congrArg Prod.snd hp
  dsimp only at hc hs
  rw [hc,hs]
  exact repairCounts_int _ _

/-- Actual returned coefficients agree with rationalPair for arbitrary valid
nonreduced input words. No raw root, repair or coefficient certificate enters. -/
theorem value_coefficients (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤booleanWordLSBValue w (booleanWordAdderRight w x)) :
    ((booleanWordLSBValue b (fun i => (arithmetic w b hb).value x (.cosine i)) : ℤ),
      (booleanWordLSBValue b (fun i => (arithmetic w b hb).value x (.sine i)) : ℤ)) =
      Dyadic.rationalPair ((booleanWordLSBValue w (booleanWordAdderLeft w x) : ℚ)/
        (booleanWordLSBValue w (booleanWordAdderRight w x) : ℚ)) b false false := by
  rw [value_arithmetic_fields]
  change ((booleanWordLSBValue b (cosineBits w b hb x) : ℤ),
    (booleanWordLSBValue b (sineBits w b hb x) : ℤ))=_
  have h := repaired_pair w b hb x
  rw [rawCos_value w b hb x hv hu,rawSin_value w b hb x hv hu] at h
  exact h

private theorem boundary_values (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hcs : booleanWordLSBValue b (cosineBits w b hb x)+
      booleanWordLSBValue b (sineBits w b hb x)≤2^b) :
    (booleanWordLSBValue (b+1) (boundary0Bits w b hb x),
      booleanWordLSBValue (b+1) (boundary1Bits w b hb x)) =
    (booleanWordLSBValue b (cosineBits w b hb x)+
      (2^b-booleanWordLSBValue b (cosineBits w b hb x)-
        booleanWordLSBValue b (sineBits w b hb x))/2,
      2^b-booleanWordLSBValue b (sineBits w b hb x)) := by
  let c := booleanWordLSBValue b (cosineBits w b hb x)
  let s := booleanWordLSBValue b (sineBits w b hb x)
  let K := 2^b
  change c+s≤K at hcs
  have hc : c≤K := by omega
  have hs : s≤K-c := by omega
  have hs0 : s≤K := by omega
  have hslack : booleanWordLSBValue (b+1) (slackBits w b hb x)=K-c-s := by
    simp only [slackBits,sub_value,scaleBits_value,wideBits_value]
    change (if s≤(if c≤K then K-c else K) then (if c≤K then K-c else K)-s
      else (if c≤K then K-c else K))=K-c-s
    rw [if_pos hc,if_pos hs]
  have hsum : c+(K-c-s)/2≤K := by
    have hd := Nat.div_le_self (K-c-s) 2
    omega
  have hK : K<2^(b+1) := by
    dsimp only [K]
    rw [pow_succ]
    have hp : 0<2^b := by positivity
    omega
  have hr : c+(K-c-s)/2<2^(b+1) := by omega
  simp only [boundary0Bits,boundary1Bits,add_value,sub_value,wideBits_value,
    half_value,hslack,scaleBits_value]
  change ((c+(K-c-s)/2)%2^(b+1),if s≤K then K-s else K)=(c+(K-c-s)/2,K-s)
  rw [if_pos hs0,Nat.mod_eq_of_lt hr]


/-- All three actual full-width boundaries, from the same raw valid input.
Only input legality is assumed: output counts/order/parity and absence of
arithmetic wrap are derived within this consumer, including p=0 and p=1. -/
theorem value_boundaries (w b : ℕ) (hb : 0<b) (x : Reg (2*w))
    (hv : 0<booleanWordLSBValue w (booleanWordAdderRight w x))
    (hu : booleanWordLSBValue w (booleanWordAdderLeft w x)≤
      booleanWordLSBValue w (booleanWordAdderRight w x)) :
    let p : ℚ := (booleanWordLSBValue w (booleanWordAdderLeft w x) : ℚ)/
      (booleanWordLSBValue w (booleanWordAdderRight w x) : ℚ)
    booleanWordLSBValue (b+1) (fun i => (arithmetic w b hb).value x (.boundary0 i))=
      Dyadic.rationalE0 p b false false ∧
    booleanWordLSBValue (b+1) (fun i => (arithmetic w b hb).value x (.boundary1 i))=
      Dyadic.rationalE1 p b false false ∧
    booleanWordLSBValue (b+1) (fun i => (arithmetic w b hb).value x (.scale i))=
      Dyadic.rationalE2 p b false false := by
  let p : ℚ := (booleanWordLSBValue w (booleanWordAdderLeft w x) : ℚ)/
    (booleanWordLSBValue w (booleanWordAdderRight w x) : ℚ)
  let c := booleanWordLSBValue b (cosineBits w b hb x)
  let s := booleanWordLSBValue b (sineBits w b hb x)
  let K := 2^b
  have hp : 0≤p := by dsimp only [p]; positivity
  have hvQ : (0 : ℚ)<booleanWordLSBValue w (booleanWordAdderRight w x) := by exact_mod_cast hv
  have hp1 : p≤1 := (div_le_iff₀ hvQ).mpr (by simpa using (show
    (booleanWordLSBValue w (booleanWordAdderLeft w x) : ℚ)≤
      (booleanWordLSBValue w (booleanWordAdderRight w x) : ℚ) from by exact_mod_cast hu))
  have hpair : ((c : ℤ),(s : ℤ))=Dyadic.rationalPair p b false false := by
    have h := value_coefficients w b hb x hv hu
    rw [value_arithmetic_fields] at h
    exact h
  have habs := Dyadic.rationalPair_abs_le p hp hp1 b (by omega) false false
  rw [← hpair] at habs
  simp only [Int.natAbs_natCast] at habs
  have hcs : c+s≤K := habs
  have he := Dyadic.rationalPair_even p b false false
  rw [← hpair] at he
  have hbin := Dyadic.countBins_sum K (c : ℤ) (s : ℤ) (Dyadic.dyadic_scale_even b (by omega))
    (by simpa only [Int.natAbs_natCast] using hcs) he
  simp [Dyadic.countBin0,Dyadic.countBin1,Dyadic.countBin2,Dyadic.countBin3,Dyadic.countSlack] at hbin
  have hE0 : Dyadic.rationalE0 p b false false=c+(K-c-s)/2 := by
    simp [Dyadic.rationalE0,← hpair,Dyadic.countBin0,Dyadic.countSlack,K]
  have hN : (c+(K-c-s)/2)+(K-c-s)/2=K-s := by omega
  have hE1 : Dyadic.rationalE1 p b false false=K-s := by
    simpa [Dyadic.rationalE1,← hpair,Dyadic.countBin0,Dyadic.countBin1,Dyadic.countSlack,K] using hN
  have hE2 : Dyadic.rationalE2 p b false false=K := by
    simpa [Dyadic.rationalE2,← hpair,Dyadic.countBin0,Dyadic.countBin1,Dyadic.countBin2,
      Dyadic.countSlack,K] using hbin
  have hbits := boundary_values w b hb x hcs
  have h0 := congrArg Prod.fst hbits
  have h1 := congrArg Prod.snd hbits
  rw [value_arithmetic_fields]
  exact ⟨h0.trans hE0.symm,h1.trans hE1.symm,(scaleBits_value b).trans hE2.symm⟩

-- The bill uses the actual graph in both root calls, without sharing them.
theorem nodes_arithmetic (w b : ℕ) (hb : 0<b) :
    (arithmetic w b hb).nodes=
      2*(booleanRootProgram (2+w) b).nodes+10*w+65*b+61 := by
  simp only [arithmetic,nodes_select,nodes_run,program,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,GrandDAGCounts.Step.nodeCost,initial,nodes_push,GrandDAGBlock.input,
    rootBlock,RegisteredRoot.nodes_quarter,subBlock,xorBlock,andNotBlock,halfBlock,addBlock]
  ring

theorem nodes_arithmetic_le (w b : ℕ) (hb : 0<b) :
    (arithmetic w b hb).nodes≤256*b*(w+b+3)^2+10*w+65*b+65 := by
  have h := (boolean_root_resources (2+w) b).1
  have he : 2+w+b+1=w+b+3 := by omega
  rw [he] at h
  rw [nodes_arithmetic]
  have hmul : 256*b*(w+b+3)^2=2*(128*b*(w+b+3)^2) := by ring
  rw [hmul]
  omega

end RegisteredArithmetic
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
