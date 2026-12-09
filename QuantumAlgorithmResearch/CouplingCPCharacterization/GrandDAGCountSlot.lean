import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountProgram
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGSourceCleanup
import QuantumAlgorithmResearch.CouplingCPCharacterization.FiniteGrandWeights
import QuantumAlgorithmResearch.CouplingCPCharacterization.LookupGrandWeights
import Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteLaws
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGDivider
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGDividerData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplier
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Papers.MonteCarloInt20.MainResults.FiniteSumCode
open Qatlib.Papers.MonteCarloInt20.MainResults.SumCode
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! An actual primitive-source count pipeline. Probability and ratio fields
are read from supplied Boolean programs; their decoded integers define D.
All products, clipping, masking and division are real appended DAGs. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace GrandDAGCounts
open GrandDAGBlock GrandDAGScan
variable {b B R J : ℕ}

inductive Signal (b B : ℕ) where
  | old (i : Fin b)
  | constant (v : Bool)
  | probability (i : Fin (2*B))
  | preimage (i : Fin (b+1))
  | clipped (i : Fin B)
  | nonzero
  | active
  | safe (i : Fin b)
  | ratio (i : Fin (2*B))
  | numerator (i : Fin (2*B))
  | denominator (i : Fin (2*B))
  deriving DecidableEq

private def initialValue (x : Reg b) : Signal b B → Bool
  | .old i => x i
  | .constant v => v
  | _ => false

def initial (b B : ℕ) : GrandDAGBlock b (Signal b B) :=
  let g := ((GrandDAGBlock.input b).push (.constant false)).push (.constant true)
  g.select (fun s => match s with
    | .old i => .inl (.inl i)
    | .constant false => .inl (.inr ())
    | .constant true => .inr ()
    | _ => .inl (.inr ()))

private theorem value_initial (x : Reg b) : (initial b B).value x = initialValue x := by
  funext s
  cases s with
  | constant v => cases v <;> simp [initial,initialValue,Op.value]
  | _ => simp [initial,initialValue,Op.value]

def lo (w : ℕ) (i : Fin w) : Fin (2*w) := ⟨i.val,by have := i.isLt; omega⟩
def hi (w : ℕ) (i : Fin w) : Fin (2*w) := ⟨w+i.val,by have := i.isLt; omega⟩
def decodePair (v : Reg (2*B)) : ℕ × ℕ :=
  (booleanWordLSBValue B (v ∘ lo B), booleanWordLSBValue B (v ∘ hi B))

def putProbability : Signal b B → Option (Fin (2*B))
  | .probability i => some i | _ => none
def putPreimage : Signal b B → Option (Fin (b+1))
  | .preimage i => some i | _ => none
def putClipped : Signal b B → Option (Fin B)
  | .clipped i => some i | _ => none
def putNonzero : Signal b B → Option Unit
  | .nonzero => some () | _ => none
def putActive : Signal b B → Option Unit
  | .active => some () | _ => none
def putSafe : Signal b B → Option (Fin b)
  | .safe i => some i | _ => none
def putRatio : Signal b B → Option (Fin (2*B))
  | .ratio i => some i | _ => none
def putNumerator : Signal b B → Option (Fin (2*B))
  | .numerator i => some i | _ => none
def putDenominator : Signal b B → Option (Fin (2*B))
  | .denominator i => some i | _ => none

def seedArgs (r : Fin (2^R)) : Fin R → Signal b B :=
  fun i => .constant (r.val.testBit i.val)
def preArgs (r : Fin (2^R)) (j : Fin (2^J)) : Fin (b+R+J) → Signal b B :=
  Fin.addCases (Fin.addCases Signal.old (seedArgs r)) (fun i => .constant (j.val.testBit i.val))

/-- Static encoded r/j are loop positions, not a supplied runtime rank oracle.
Every source program call and subsequent arithmetic executes unconditionally. -/
def program (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (r : Fin (2^R)) (j : Fin (2^J)) :
    List (Step (Signal b B)) :=
  [.call prob (seedArgs r) putProbability,
   .call pre (preArgs r j) putPreimage,
   .clip (Signal.probability ∘ lo B) (Signal.probability ∘ hi B) putClipped,
   .nonzero Signal.clipped putNonzero,
   .conj (.preimage 0) .nonzero putActive,
   .mux (fun i => .preimage i.succ) Signal.old .active putSafe,
   .call ratio (pair b Signal.safe Signal.old) putRatio,
   .mul Signal.clipped (Signal.ratio ∘ lo B) putNumerator,
   .mul (Signal.probability ∘ hi B) (Signal.ratio ∘ hi B) putDenominator,
   .mux Signal.numerator (fun _ => .constant false) .active putNumerator,
   .mux Signal.denominator (fun i => .constant (decide (i.val=0))) .active putDenominator]

def beforeCount (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (r : Fin (2^R)) (j : Fin (2^J)) :=
  run (initial b B) (program pre prob ratio r j)

/-- All k+1 count bits of one actual source pipeline. Padding is a compile-time
branch on encoded positions; it never encodes κ into an R-bit comparator. -/
def slot (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B)
    (r : Fin (2^R)) (j : Fin (2^J)) : GrandDAGBlock b (Fin (k+1)) :=
  if r.val < κ then
    (count (beforeCount pre prob ratio r j) k (by omega) Signal.numerator Signal.denominator).select Sum.inr
  else (initial b B).select (fun _ => .constant false)

/-- The numeric data is DECODED from actual primitive outputs, never supplied
independently with a desired-count certificate. ratio input order is x ++ a. -/
def fields (n κ : ℕ) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) : GrandNumericalFields n κ where
  probability := fun r => decodePair (prob.value (bits R r.val))
  ratio := fun x a => decodePair (ratio.value (pair b (bits b x.val) (bits b a.val)))

private def clippedBits (p : Reg (2*B)) : Reg B :=
  if (decodePair p).2 ≤ (decodePair p).1 then p ∘ hi B else p ∘ lo B

private def primitivePre (pre : Preimage b R J) (r : Fin (2^R)) (j : Fin (2^J)) (a : Reg b) : Reg (b+1) :=
  pre.value (Fin.addCases (Fin.addCases a (bits R r.val)) (bits J j.val))

private def primitiveActive (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (r : Fin (2^R)) (j : Fin (2^J)) (a : Reg b) : Bool :=
  primitivePre pre r j a 0 && decide (booleanWordLSBValue B (clippedBits (prob.value (bits R r.val))) ≠ 0)

private def primitiveRatio (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (r : Fin (2^R)) (j : Fin (2^J)) (a : Reg b) : Reg (2*B) :=
  ratio.value (pair b
    (if primitiveActive pre prob r j a then (fun i => primitivePre pre r j a i.succ) else a) a)

private theorem value_beforeCount (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (r : Fin (2^R)) (j : Fin (2^J)) (a : Reg b) :
    (fun i => (beforeCount pre prob ratio r j).value a (.numerator i)) =
      (if primitiveActive pre prob r j a then
        booleanWordMulResult B (clippedBits (prob.value (bits R r.val)))
          (primitiveRatio pre prob ratio r j a ∘ lo B) else fun _ => false) ∧
    (fun i => (beforeCount pre prob ratio r j).value a (.denominator i)) =
      (if primitiveActive pre prob r j a then
        booleanWordMulResult B (prob.value (bits R r.val) ∘ hi B)
          (primitiveRatio pre prob ratio r j a ∘ hi B) else fun i => decide (i.val=0)) := by
  simp only [beforeCount,value_run,value_initial]
  have hs : initialValue (B:=B) a ∘ seedArgs r = bits R r.val := rfl
  have hpv : update (initialValue (B:=B) a) (prob.value (bits R r.val)) putProbability ∘ preArgs r j =
      Fin.addCases (Fin.addCases a (bits R r.val)) (bits J j.val) := by
    funext u
    refine Fin.addCases (fun t => ?_) (fun t => ?_) u
    · refine Fin.addCases (fun t => ?_) (fun t => ?_) t
      all_goals simp [preArgs,seedArgs,update,initialValue,putProbability,bits]
    · simp [preArgs,update,initialValue,putProbability,bits]
  constructor
  all_goals
    funext i
    simp only [program,eval,Step.eval,hs,hpv,pair_map]
    simp only [update,putProbability,putPreimage,putClipped,
      putNonzero,putActive,putSafe,putRatio,putNumerator,putDenominator,
      Option.elim_none,Option.elim_some,initialValue,Function.comp_def]
    dsimp only [clippedBits,decodePair,primitiveActive,primitivePre,primitiveRatio,Function.comp_def]
    by_cases hc : booleanWordLSBValue B (prob.value (bits R r.val) ∘ hi B) ≤
        booleanWordLSBValue B (prob.value (bits R r.val) ∘ lo B)
    all_goals
      simp only [Function.comp_def] at hc
      simp only [hc,if_true,if_false]
      split_ifs <;> rfl

private theorem clipped_value (p : Reg (2*B)) :
    booleanWordLSBValue B (clippedBits p) = min (decodePair p).1 (decodePair p).2 := by
  unfold clippedBits
  split_ifs with h
  · change (decodePair p).2 = min (decodePair p).1 (decodePair p).2
    exact (Nat.min_eq_right h).symm
  · change (decodePair p).1 = min (decodePair p).1 (decodePair p).2
    exact (Nat.min_eq_left (by omega)).symm

private theorem one_value (w : ℕ) (hw : 0 < w) :
    booleanWordLSBValue w (fun i => decide (i.val=0)) = 1 := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  rw [boolean_word_lsb_value,Fin.sum_univ_succ]
  simp

private def rawPair (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (r : Fin (2^R)) (j : Fin (2^J)) (a : Reg b) : ℕ × ℕ :=
  let p := decodePair (prob.value (bits R r.val))
  let q := decodePair (primitiveRatio pre prob ratio r j a)
  if primitiveActive pre prob r j a then (min p.1 p.2*q.1,p.2*q.2) else (0,1)

private theorem before_pair (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (hB : 0 < B)
    (r : Fin (2^R)) (j : Fin (2^J)) (a : Reg b) :
    (booleanWordLSBValue (2*B) (fun i => (beforeCount pre prob ratio r j).value a (.numerator i)),
     booleanWordLSBValue (2*B) (fun i => (beforeCount pre prob ratio r j).value a (.denominator i))) =
      rawPair pre prob ratio r j a := by
  obtain ⟨hn,hd⟩ := value_beforeCount pre prob ratio r j a
  rw [hn,hd]
  cases ha : primitiveActive pre prob r j a with
  | false =>
    simp only [ha,Bool.false_eq_true,if_false,rawPair]
    congr 1
    · simp [boolean_word_lsb_value]
    · exact one_value (2*B) (by omega)
  | true =>
    simp only [ha,if_true,rawPair]
    rw [boolean_word_mul_value,boolean_word_mul_value,clipped_value]
    rfl

private theorem value_slot_raw (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B)
    (r : Fin (2^R)) (j : Fin (2^J)) (a : Reg b) :
    booleanWordLSBValue (k+1) ((slot κ pre prob ratio k hB r j).value a) =
      if r.val < κ then
        Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count (2^k) (rawPair pre prob ratio r j a).1 (rawPair pre prob ratio r j a).2
      else 0 := by
  by_cases hr : r.val < κ
  · simp only [slot,if_pos hr,value_select,Function.comp_def]
    have hn := value_count_nat (beforeCount pre prob ratio r j) k (show 0 < 2*B by omega)
      Signal.numerator Signal.denominator a
    have hp := before_pair pre prob ratio hB r j a
    rw [← congrArg Prod.fst hp,← congrArg Prod.snd hp]
    exact hn
  · simp only [slot,if_neg hr,value_select,value_initial,Function.comp_def,initialValue]
    simp [boolean_word_lsb_value]

variable {n κ : ℕ} {S : CouplingSource (Fin n)}
private theorem source_pair_lookup (lookup : Fin n → Fin κ → Fin (2^J) → Option (Fin n))
    (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (hflag : ∀ a r j, pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) 0 = (lookup a r j).isSome)
    (hraw : ∀ a r j x, lookup a r j = some x → ∀ i,
      pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) i.succ = bits b x.val i)
    (a : Fin n) (r : Fin (2^R)) (hr : r.val < κ) (j : Fin (2^J)) :
    rawPair pre prob ratio r j (bits b a.val) =
      LookupGrandWeights.weightPair lookup (fields n κ prob ratio) a (⟨r.val,hr⟩,j) := by
  let rf : Fin κ := ⟨r.val,hr⟩
  have hf : primitivePre pre r j (bits b a.val) 0 = (lookup a rf j).isSome := hflag a rf j
  have hc := clipped_value (prob.value (bits R r.val))
  cases hv : lookup a rf j with
  | none =>
    simp [rawPair,primitiveActive,hf,hv,LookupGrandWeights.weightPair,rf]
  | some x =>
    have hx : (fun i => primitivePre pre r j (bits b a.val) i.succ) = bits b x.val := by
      funext i
      exact hraw a rf j x hv i
    by_cases hz : min (decodePair (prob.value (bits R r.val))).1
        (decodePair (prob.value (bits R r.val))).2 = 0
    · simp [rawPair,primitiveActive,hf,hv,hc,LookupGrandWeights.weightPair,fields,rf,hz]
    · have ha : primitiveActive pre prob r j (bits b a.val) = true := by
        simp [primitiveActive,hf,hv,hc,hz]
      have hq : primitiveRatio pre prob ratio r j (bits b a.val) =
          ratio.value (pair b (bits b x.val) (bits b a.val)) := by
        simp only [primitiveRatio,ha,if_true,hx]
      simp [rawPair,ha,hq,LookupGrandWeights.weightPair,fields,rf,hv,hz]

private theorem source_pair (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
    (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (hflag : ∀ a r j, pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) 0 = (P.lookup a r j).isSome)
    (hraw : ∀ a r j x, P.lookup a r j = some x → ∀ i,
      pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) i.succ = bits b x.val i)
    (a : Fin n) (r : Fin (2^R)) (hr : r.val < κ) (j : Fin (2^J)) :
    rawPair pre prob ratio r j (bits b a.val) =
      GrandNumericalFields.weightPair G P (fields n κ prob ratio) a (⟨r.val,hr⟩,j) := by
  exact source_pair_lookup P.lookup pre prob ratio hflag hraw a r hr j

/-- Return-value bridge for any actual bounded lookup, independently of
completeness, soundness or numerical accuracy. The same original slot AST
and every k+1 count bit are used; padded encoded seeds still return zero. -/
theorem value_slot_lookup (lookup : Fin n → Fin κ → Fin (2^J) → Option (Fin n))
    (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (hflag : ∀ a r j, pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) 0 = (lookup a r j).isSome)
    (hraw : ∀ a r j x, lookup a r j = some x → ∀ i,
      pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) i.succ = bits b x.val i)
    (k : ℕ) (hB : 0 < B) (a : Fin n) (r : Fin (2^R)) (j : Fin (2^J)) :
    booleanWordLSBValue (k+1) ((slot κ pre prob ratio k hB r j).value (bits b a.val)) =
      if hr : r.val < κ then
        LookupGrandWeights.slotCount lookup (fields n κ prob ratio) (2^k) a (⟨r.val,hr⟩,j)
      else 0 := by
  rw [value_slot_raw]
  split_ifs with hr
  · rw [source_pair_lookup lookup pre prob ratio hflag hraw a r hr j]
    rfl
  · rfl
/-- Complete source return value. The encoded padded seeds are zero without
accessing their primitive data. D is the actual decoded primitive output.
Classical preimage promises suffice; no numerical accuracy, π or CP input. -/
theorem value_slot (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
    (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B)))
    (hflag : ∀ a r j, pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) 0 = (P.lookup a r j).isSome)
    (hraw : ∀ a r j x, P.lookup a r j = some x → ∀ i,
      pre.value (sourcePreInput (b:=b) (R:=R) (J:=J) a r j) i.succ = bits b x.val i)
    (k : ℕ) (hB : 0 < B) (a : Fin n) (r : Fin (2^R)) (j : Fin (2^J)) :
    booleanWordLSBValue (k+1) ((slot κ pre prob ratio k hB r j).value (bits b a.val)) =
      if hr : r.val < κ then
        GrandNumericalFields.slotCount G P (fields n κ prob ratio) (2^k) a (⟨r.val,hr⟩,j)
      else 0 := by
  rw [value_slot_raw]
  split_ifs with hr
  · rw [source_pair G P pre prob ratio hflag hraw a r hr j]
    rfl
  · rfl
/-- Per real leaf cost; the probability program is paid again at every j. -/
def realSlotNodes (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) : ℕ :=
  prob.nodes+pre.nodes+ratio.nodes+2*(booleanWordMulProgram B).nodes+
    (booleanWordDivProgram (k+2*B)).nodes+(k+2*B)+61*B+3*b+12

def slotNodeBound (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) : ℕ :=
  prob.nodes+pre.nodes+ratio.nodes+22*B^2+63*B+20*(k+2*B)^2+6*(k+2*B)+3*b+15

theorem nodes_slot (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B)
    (r : Fin (2^R)) (j : Fin (2^J)) :
    (slot κ pre prob ratio k hB r j).nodes =
      if r.val < κ then realSlotNodes pre prob ratio k else 2 := by
  by_cases hr : r.val < κ
  · simp [slot,hr,beforeCount,nodes_run,program,Step.nodeCost,initial,GrandDAGBlock.input,realSlotNodes]
    omega
  · simp [slot,hr,initial,GrandDAGBlock.input]

theorem nodes_slot_le (κ : ℕ) (pre : Preimage b R J) (prob : GrandDAGBlock R (Fin (2*B)))
    (ratio : GrandDAGBlock (2*b) (Fin (2*B))) (k : ℕ) (hB : 0 < B)
    (r : Fin (2^R)) (j : Fin (2^J)) :
    (slot κ pre prob ratio k hB r j).nodes ≤ slotNodeBound pre prob ratio k := by
  have hm := (boolean_word_mul_resources B).1
  have hd := (boolean_word_div_resources (k+2*B)).1
  rw [nodes_slot]
  split_ifs <;> dsimp only [realSlotNodes,slotNodeBound] <;> omega
end GrandDAGCounts
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
