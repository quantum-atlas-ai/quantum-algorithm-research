import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGScanner
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandCleanupRegisters
import QuantumAlgorithmResearch.CouplingCPCharacterization.WeightedGrandSlots
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContextData
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Classical source contracts identify the actual append-only scanner with
the original grand source. Contracts concern only primitive image, flag and
valid raw values, and cover all 2^J positions and all seeds, including zero
probability. No rank oracle or quantum output/cost certificate is an input. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open GrandDAGBlock
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped BigOperators
namespace GrandDAGScan
variable {n κ b R J : ℕ} {S : CouplingSource (Fin n)}

def bits (b v : ℕ) : Reg b := fun i => v.testBit i.val

def stateSeed (x : Fin n) (r : Fin κ) : Reg (b+R) :=
  Fin.addCases (bits b x.val) (bits R r.val)

def sourcePreInput (a : Fin n) (r : Fin κ) (j : Fin (2^J)) : Reg (b+R+J) :=
  Fin.addCases (stateSeed a r) (bits J j.val)

structure Matches (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
    (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J) : Prop where
  state_capacity : n ≤ 2^b
  seed_capacity : κ ≤ 2^R
  image_value : ∀ r x i, image.value (stateSeed x r) i = bits b (G.image r x).val i
  pre_flag : ∀ a r j, pre.value (sourcePreInput a r j) 0 = (P.lookup a r j).isSome
  pre_raw : ∀ a r j x, P.lookup a r j = some x →
    ∀ i, pre.value (sourcePreInput a r j) i.succ = bits b x.val i

/-- Primitive data contracts independent of any completeness condition.
Soundness and uniqueness are supplied separately when a returned slot is
consumed. In particular valid zero-probability slots remain in scope. -/
structure MatchesLookup (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2^J) → Option (Fin n))
    (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J) : Prop where
  state_capacity : n ≤ 2^b
  seed_capacity : κ ≤ 2^R
  image_value : ∀ r x i, image.value (stateSeed x r) i = bits b (G.image r x).val i
  pre_flag : ∀ a r j, pre.value (sourcePreInput a r j) 0 = (lookup a r j).isSome
  pre_raw : ∀ a r j x, lookup a r j = some x →
    ∀ i, pre.value (sourcePreInput a r j) i.succ = bits b x.val i

def Matches.toLookup {G : GrandRepresentation S κ} {P : GrandSlots G (2^J)}
    {image : GrandDAGBlock (b+R) (Fin b)} {pre : Preimage b R J}
    (h : Matches G P image pre) : MatchesLookup G P.lookup image pre where
  state_capacity := h.state_capacity
  seed_capacity := h.seed_capacity
  image_value := h.image_value
  pre_flag := h.pre_flag
  pre_raw := h.pre_raw

private theorem bits_injective (hN : n ≤ 2^b) (x y : Fin n)
    (h : bits b x.val = bits b y.val) : x = y := by
  have he : grandEncode b x = grandEncode b y := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa only [grandEncode, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, bits]
      using congrFun h ⟨i,hi⟩
  have hd := congrArg (grandDecode n) he
  simpa only [grandDecode_encode b hN, Option.some.injEq] using hd

private theorem not_xor_true (u v : Bool) : (!(u ^^ v)) = true ↔ u=v := by
  cases u <;> cases v <;> decide

private theorem equal_bits (hN : n ≤ 2^b) (x y : Fin n) :
    (List.finRange b).all (fun i => !(bits b x.val i ^^ bits b y.val i)) = decide (x=y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_finRange, true_implies, not_xor_true,
    decide_eq_true_eq]
  constructor
  · intro h
    exact bits_injective hN x y (funext h)
  · intro h
    subst y
    intro i
    rfl

theorem preInput_matches_lookup (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2^J) → Option (Fin n))
    (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)
    (h : MatchesLookup G lookup image pre) (r : Fin κ) (x : Fin n) (j : Fin (2^J)) :
    preInput (initialValue image (stateSeed x r)) j = sourcePreInput (G.image r x) r j := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun _ => by simp [preInput,sourcePreInput,bits]) i
  refine Fin.addCases (fun t => ?_) (fun t => ?_) k
  · simpa only [preInput,initialValue,sourcePreInput,Fin.addCases_left,stateSeed]
      using h.image_value r x t
  · simp [preInput,initialValue,sourcePreInput,stateSeed]

/-- The same actual scanner hit predicate depends only on the lookup data. -/
theorem hit_matches_lookup (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2^J) → Option (Fin n))
    (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)
    (h : MatchesLookup G lookup image pre) (r : Fin κ) (x : Fin n) (j : Fin (2^J)) :
    hit pre (initialValue image (stateSeed x r)) j =
      decide (lookup (G.image r x) r j=some x) := by
  unfold hit
  rw [preInput_matches_lookup G lookup image pre h r x j,h.pre_flag]
  cases hv : lookup (G.image r x) r j with
  | none => simp
  | some y =>
    have hr := h.pre_raw (G.image r x) r j y hv
    simp only [Option.isSome_some,Bool.true_and,hr]
    simpa only [initialValue,stateSeed,Fin.addCases_left,Option.some.injEq]
      using equal_bits h.state_capacity y x

/-- A returned sound slot has a unique rank even for a zero-probability seed.
No completeness premise is used by this scanner identity. -/
theorem scanBit_of_lookup_partial (G : GrandRepresentation S κ)
    (P : PartialGrandSlots G (2^J)) (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)
    (h : MatchesLookup G P.lookup image pre) (a : Fin n) (r : Fin κ)
    (j : Fin (2^J)) (x : Fin n) (hj : P.lookup a r j=some x) (bit : Fin J) :
    scanBit image pre (stateSeed x r) bit=j.val.testBit bit.val := by
  have hx := P.sound a r j x hj
  apply Bool.eq_iff_iff.mpr
  simp only [scanBit,hit_matches_lookup G P.lookup image pre h,List.any_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,List.mem_finRange,true_and]
  constructor
  · rintro ⟨k,hk,hb⟩
    rw [hx] at hk
    have he := P.nodup a r k j x hk hj
    simpa only [he] using hb
  · intro hb
    exact ⟨j,by simpa only [hx] using hj,hb⟩

theorem output_clear_partial (G : GrandRepresentation S κ)
    (P : PartialGrandSlots G (2^J)) (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)
    (h : MatchesLookup G P.lookup image pre) (a : Fin n) (r : Fin κ)
    (j : Fin (2^J)) (x : Fin n) (hj : P.lookup a r j=some x) :
    outputValue image pre (stateSeed x r)
      (Fin.addCases (bits b a.val) (bits J j.val))=(fun _ => false) := by
  funext i
  refine Fin.addCases (fun bit => ?_) (fun bit => ?_) i
  · have hx := P.sound a r j x hj
    simp [outputValue,h.image_value,hx]
  · simp [outputValue,scanBit_of_lookup_partial G P image pre h a r j x hj,bits]

/-- Actual paid scanner action on every returned partial slot, with arbitrary
outside background and no assumption on its seed's original probability. -/
theorem source_code_cleanup_partial (G : GrandRepresentation S κ)
    (P : PartialGrandSlots G (2^J)) (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)
    (h : MatchesLookup G P.lookup image pre) {L : ℕ}
    (e : Fin (b+R+(block image pre).nodes+(b+J)) ↪ Fin L)
    (background : Reg L) (a : Fin n) (r : Fin κ) (j : Fin (2^J)) (x : Fin n)
    (hj : P.lookup a r j=some x) :
    ApplyGate (finiteCodeWordMatrix L
      (grandBooleanCode (block image pre).graph (block image pre).out e))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e background (booleanDAGInput (b+R)
        (block image pre).nodes (b+J) (stateSeed x r)
        (Fin.addCases (bits b a.val) (bits J j.val))))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e background (booleanDAGInput (b+R)
        (block image pre).nodes (b+J) (stateSeed x r) (fun _ => false))) := by
  simpa only [output_clear_partial G P image pre h a r j x hj] using
    code_basis image pre e background (stateSeed x r)
      (Fin.addCases (bits b a.val) (bits J j.val))

variable (G : GrandRepresentation S κ) (P : GrandSlots G (2^J))
variable (image : GrandDAGBlock (b+R) (Fin b)) (pre : Preimage b R J)
variable (h : Matches G P image pre)
include h

theorem preInput_matches (r : Fin κ) (x : Fin n) (j : Fin (2^J)) :
    preInput (initialValue image (stateSeed x r)) j = sourcePreInput (G.image r x) r j := by
  exact preInput_matches_lookup G P.lookup image pre h.toLookup r x j

/-- Flag plus valid raw value contracts derive the complete hit predicate.
Invalid raw garbage is unconstrained and cannot create a hit. -/
theorem hit_matches (r : Fin κ) (x : Fin n) (j : Fin (2^J)) :
    hit pre (initialValue image (stateSeed x r)) j =
      decide (P.lookup (G.image r x) r j = some x) := by
  exact hit_matches_lookup G P.lookup image pre h.toLookup r x j

theorem scanBit_of_lookup (a : Fin n) (r : Fin κ) (j : Fin (2^J)) (x : Fin n)
    (hj : P.lookup a r j = some x) (bit : Fin J) :
    scanBit image pre (stateSeed x r) bit = j.val.testBit bit.val := by
  have he : scanBit image pre (stateSeed x r) bit =
      GrandSlots.rankScanBit G P r x bit.val := by
    simp only [scanBit, GrandSlots.rankScanBit, hit_matches G P image pre h]
  rw [he]
  exact rankScanBit_of_lookup G P a r j x hj bit.val

def oldRank (a : Fin n) (j : Fin (2^J)) : Reg (b+J) :=
  Fin.addCases (bits b a.val) (bits J j.val)

theorem output_clear (a : Fin n) (r : Fin κ) (j : Fin (2^J)) (x : Fin n)
    (hj : P.lookup a r j = some x) :
    outputValue image pre (stateSeed x r) (oldRank a j) = (fun _ => false) := by
  funext i
  refine Fin.addCases (fun bit => ?_) (fun bit => ?_) i
  · have hx := P.sound a r j x hj
    simp [outputValue, oldRank, h.image_value, hx]
  · simp [outputValue, oldRank, scanBit_of_lookup G P image pre h a r j x hj, bits]

/-- A real finite-code cleanup of the original source on valid support.
Old a and position become zero with phase +1; x/seed, arbitrary physical
outside data and the clean node workspace are preserved. -/
theorem source_code_cleanup {L : ℕ}
    (e : Fin (b+R+(block image pre).nodes+(b+J)) ↪ Fin L)
    (background : Reg L) (a : Fin n) (r : Fin κ) (j : Fin (2^J)) (x : Fin n)
    (hj : P.lookup a r j = some x) :
    ApplyGate (finiteCodeWordMatrix L
      (grandBooleanCode (block image pre).graph (block image pre).out e))
      (Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e background (booleanDAGInput (b+R)
        (block image pre).nodes (b+J) (stateSeed x r) (oldRank a j)))) =
      Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e background (booleanDAGInput (b+R)
        (block image pre).nodes (b+J) (stateSeed x r) (fun _ => false))) := by
  simpa only [output_clear G P image pre h a r j x hj] using
    code_basis image pre e background (stateSeed x r) (oldRank a j)

/-- Arbitrary complex amplitudes, labels and coherent outside/reference
families consume the identical source word, without a probability premise. -/
theorem source_code_cleanup_coherent {L : ℕ}
    (e : Fin (b+R+(block image pre).nodes+(b+J)) ↪ Fin L)
    (T : Type) [Fintype T] (background : T → Reg L) (amplitude : T → ℂ)
    (a : T → Fin n) (r : T → Fin κ) (j : T → Fin (2^J)) (x : T → Fin n)
    (hj : ∀ t, P.lookup (a t) (r t) (j t) = some (x t)) :
    ApplyGate (finiteCodeWordMatrix L
      (grandBooleanCode (block image pre).graph (block image pre).out e))
      (∑ t, amplitude t • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (background t)
        (booleanDAGInput (b+R) (block image pre).nodes (b+J)
          (stateSeed (x t) (r t)) (oldRank (a t) (j t))))) =
      ∑ t, amplitude t • Qatlib.Foundations.PureStateMath.Ket (wireContextExtend e (background t)
        (booleanDAGInput (b+R) (block image pre).nodes (b+J)
          (stateSeed (x t) (r t)) (fun _ => false))) := by
  classical
  simp only [ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul]
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (fun v => amplitude t • v)
    (source_code_cleanup G P image pre h e (background t) (a t) (r t) (j t) (x t) (hj t))

end GrandDAGScan
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
