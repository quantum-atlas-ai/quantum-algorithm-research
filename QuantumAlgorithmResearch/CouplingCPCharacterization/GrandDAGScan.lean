import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGBuilder
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! A real append-only cleanup scanner on source DAGs. Every J-bit position
is visited, including holes and zero-probability seeds. The output on malformed
source data is the bitwise OR of all hits, not a first-match rank oracle. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open GrandDAGBlock

inductive GrandScanWire (b R J : ℕ) where
  | input (i : Fin (b+R))
  | image (i : Fin b)
  | rank (i : Fin J)
  deriving DecidableEq

namespace GrandDAGScan
variable {m b R J : ℕ}
local notation "Wire" => GrandScanWire b R J
abbrev Preimage (b R J : ℕ) := GrandDAGBlock (b+R+J) (Fin (b+1))

def initialValue (image : GrandDAGBlock (b+R) (Fin b)) (x : Reg (b+R)) : Wire → Bool
  | .input i => x i
  | .image i => image.value x i
  | .rank _ => false

def initial (image : GrandDAGBlock (b+R) (Fin b)) : GrandDAGBlock (b+R) Wire :=
  let g := ((GrandDAGBlock.input (b+R)).splice image id).push (.constant false)
  g.select fun w => match w with
    | .input i => .inl (.inl i)
    | .image i => .inl (.inr i)
    | .rank _ => .inr ()

@[simp] theorem value_initial (image : GrandDAGBlock (b+R) (Fin b)) (x : Reg (b+R)) :
    (initial (J := J) image).value x = initialValue image x := by
  funext w
  cases w <;> simp [initial, initialValue, Op.value]

@[simp] theorem nodes_initial (image : GrandDAGBlock (b+R) (Fin b)) :
    (initial (J := J) image).nodes = image.nodes+1 := by simp [initial, GrandDAGBlock.input]

def preInput (w : Wire → Bool) (j : Fin (2^J)) : Reg (b+R+J) :=
  Fin.addCases (Fin.addCases (fun i => w (.image i))
    (fun i => w (.input (Fin.natAdd b i)))) (fun bit => j.val.testBit bit.val)

def arguments (j : Fin (2^J)) : Fin (b+R+J) → (Wire ⊕ Unit) ⊕ Unit :=
  Fin.addCases (Fin.addCases (fun i => .inl (.inl (.image i)))
    (fun i => .inl (.inl (.input (Fin.natAdd b i)))))
    (fun bit => if j.val.testBit bit.val then .inr () else .inl (.inr ()))

theorem value_arguments (g : GrandDAGBlock m Wire) (x : Reg m) (j : Fin (2^J)) :
    (((g.push (.constant false)).push (.constant true)).value x ∘ arguments j) =
      preInput (g.value x) j := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun bit => ?_) i
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) k <;>
      simp [arguments, preInput]
  · cases hj : j.val.testBit bit.val <;> simp [arguments, preInput, hj, Op.value]

@[simp] theorem value_arguments_apply (g : GrandDAGBlock m Wire) (x : Reg m)
    (j : Fin (2^J)) (i : Fin (b+R+J)) :
    ((g.push (.constant false)).push (.constant true)).value x (arguments j i) =
      preInput (g.value x) j i := congrFun (value_arguments g x j) i

def hit (pre : Preimage b R J) (w : Wire → Bool) (j : Fin (2^J)) : Bool :=
  pre.value (preInput w j) 0 && (List.finRange b).all (fun bit =>
    !(pre.value (preInput w j) bit.succ ^^ w (.input (Fin.castAdd R bit))))

def hitBlock (g : GrandDAGBlock m Wire) (pre : Preimage b R J) (j : Fin (2^J)) :
    GrandDAGBlock m (Wire ⊕ Unit) :=
  let q := ((g.push (.constant false)).push (.constant true)).splice pre (arguments j)
  let e := q.equal ((List.finRange b).map fun bit =>
    (.inl (.inl (.inl (.input (Fin.castAdd R bit)))), .inr bit.succ))
  let h := e.push (.conj (.inl (.inr 0)) (.inr ()))
  h.select (Sum.elim (fun i => .inl (.inl (.inl (.inl (.inl i))))) (fun _ => .inr ()))

@[simp] theorem value_hitBlock_left (g : GrandDAGBlock m Wire)
    (pre : Preimage b R J) (j : Fin (2^J)) (x : Reg m) (i : Wire) :
    (hitBlock g pre j).value x (.inl i) = g.value x i := by
  simp [hitBlock]

@[simp] theorem value_hitBlock_right (g : GrandDAGBlock m Wire)
    (pre : Preimage b R J) (j : Fin (2^J)) (x : Reg m) :
    (hitBlock g pre j).value x (.inr ()) = hit pre (g.value x) j := by
  simp [hitBlock, Op.value, hit, List.all_map, Function.comp_def, Bool.xor_comm]

@[simp] theorem nodes_hitBlock (g : GrandDAGBlock m Wire)
    (pre : Preimage b R J) (j : Fin (2^J)) :
    (hitBlock g pre j).nodes = g.nodes+pre.nodes+3*b+4 := by
  simp [hitBlock]
  omega

def rankLoop (g : GrandDAGBlock m (Wire ⊕ Unit)) (j : Fin (2^J)) :
    List (Fin J) → GrandDAGBlock m (Wire ⊕ Unit)
  | [] => g
  | bit :: bits => rankLoop
      (if j.val.testBit bit.val then g.orAt (.inl (.rank bit)) (.inr ()) else g) j bits

@[simp] theorem value_rankLoop_hit (g : GrandDAGBlock m (Wire ⊕ Unit))
    (j : Fin (2^J)) (bits : List (Fin J)) (x : Reg m) :
    (rankLoop g j bits).value x (.inr ()) = g.value x (.inr ()) := by
  induction bits generalizing g with
  | nil => rfl
  | cons bit bits ih =>
    simp only [rankLoop, ih]
    split <;> simp [value_orAt]

theorem value_rankLoop_fixed (g : GrandDAGBlock m (Wire ⊕ Unit))
    (j : Fin (2^J)) (bits : List (Fin J)) (x : Reg m) (i : Wire)
    (hi : ∀ bit, i ≠ .rank bit) :
    (rankLoop g j bits).value x (.inl i) = g.value x (.inl i) := by
  induction bits generalizing g with
  | nil => rfl
  | cons bit bits ih =>
    simp only [rankLoop, ih]
    split <;> simp [value_orAt, hi]

theorem value_rankLoop_rank (g : GrandDAGBlock m (Wire ⊕ Unit))
    (j : Fin (2^J)) (bits : List (Fin J)) (x : Reg m) (i : Fin J) :
    (rankLoop g j bits).value x (.inl (.rank i)) =
      (g.value x (.inl (.rank i)) ||
        (g.value x (.inr ()) && j.val.testBit i.val && decide (i ∈ bits))) := by
  induction bits generalizing g with
  | nil => simp [rankLoop]
  | cons bit bits ih =>
    simp only [rankLoop, ih]
    by_cases hj : j.val.testBit bit.val = true
    · simp only [hj, ↓reduceIte, value_orAt]
      by_cases he : i = bit
      · subst bit
        cases g.value x (.inr ()) <;> simp [hj]
      · simp [he]
    · have hf : j.val.testBit bit.val = false := Bool.eq_false_iff.mpr hj
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      by_cases he : i = bit
      · subst bit; simp [hf]
      · simp [he]

theorem nodes_rankLoop (g : GrandDAGBlock m (Wire ⊕ Unit))
    (j : Fin (2^J)) (bits : List (Fin J)) :
    (rankLoop g j bits).nodes ≤ g.nodes+3*bits.length := by
  induction bits generalizing g with
  | nil => simp [rankLoop]
  | cons bit bits ih =>
    simp only [rankLoop]
    split
    · have h := ih (g.orAt (.inl (.rank bit)) (.inr ()))
      simp only [nodes_orAt] at h
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm] using h
    · exact (ih g).trans (by simp)

def step (g : GrandDAGBlock m Wire) (pre : Preimage b R J) (j : Fin (2^J)) :
    GrandDAGBlock m Wire :=
  (rankLoop (hitBlock g pre j) j (List.finRange J)).select Sum.inl

theorem value_step_input (g : GrandDAGBlock m Wire) (pre : Preimage b R J)
    (j : Fin (2^J)) (x : Reg m) (i : Fin (b+R)) :
    (step g pre j).value x (.input i) = g.value x (.input i) := by
  simp [step, value_rankLoop_fixed]

theorem value_step_image (g : GrandDAGBlock m Wire) (pre : Preimage b R J)
    (j : Fin (2^J)) (x : Reg m) (i : Fin b) :
    (step g pre j).value x (.image i) = g.value x (.image i) := by
  simp [step, value_rankLoop_fixed]

theorem value_step_rank (g : GrandDAGBlock m Wire) (pre : Preimage b R J)
    (j : Fin (2^J)) (x : Reg m) (i : Fin J) :
    (step g pre j).value x (.rank i) =
      (g.value x (.rank i) || (hit pre (g.value x) j && j.val.testBit i.val)) := by
  simp [step, value_rankLoop_rank]

theorem nodes_step (g : GrandDAGBlock m Wire) (pre : Preimage b R J)
    (j : Fin (2^J)) : (step g pre j).nodes ≤ g.nodes+(pre.nodes+3*b+4+3*J) := by
  have h := nodes_rankLoop (hitBlock g pre j) j (List.finRange J)
  simpa [step, Nat.add_assoc] using h
end GrandDAGScan
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
