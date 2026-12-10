module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.BooleanNative
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGDivider
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

Public word arithmetic for the seed conversion. The packed word is
division's dividend. Its quotient preserves the vertex and its
remainder supplies the label; multiplication followed by addition
reconstructs the packed address to erase the old word.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PackedArithmetic

open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath (Reg)
open scoped BigOperators

/-- Collect either input bank in the original two-word layout. -/
def first (w : ℕ) (j : Fin w) : Fin (3*w) := ⟨j.val,by have := j.isLt; omega⟩
def second (w : ℕ) (j : Fin w) : Fin (3*w) := ⟨w+j.val,by have := j.isLt; omega⟩
def third (w : ℕ) (j : Fin w) : Fin (3*w) := ⟨2*w+j.val,by have := j.isLt; omega⟩

abbrev mulNodes (w : ℕ) : ℕ := 0+(booleanWordMulProgram w).nodes

/-- Three input banks contain the quotient, the public divisor and
    the remainder. The product is appended using only the first two. -/
def mulGraph (w : ℕ) : BooleanDAG (3*w) (mulNodes w) :=
  booleanDAGSplice (.nil : BooleanDAG (3*w) 0) (fun j => Fin.castLE (by omega) j)
    (booleanWordMulProgram w).graph

def mulLow (w : ℕ) (j : Fin w) : Fin (3*w+mulNodes w) :=
  booleanSpliceSource (fun i : Fin (2*w) => Fin.castLE (by omega : 2*w ≤ 3*w+0) i)
    (booleanWordMulSelect w ⟨j.val,by have := j.isLt; omega⟩)

def remWord (w : ℕ) (j : Fin w) : Fin (3*w+mulNodes w) :=
  Fin.castLE (by omega) (third w j)

def joinGraph (w : ℕ) : BooleanDAG (3*w) (mulNodes w+(5*w+1)) :=
  booleanDAGAppendAdder (mulGraph w) w (mulLow w) (remWord w)

def joinSelect (w : ℕ) (j : Fin w) :
    Fin (3*w+(mulNodes w+(5*w+1))) :=
  booleanDAGAppendAdderSelect w (mulLow w) (remWord w) ⟨j.val,by have := j.isLt; omega⟩

def divNodes (w : ℕ) : ℕ := (booleanWordDivProgram w).nodes+w
def joinNodes (w : ℕ) : ℕ := mulNodes w+(5*w+1)

/-- Select two width-w words from the full divider output. The upper
    remainder bits are provably zero for a width-w divisor. -/
def divSelect (w : ℕ) (j : Fin (2*w)) : Fin (2*w+divNodes w) :=
  booleanWordDivSelect w ⟨j.val,by have := j.isLt; omega⟩

def splitWord (w : ℕ) : List BooleanNative.Gate :=
  BooleanNative.compile (booleanWordDivDAG w) (divSelect w)

def joinWord (w : ℕ) : List BooleanNative.Gate :=
  BooleanNative.compile (joinGraph w) (joinSelect w)

/-- True gate counts for the reversible divider and joiner, including
    copying out results and uncomputing every intermediate wire. -/
theorem arithmetic_length (w : ℕ) :
    (splitWord w).length ≤ 80*w^2+26*w+4 ∧ (joinWord w).length ≤ 44*w^2+25*w+8 := by
  have hd := (boolean_word_div_resources w).1
  have hm := (boolean_word_mul_resources w).1
  have ds := BooleanNative.compile_length (booleanWordDivDAG w) (divSelect w)
  have js := BooleanNative.compile_length (joinGraph w) (joinSelect w)
  change (splitWord w).length ≤ 4*divNodes w+2*w at ds
  change (joinWord w).length ≤ 4*joinNodes w+w at js
  unfold divNodes at ds
  unfold joinNodes mulNodes at js
  exact ⟨by nlinarith,by nlinarith⟩

/-- Exact scratch peaks of the two public arithmetic passes. -/
theorem arithmetic_space (w : ℕ) :
    2*w+divNodes w+2*w ≤ 20*w^2+10*w+1 ∧
      3*w+joinNodes w+w ≤ 11*w^2+10*w+2 := by
  have hd := (boolean_word_div_resources w).1
  have hm := (boolean_word_mul_resources w).1
  unfold divNodes joinNodes mulNodes
  exact ⟨by nlinarith,by nlinarith⟩

/-- Every width-w bit vector fits its natural-number address interval. -/
theorem value_lt (k : ℕ) (x : Reg k) : booleanWordLSBValue k x < 2^k := by
  induction k with
  | zero => simp [boolean_word_lsb_value]
  | succ k ih =>
    have hr := ih (fun i => x i.castSucc)
    rw [boolean_word_lsb_value,Fin.sum_univ_castSucc,pow_succ]
    rw [boolean_word_lsb_value] at hr
    simp only [Fin.val_castSucc,Fin.val_last] at *
    split <;> omega

/-- The numerical interpretation identifies every bit, including
    leading zeros. -/
theorem value_injective (k : ℕ) : Function.Injective (booleanWordLSBValue k) := by
  induction k with
  | zero => intro x y _; funext j; exact Fin.elim0 j
  | succ k ih =>
    intro x y he
    let xl := fun j : Fin k => x j.castSucc
    let yl := fun j : Fin k => y j.castSucc
    let X := booleanWordLSBValue k xl
    let Y := booleanWordLSBValue k yl
    have hx := value_lt k xl
    have hy := value_lt k yl
    have h : X+(if x (Fin.last k) then 1 else 0)*2^k =
        Y+(if y (Fin.last k) then 1 else 0)*2^k := by
      simpa only [boolean_word_lsb_value,Fin.sum_univ_castSucc,Fin.val_last,Fin.val_castSucc,X,Y,xl,yl]
        using he
    have hm : x (Fin.last k) = y (Fin.last k) := by
      cases hb : x (Fin.last k) <;> cases hc : y (Fin.last k) <;> simp [hb,hc] at h ⊢ <;> omega
    rw [hm] at h
    have hxy : xl = yl := ih (Nat.add_right_cancel h)
    funext j
    refine Fin.lastCases hm (fun i => ?_) j
    exact congrFun hxy i

/-- The executable bit expansion reconstructs the input modulo the
    register capacity. -/
theorem value_testBit (k n : ℕ) :
    booleanWordLSBValue k (fun i => n.testBit i.val) = n%2^k := by
  induction k with
  | zero => simp [boolean_word_lsb_value,Nat.mod_one]
  | succ k ih =>
    rw [boolean_word_lsb_value,Fin.sum_univ_castSucc,Nat.mod_pow_succ]
    rw [boolean_word_lsb_value] at ih
    simp only [Fin.val_last,Fin.val_castSucc]
    have ht : n.testBit k = decide (n/2^k%2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    have hmod : (n / 2^k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hu : (if n.testBit k then 1 else 0) = n/2^k%2 := by
      simp only [ht,decide_eq_true_eq]
      split <;> omega
    rw [ih,hu,Nat.mul_comm (n/2^k%2)]

/-- Reading all low bits of a word gives its value modulo that width. -/
theorem low_value (w h : ℕ) (a : Reg (w+h)) :
    booleanWordLSBValue w (fun j => a (Fin.castAdd h j)) =
      booleanWordLSBValue (w+h) a % 2^w := by
  conv_rhs => rw [boolean_word_lsb_value,Fin.sum_univ_add]
  have factor : (∑ j : Fin h, (if a (Fin.natAdd w j) then 1 else 0) *
      2^(Fin.natAdd w j).val) =
      (∑ j : Fin h, (if a (Fin.natAdd w j) then 1 else 0) * 2^j.val) * 2^w := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.val_natAdd,pow_add]
    ring
  have hl : (∑ j : Fin w, (if a (Fin.castAdd h j) then 1 else 0)*2^(Fin.castAdd h j).val) =
      booleanWordLSBValue w (fun j => a (Fin.castAdd h j)) := by
    rw [boolean_word_lsb_value]
    rfl
  rw [hl,factor,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (value_lt _ _)]

/-- Numeric correctness of the compact output selection from the
    emitted divider. It uses no table of possible seeds. -/
theorem split_value (w : ℕ) (a b : Reg w) :
    let f := fun j => booleanDAGValue (booleanWordDivDAG w) (booleanWordAdderInput w a b)
      (divSelect w j)
    booleanWordLSBValue w (fun j => f ⟨j.val,by have := j.isLt; omega⟩) =
        booleanWordLSBValue w a / booleanWordLSBValue w b ∧
      booleanWordLSBValue w (fun j => f ⟨w+j.val,by have := j.isLt; omega⟩) =
        (booleanWordLSBValue w a % booleanWordLSBValue w b) % 2^w := by
  dsimp only
  obtain ⟨hq,hr⟩ := boolean_word_div_value w a b
  refine ⟨hq,?_⟩
  have h := low_value w w (fun i => booleanWordDivRemainder w a b ⟨i.val,by have := i.isLt; omega⟩)
  have h' : booleanWordLSBValue (w+w)
      (fun i => booleanWordDivRemainder w a b ⟨i.val,by have := i.isLt; omega⟩) =
      booleanWordLSBValue (2*w) (booleanWordDivRemainder w a b) := by
    rw [boolean_word_lsb_value,boolean_word_lsb_value]
    exact Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
  rw [h',hr] at h
  exact h

/-- Interpret the joiner's three input banks and report the low output
    word, in the original packed address width. -/
theorem join_value (w : ℕ) (x : Reg (3*w)) :
    booleanWordLSBValue w (fun j => booleanDAGValue (joinGraph w) x (joinSelect w j)) =
      ((booleanWordLSBValue w (fun j => x (first w j)) *
        booleanWordLSBValue w (fun j => x (second w j))) +
        booleanWordLSBValue w (fun j => x (third w j))) % 2^w := by
  let a := fun j : Fin w => x (first w j)
  let b := fun j : Fin w => x (second w j)
  let r := fun j : Fin w => x (third w j)
  have hxr : ∀ j : Fin w, booleanDAGValue (mulGraph w) x (remWord w j) = r j := by
    intro j
    exact boolean_dag_splice_prefix (.nil : BooleanDAG (3*w) 0)
      (fun i : Fin (2*w) => Fin.castLE (by omega : 2*w ≤ 3*w+0) i)
      (booleanWordMulProgram w).graph x (third w j)
  have hxm : ∀ j : Fin w, booleanDAGValue (mulGraph w) x (mulLow w j) =
      booleanWordMulResult w a b ⟨j.val,by have := j.isLt; omega⟩ := by
    intro j
    unfold mulGraph mulLow
    rw [boolean_dag_splice_value]
    unfold booleanWordMulResult
    congr 2
    funext i
    unfold booleanWordAdderInput
    split
    · rfl
    · rename_i hi
      change x (Fin.castLE _ i) = x (second w ⟨i.val-w,by have := i.isLt; omega⟩)
      congr 1
      apply Fin.ext
      change i.val = w+(i.val-w)
      omega
  have hmul' : booleanWordLSBValue (w+w)
      (fun i => booleanWordMulResult w a b ⟨i.val,by have := i.isLt; omega⟩) =
      booleanWordLSBValue (2*w) (booleanWordMulResult w a b) := by
    rw [boolean_word_lsb_value,boolean_word_lsb_value]
    exact Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
  have hmul'': booleanWordLSBValue w (fun j => booleanDAGValue (mulGraph w) x (mulLow w j)) =
      (booleanWordLSBValue w a * booleanWordLSBValue w b) % 2^w := by
    simp only [hxm]
    have hh := low_value w w
      (fun i => booleanWordMulResult w a b ⟨i.val,by have := i.isLt; omega⟩)
    rw [hmul',boolean_word_mul_value] at hh
    exact hh
  have h := low_value w 1 (fun j => booleanDAGValue (joinGraph w) x
    (booleanDAGAppendAdderSelect w (mulLow w) (remWord w) j))
  have ha := boolean_dag_append_adder_value (mulGraph w) w (mulLow w) (remWord w) x
  change booleanWordLSBValue (w+1) (fun j => booleanDAGValue (joinGraph w) x
    (booleanDAGAppendAdderSelect w (mulLow w) (remWord w) j)) = _ at ha
  rw [ha,hmul''] at h
  simp only [hxr] at h
  change _ = _
  rw [show (fun j => booleanDAGValue (joinGraph w) x (joinSelect w j)) =
    (fun j : Fin w => booleanDAGValue (joinGraph w) x
      (booleanDAGAppendAdderSelect w (mulLow w) (remWord w) (Fin.castAdd 1 j))) by rfl, h]
  exact Nat.mod_add_mod _ _ _

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PackedArithmetic
