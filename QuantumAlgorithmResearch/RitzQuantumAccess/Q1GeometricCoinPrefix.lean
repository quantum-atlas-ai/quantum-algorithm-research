import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGDivider
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-!
# Actual shared prefix predicates for uniform coin blocks

The input consists of `m` consecutive `b`-bit blocks. A shared OR kernel reads
each block once, then one AND extends the preceding prefix. The output has
`m+1` bits, including the true empty prefix. The complete compute/copy/uncompute
word XORs these predicates into arbitrary output bits and restores graph work.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.GeometricCoinPrefix
open Qatlib Matrix
open scoped Classical BigOperators
set_option autoImplicit false

def coinWire (m b i : ℕ) (hi : i < m) (j : Fin b) : Fin (m*b) :=
  ⟨i*b+j.val,by
    have hj := j.isLt
    have hmul := Nat.mul_le_mul_right b (Nat.succ_le_iff.mpr hi)
    simp only [Nat.succ_mul] at hmul
    omega⟩

/-- Outside the declared blocks the total auxiliary definition returns zero. -/
def block (m b i : ℕ) (x : Reg (m*b)) : Reg b := fun j =>
  if hi : i < m then x (coinWire m b i hi j) else false

def live (m b i : ℕ) (x : Reg (m*b)) : Bool :=
  decide (0 < booleanWordLSBValue b (block m b i x))

def «prefix» (m b : ℕ) (x : Reg (m*b)) : ℕ → Bool
  | 0 => true
  | i+1 => «prefix» m b x i && live m b i x

theorem lsb_zero_iff (b : ℕ) (x : Reg b) :
    booleanWordLSBValue b x=0 ↔ x=(fun _ => false) := by
  constructor
  · intro h
    funext j
    cases hj : x j
    · rfl
    · have ht : (if x j then 1 else 0)*(2:ℕ)^j.val ≤ booleanWordLSBValue b x := by
        rw [boolean_word_lsb_value]
        exact Finset.single_le_sum (f := fun i : Fin b => (if x i then 1 else 0)*(2:ℕ)^i.val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hp := Nat.two_pow_pos j.val
      simp only [hj,ite_true,one_mul,h] at ht
      omega
  · rintro rfl
    simp [boolean_word_lsb_value]

theorem live_eq_nonzero (m b i : ℕ) (x : Reg (m*b)) :
    live m b i x=decide (block m b i x≠(fun _ => false)) := by
  apply Bool.decide_congr
  simp only [Nat.pos_iff_ne_zero,ne_eq,lsb_zero_iff]

theorem prefix_true_iff (m b : ℕ) (x : Reg (m*b)) (i : ℕ) :
    «prefix» m b x i=true ↔ ∀ k < i, live m b k x=true := by
  induction i with
  | zero => simp [«prefix»]
  | succ i ih =>
    rw [«prefix»,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,hlast⟩ k hk
      by_cases hki : k < i
      · exact h k hki
      · have he : k=i := by omega
        simpa only [he] using hlast
    · intro h
      exact ⟨fun k hk => h k (by omega),h i (by omega)⟩

def initial (M : ℕ) : BooleanDAGWord M 1 :=
  ⟨2, (.snoc (.snoc .nil (.constant false)) (.constant true)),
    (fun _ => ⟨M+1,by omega⟩),⟨M,by omega⟩⟩

def source {m b i : ℕ} (hi : i < m) (p : BooleanDAGWord (m*b) (i+1)) :
    Fin (2*b) → Fin (m*b+p.nodes) := fun j =>
  if hj : j.val < b then p.zero
  else Fin.castLE (Nat.le_add_right _ _) (coinWire m b i hi ⟨j.val-b,by
    have := j.isLt; omega⟩)

def round {m b i : ℕ} (hi : i < m) (p : BooleanDAGWord (m*b) (i+1)) :
    BooleanDAGWord (m*b) (i+1+1) :=
  let r := source hi p
  let g := booleanDAGSplice p.graph r (booleanWordDivStart b).graph
  let old : Fin (m*b+(p.nodes+(3*b+1))) :=
    Fin.castLE (by omega) (p.output (Fin.last i))
  let nz : Fin (m*b+(p.nodes+(3*b+1))) :=
    booleanSpliceSource r (booleanWordDivStart b).nonzero
  ⟨p.nodes+(3*b+1)+1,g.snoc (.conj old nz),
    Fin.lastCases (Fin.last (m*b+(p.nodes+(3*b+1))))
      (fun j => (Fin.castLE (by change m*b+p.nodes ≤ m*b+(p.nodes+(3*b+1)); omega)
        (p.output j)).castSucc),
    (Fin.castLE (by change m*b+p.nodes ≤ m*b+(p.nodes+(3*b+1)); omega) p.zero).castSucc⟩

def «partial» (m b : ℕ) : (i : ℕ) → i ≤ m → BooleanDAGWord (m*b) (i+1)
  | 0, _ => initial (m*b)
  | i+1, hi => round (by omega) («partial» m b i (by omega))

def program (m b : ℕ) : BooleanDAGWord (m*b) (m+1) := «partial» m b m le_rfl

def result {M O : ℕ} (p : BooleanDAGWord M O) (x : Reg M) : Reg O :=
  fun j => booleanDAGValue p.graph x (p.output j)

private theorem input_value {M K : ℕ} (g : BooleanDAG M K) (x : Reg M) (j : Fin M) :
    booleanDAGValue g x (Fin.castLE (Nat.le_add_right _ _) j)=x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    have he : (Fin.castLE (Nat.le_add_right M (n+1)) j : Fin (M+(n+1)))=
        (Fin.castLE (Nat.le_add_right M n) j).castSucc := Fin.ext rfl
    rw [he]
    simpa only [booleanDAGValue,Fin.lastCases_castSucc] using ih

private theorem snoc_old {M K : ℕ} (g : BooleanDAG M K) (node : BooleanNode (M+K))
    (x : Reg M) (j : Fin (M+K)) :
    booleanDAGValue (g.snoc node) x j.castSucc=booleanDAGValue g x j := by
  simp only [booleanDAGValue,Fin.lastCases_castSucc]

theorem round_old {m b i : ℕ} (hi : i < m) (p : BooleanDAGWord (m*b) (i+1))
    (x : Reg (m*b)) (j : Fin (i+1)) :
    result (round hi p) x j.castSucc=result p x j := by
  simp only [result,round,Fin.lastCases_castSucc]
  exact (snoc_old (M := m*b) (K := p.nodes+(3*b+1)) _ _ x _).trans
    (boolean_dag_splice_prefix p.graph (source hi p) (booleanWordDivStart b).graph x (p.output j))

theorem round_zero {m b i : ℕ} (hi : i < m) (p : BooleanDAGWord (m*b) (i+1))
    (x : Reg (m*b)) :
    booleanDAGValue (round hi p).graph x (round hi p).zero=
      booleanDAGValue p.graph x p.zero := by
  simp only [round]
  exact (snoc_old (M := m*b) (K := p.nodes+(3*b+1)) _ _ x _).trans
    (boolean_dag_splice_prefix p.graph (source hi p) (booleanWordDivStart b).graph x p.zero)

private theorem source_right {m b i : ℕ} (hi : i < m) (p : BooleanDAGWord (m*b) (i+1))
    (x : Reg (m*b)) :
    booleanWordAdderRight b (fun j => booleanDAGValue p.graph x (source hi p j))=
      block m b i x := by
  funext j
  simp only [booleanWordAdderRight,source,block,dite_eq_left hi]
  rw [dite_eq_right (by omega),input_value]
  congr 1
  apply Fin.ext
  simp only [coinWire,Nat.add_sub_cancel_left]

theorem round_last {m b i : ℕ} (hi : i < m) (p : BooleanDAGWord (m*b) (i+1))
    (x : Reg (m*b)) :
    result (round hi p) x (Fin.last (i+1))=
      (result p x (Fin.last i) && live m b i x) := by
  simp only [result,round,Fin.lastCases_last,booleanDAGValue,booleanNodeValue]
  refine (Fin.lastCases_last (n := m*b+(p.nodes+(3*b+1)))
    (motive := fun _ => Bool) (last := _) (cast := _)).trans ?_
  apply congrArg₂ Bool.and
  · exact boolean_dag_splice_prefix p.graph (source hi p) (booleanWordDivStart b).graph x
      (p.output (Fin.last i))
  · refine (boolean_dag_splice_value p.graph (source hi p)
      (booleanWordDivStart b).graph x (booleanWordDivStart b).nonzero).trans ?_
    have h := (boolean_word_div_prefix b 0 (Nat.zero_le b)
      (fun j => booleanDAGValue p.graph x (source hi p j))).2.1
    change booleanDAGValue (booleanWordDivStart b).graph
      (fun j => booleanDAGValue p.graph x (source hi p j)) (booleanWordDivStart b).nonzero=
        decide (0 < booleanWordLSBValue b (booleanWordAdderRight b
          (fun j => booleanDAGValue p.graph x (source hi p j)))) at h
    simpa only [source_right,live] using h

theorem partial_value (m b i : ℕ) (hi : i ≤ m) (x : Reg (m*b)) (j : Fin (i+1)) :
    result («partial» m b i hi) x j=«prefix» m b x j.val := by
  induction i with
  | zero =>
    have hj : j=0 := Fin.ext (by have := j.isLt; omega)
    subst j
    change Fin.lastCases true (Fin.lastCases false x) (Fin.last (m*b+1))=true
    rw [Fin.lastCases_last]
  | succ i ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [«partial»,round_last,ih (by omega)]
      rfl
    · rw [«partial»,round_old,ih (by omega)]
      rfl

/-- Every output is the conjunction of the block predicates actually read. -/
theorem value (m b : ℕ) (x : Reg (m*b)) (j : Fin (m+1)) :
    result (program m b) x j=«prefix» m b x j.val := partial_value m b m le_rfl x j

theorem partial_zero (m b i : ℕ) (hi : i ≤ m) (x : Reg (m*b)) :
    booleanDAGValue («partial» m b i hi).graph x («partial» m b i hi).zero=false := by
  induction i with
  | zero =>
    change Fin.lastCases true (Fin.lastCases false x) (Fin.last (m*b)).castSucc=false
    rw [Fin.lastCases_castSucc,Fin.lastCases_last]
  | succ i ih => rw [«partial»,round_zero,ih (by omega)]

theorem zero_value (m b : ℕ) (x : Reg (m*b)) :
    booleanDAGValue (program m b).graph x (program m b).zero=false :=
  partial_zero m b m le_rfl x

theorem partial_nodes (m b i : ℕ) (hi : i ≤ m) :
    («partial» m b i hi).nodes=2+i*(3*b+2) := by
  induction i with
  | zero => simp [«partial»,initial]
  | succ i ih =>
    simp only [«partial»,round]
    rw [ih (by omega)]
    simp only [Nat.succ_mul]
    omega

theorem nodes (m b : ℕ) : (program m b).nodes=2+m*(3*b+2) := partial_nodes m b m le_rfl

/-- The empty prefix is true even for an empty coin or empty selector register. -/
theorem empty_prefix (m b : ℕ) (x : Reg (m*b)) : result (program m b) x 0=true := by
  rw [value]
  rfl

theorem zero_width_live (m i : ℕ) (x : Reg (m*0)) : live m 0 i x=false := by
  simp [live,boolean_word_lsb_value]

theorem zero_width_prefix (m i : ℕ) (x : Reg (m*0)) : «prefix» m 0 x (i+1)=false := by
  simp [«prefix»,zero_width_live]

/-- These are the real reversible gates, not a supplied predicate oracle. -/
noncomputable def steps (m b : ℕ) :=
  booleanDAGSteps (program m b).graph (program m b).output

theorem resources (m b : ℕ) :
    reflectionLegal (steps m b) ∧
      (steps m b).length≤30*(2+m*(3*b+2))+(m+1) ∧
      QueryCount (reflectionCompile (steps m b))=0 ∧
      GateCount (reflectionCompile (steps m b))=(steps m b).length ∧
      reflectionProgramMatrix (steps m b) ∈
        Matrix.unitaryGroup (Reg (m*b+(program m b).nodes+(m+1))) ℂ := by
  have h := boolean_dag_resources (program m b).graph (program m b).output
  refine ⟨h.1,?_,h.2.2.1,h.2.2.2,reflectionProgramMatrix_unitary _ h.1⟩
  simpa only [steps, nodes] using h.2.1

/-- Full XOR readback preserves all original coin bits and restores every
graph-work bit; the output bank may initially be dirty. -/
theorem basis (m b : ℕ) (x : Reg (m*b)) (y : Reg (m+1)) :
    Run 1 (reflectionCompile (steps m b))
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (m*b) (program m b).nodes (m+1) x y))=
      Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput (m*b) (program m b).nodes (m+1) x
        (fun j => y j ^^ «prefix» m b x j.val)) := by
  have h := boolean_dag_basis (program m b).graph (program m b).output x y
  have hout : booleanDAGOutput (program m b).graph (program m b).output x y=
      (fun j => y j ^^ «prefix» m b x j.val) := by
    funext j
    change (y j ^^ result (program m b) x j)=(y j ^^ «prefix» m b x j.val)
    rw [value]
  simpa only [steps,hout] using h

end QuantumAlgorithmResearch.RitzQuantumAccess.GeometricCoinPrefix
