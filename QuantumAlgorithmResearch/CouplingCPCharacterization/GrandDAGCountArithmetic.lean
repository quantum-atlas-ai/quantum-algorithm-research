import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGBuilder
import Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteLaws
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplier
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGDivider
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSignedAddition
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSelectFourData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGConditionalSubtract
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGConditionalSubtractData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGDividerData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! Actual unsigned components for the source-count backend. All operations
append pinned Frozen DAGs to the same block. They do not identify Python CSE
syntax, and the divider's zero totalization is the Frozen/Nat one. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped BigOperators
namespace GrandDAGCounts
open GrandDAGBlock
variable {m w : ℕ} {ι : Type}

def pair {α : Type} (w : ℕ) (a b : Fin w → α) : Fin (2*w) → α :=
  fun j => if h : j.val < w then a ⟨j.val,h⟩ else b ⟨j.val-w,by have := j.isLt; omega⟩

@[simp] theorem pair_map {α : Type} (a b : Fin w → α) (f : α → Bool) :
    f ∘ pair w a b = booleanWordAdderInput w (f ∘ a) (f ∘ b) := by
  funext j
  dsimp only [Function.comp_def, pair, booleanWordAdderInput]
  split_ifs <;> rfl

private def muxBlock (w : ℕ) : GrandDAGBlock (2*w+1) (Fin w) :=
  ⟨3*w, booleanWordMuxDAG w, booleanWordMuxSelect w⟩

def mux (g : GrandDAGBlock m ι) (a b : Fin w → ι) (c : ι) : GrandDAGBlock m (ι ⊕ Fin w) :=
  g.splice (muxBlock w) (booleanMuxSources w a b c)

@[simp] theorem value_mux_left (g : GrandDAGBlock m ι) (a b : Fin w → ι) (c : ι)
    (x : Reg m) (i : ι) : (mux g a b c).value x (.inl i) = g.value x i := by
  simp [mux]

theorem value_mux_right (g : GrandDAGBlock m ι) (a b : Fin w → ι) (c : ι) (x : Reg m) :
    (fun j => (mux g a b c).value x (.inr j)) =
      if g.value x c then g.value x ∘ a else g.value x ∘ b := by
  have hm : g.value x ∘ booleanMuxSources w a b c =
      booleanWordMuxInput w (g.value x ∘ a) (g.value x ∘ b) (g.value x c) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hn : ¬2*w < w := by omega
      simp [booleanMuxSources, booleanWordMuxInput, hn]
    · simp only [booleanWordMuxInput, Fin.snoc_castSucc]
      by_cases hi : i.val < w
      · simp [booleanMuxSources, booleanWordAdderInput, hi]
      · simp [booleanMuxSources, booleanWordAdderInput, hi, i.isLt]
  simp only [mux, value_splice_right]
  change (fun j => (muxBlock w).value (g.value x ∘ booleanMuxSources w a b c) j) = _
  rw [hm]
  exact boolean_word_mux_value w _ _ _

private def geBlock (w : ℕ) : GrandDAGBlock (2*w) Unit :=
  ⟨7*w+1+3*w+1, booleanWordCondSubDAG w, fun _ => booleanWordCondSubSelect w (Fin.last w)⟩

def ge (g : GrandDAGBlock m ι) (a b : Fin w → ι) : GrandDAGBlock m (ι ⊕ Unit) :=
  g.splice (geBlock w) (pair w a b)

@[simp] theorem value_ge_left (g : GrandDAGBlock m ι) (a b : Fin w → ι)
    (x : Reg m) (i : ι) : (ge g a b).value x (.inl i) = g.value x i := by simp [ge]

theorem value_ge_right (g : GrandDAGBlock m ι) (a b : Fin w → ι) (x : Reg m) :
    (ge g a b).value x (.inr ()) =
      decide (booleanWordLSBValue w (g.value x ∘ b) ≤ booleanWordLSBValue w (g.value x ∘ a)) := by
  simp only [ge, value_splice_right, pair_map]
  exact (boolean_word_cond_sub_value w _ _).1

def clip (g : GrandDAGBlock m ι) (a b : Fin w → ι) : GrandDAGBlock m (ι ⊕ Fin w) :=
  let h := ge g a b
  let v := mux h (Sum.inl ∘ b) (Sum.inl ∘ a) (.inr ())
  v.select (Sum.elim (fun i => .inl (.inl i)) Sum.inr)

@[simp] theorem value_clip_left (g : GrandDAGBlock m ι) (a b : Fin w → ι)
    (x : Reg m) (i : ι) : (clip g a b).value x (.inl i) = g.value x i := by simp [clip]

theorem value_clip_right (g : GrandDAGBlock m ι) (a b : Fin w → ι) (x : Reg m) :
    (fun j => (clip g a b).value x (.inr j)) =
      if booleanWordLSBValue w (g.value x ∘ b) ≤ booleanWordLSBValue w (g.value x ∘ a)
      then g.value x ∘ b else g.value x ∘ a := by
  change (fun j => (mux (ge g a b) (Sum.inl ∘ b) (Sum.inl ∘ a) (.inr ())).value x (.inr j)) = _
  rw [value_mux_right, value_ge_right]
  simp only [Function.comp_def, value_ge_left, decide_eq_true_eq]

theorem value_clip_nat (g : GrandDAGBlock m ι) (a b : Fin w → ι) (x : Reg m) :
    booleanWordLSBValue w (fun j => (clip g a b).value x (.inr j)) =
      min (booleanWordLSBValue w (g.value x ∘ a)) (booleanWordLSBValue w (g.value x ∘ b)) := by
  rw [value_clip_right]
  split_ifs with h
  · exact (Nat.min_eq_right h).symm
  · exact (Nat.min_eq_left (by omega)).symm

def nonzero (g : GrandDAGBlock m ι) (a : Fin w → ι) : GrandDAGBlock m (ι ⊕ Unit) :=
  let z := g.push (.constant false)
  let h := ge z (fun _ => .inr ()) (Sum.inl ∘ a)
  let v := h.push (.neg (.inr ()))
  v.select (Sum.elim (fun i => .inl (.inl (.inl i))) (fun _ => .inr ()))

@[simp] theorem value_nonzero_left (g : GrandDAGBlock m ι) (a : Fin w → ι)
    (x : Reg m) (i : ι) : (nonzero g a).value x (.inl i) = g.value x i := by simp [nonzero]

theorem value_nonzero_right (g : GrandDAGBlock m ι) (a : Fin w → ι) (x : Reg m) :
    (nonzero g a).value x (.inr ()) = decide (booleanWordLSBValue w (g.value x ∘ a) ≠ 0) := by
  simp only [nonzero, value_select, Function.comp_apply, Sum.elim_inr, value_push_right, Op.value]
  rw [value_ge_right]
  simp only [Function.comp_def, value_push_left, value_push_right, Op.value]
  have hz : booleanWordLSBValue w (fun _ => false) = 0 := by simp [boolean_word_lsb_value]
  rw [hz]
  simp

private def mulBlock (w : ℕ) : GrandDAGBlock (2*w) (Fin (2*w)) :=
  ⟨(booleanWordMulProgram w).nodes, (booleanWordMulProgram w).graph, booleanWordMulSelect w⟩

def mul (g : GrandDAGBlock m ι) (a b : Fin w → ι) : GrandDAGBlock m (ι ⊕ Fin (2*w)) :=
  g.splice (mulBlock w) (pair w a b)

@[simp] theorem value_mul_left (g : GrandDAGBlock m ι) (a b : Fin w → ι)
    (x : Reg m) (i : ι) : (mul g a b).value x (.inl i) = g.value x i := by simp [mul]

theorem value_mul_nat (g : GrandDAGBlock m ι) (a b : Fin w → ι) (x : Reg m) :
    booleanWordLSBValue (2*w) (fun j => (mul g a b).value x (.inr j)) =
      booleanWordLSBValue w (g.value x ∘ a)*booleanWordLSBValue w (g.value x ∘ b) := by
  simp only [mul, value_splice_right, pair_map]
  exact boolean_word_mul_value w _ _

private def divBlock (w : ℕ) : GrandDAGBlock (2*w) (Fin w) :=
  ⟨(booleanWordDivProgram w).nodes+w, booleanWordDivDAG w,
    fun j => booleanWordDivSelect w ⟨j.val,by have := j.isLt; omega⟩⟩

def divide (g : GrandDAGBlock m ι) (a b : Fin w → ι) : GrandDAGBlock m (ι ⊕ Fin w) :=
  g.splice (divBlock w) (pair w a b)

@[simp] theorem value_divide_left (g : GrandDAGBlock m ι) (a b : Fin w → ι)
    (x : Reg m) (i : ι) : (divide g a b).value x (.inl i) = g.value x i := by simp [divide]

theorem value_divide_nat (g : GrandDAGBlock m ι) (a b : Fin w → ι) (x : Reg m) :
    booleanWordLSBValue w (fun j => (divide g a b).value x (.inr j)) =
      booleanWordLSBValue w (g.value x ∘ a)/booleanWordLSBValue w (g.value x ∘ b) := by
  simp only [divide, value_splice_right, pair_map]
  exact (boolean_word_div_value w _ _).1

/-- Actual wire selectors: pad with a retained zero node, never re-encode a
computed integer. The shift has k actual low zero inputs to the divider. -/
def pad {α : Type} (w v : ℕ) (a : Fin w → α) (z : α) : Fin v → α :=
  fun j => if h : j.val < w then a ⟨j.val,h⟩ else z

def shift {α : Type} (w k : ℕ) (a : Fin w → α) (z : α) : Fin (k+w) → α :=
  Fin.addCases (fun _ => z) a

private theorem pad_value (w v : ℕ) (hw : w ≤ v) (a : Reg w) :
    booleanWordLSBValue v (pad w v a false) = booleanWordLSBValue w a := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [boolean_word_lsb_value, Fin.sum_univ_add, boolean_word_lsb_value]
  simp [pad]

private theorem shift_value (w k : ℕ) (a : Reg w) :
    booleanWordLSBValue (k+w) (shift w k a false) = 2^k*booleanWordLSBValue w a := by
  rw [boolean_word_lsb_value, Fin.sum_univ_add, boolean_word_lsb_value, Finset.mul_sum]
  simp only [shift, Fin.addCases_left, Fin.addCases_right, Bool.false_eq_true,
    if_false, zero_mul, Fin.val_natAdd, pow_add]
  simp only [Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact count output keeps k+1 bits, including the boundary 2^k. -/
def count (g : GrandDAGBlock m ι) (k : ℕ) (hw : 0 < w) (a b : Fin w → ι) :
    GrandDAGBlock m (ι ⊕ Fin (k+1)) :=
  let p := clip g a b
  let z := p.push (.constant false)
  let num : Fin (k+w) → ((ι ⊕ Fin w) ⊕ Unit) := shift w k (fun j => .inl (.inr j)) (.inr ())
  let den : Fin (k+w) → ((ι ⊕ Fin w) ⊕ Unit) := pad w (k+w) (fun j => .inl (.inl (b j))) (.inr ())
  let q := divide z num den
  q.select (Sum.elim (fun i => .inl (.inl (.inl i)))
    (fun j => .inr ⟨j.val,by have := j.isLt; omega⟩))

private theorem low_value (W v : ℕ) (hv : v ≤ W) (a : Reg W) :
    booleanWordLSBValue v (fun j => a (Fin.castLE hv j)) = booleanWordLSBValue W a % 2^v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hv
  have hlt : booleanWordLSBValue v (fun j => a (Fin.castLE hv j)) < 2^v :=
    (bitVecEquiv v (fun j => a (Fin.castLE hv (Fin.rev j)))).isLt
  have hs : booleanWordLSBValue (v+d) a =
      booleanWordLSBValue v (fun j => a (Fin.castLE hv j))+
        2^v*booleanWordLSBValue d (fun j => a (Fin.natAdd v j)) := by
    rw [boolean_word_lsb_value, Fin.sum_univ_add, boolean_word_lsb_value,
      boolean_word_lsb_value, Finset.mul_sum]
    simp only [Fin.val_natAdd, pow_add]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp [hs, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hlt]

@[simp] theorem value_count_left (g : GrandDAGBlock m ι) (k : ℕ) (hw : 0 < w)
    (a b : Fin w → ι) (x : Reg m) (i : ι) :
    (count g k hw a b).value x (.inl i) = g.value x i := by simp [count]

/-- The new backend has total Nat division semantics, including denominator
zero. No correct-quotient or no-overflow certificate is input. -/
theorem value_count_nat (g : GrandDAGBlock m ι) (k : ℕ) (hw : 0 < w)
    (a b : Fin w → ι) (x : Reg m) :
    booleanWordLSBValue (k+1) (fun j => (count g k hw a b).value x (.inr j)) =
      Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count (2^k) (booleanWordLSBValue w (g.value x ∘ a))
        (booleanWordLSBValue w (g.value x ∘ b)) := by
  let p := clip g a b
  let z := p.push (.constant false)
  let num : Fin (k+w) → ((ι ⊕ Fin w) ⊕ Unit) := shift w k (fun j => .inl (.inr j)) (.inr ())
  let den : Fin (k+w) → ((ι ⊕ Fin w) ⊕ Unit) := pad w (k+w) (fun j => .inl (.inl (b j))) (.inr ())
  let q := divide z num den
  have hn : z.value x ∘ num = shift w k (fun j => p.value x (.inr j)) false := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [num,shift,z,Op.value]
  have hdv : z.value x ∘ den = pad w (k+w) (g.value x ∘ b) false := by
    funext j
    dsimp only [Function.comp_def, den, pad]
    split_ifs <;> simp [z,p,Op.value]
  have hq : booleanWordLSBValue (k+w) (fun j => q.value x (.inr j)) =
      Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count (2^k) (booleanWordLSBValue w (g.value x ∘ a))
        (booleanWordLSBValue w (g.value x ∘ b)) := by
    rw [value_divide_nat,hn,hdv,shift_value,pad_value w (k+w) (by omega),value_clip_nat]
    rfl
  change booleanWordLSBValue (k+1) (fun j => q.value x (.inr ⟨j.val,by have := j.isLt; omega⟩)) = _
  change booleanWordLSBValue (k+1)
    (fun j => q.value x (.inr (Fin.castLE (show k+1 ≤ k+w by omega) j))) = _
  have hl := low_value (k+w) (k+1) (show k+1 ≤ k+w by omega)
    (fun j => q.value x (.inr j))
  rw [hq] at hl
  have hb : Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count (2^k) (booleanWordLSBValue w (g.value x ∘ a))
      (booleanWordLSBValue w (g.value x ∘ b)) ≤ 2^k := by
    by_cases hz : booleanWordLSBValue w (g.value x ∘ b) = 0
    · simp [Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count,hz]
    · exact Qatlib.Concepts.FinitePrecision.ComputableInput.FiniteWeights.count_le _ _ _ (Nat.pos_of_ne_zero hz)
  have hp : 2^k < 2^(k+1) := by
    rw [pow_succ]
    have ht : 0 < 2^k := by positivity
    omega
  exact hl.trans (Nat.mod_eq_of_lt (lt_of_le_of_lt hb hp))
/-- Actual appended-node bills, before reversible compute/copy/uncompute. -/
@[simp] theorem nodes_mux (g : GrandDAGBlock m ι) (a b : Fin w → ι) (c : ι) :
    (mux g a b c).nodes = g.nodes+3*w := rfl

@[simp] theorem nodes_clip (g : GrandDAGBlock m ι) (a b : Fin w → ι) :
    (clip g a b).nodes = g.nodes+(13*w+2) := by
  simp [clip,ge,geBlock]
  omega

@[simp] theorem nodes_nonzero (g : GrandDAGBlock m ι) (a : Fin w → ι) :
    (nonzero g a).nodes = g.nodes+(10*w+4) := by
  simp [nonzero,ge,geBlock]
  omega

@[simp] theorem nodes_mul (g : GrandDAGBlock m ι) (a b : Fin w → ι) :
    (mul g a b).nodes = g.nodes+(booleanWordMulProgram w).nodes := rfl

@[simp] theorem nodes_divide (g : GrandDAGBlock m ι) (a b : Fin w → ι) :
    (divide g a b).nodes = g.nodes+((booleanWordDivProgram w).nodes+w) := rfl

@[simp] theorem nodes_count (g : GrandDAGBlock m ι) (k : ℕ) (hw : 0 < w) (a b : Fin w → ι) :
    (count g k hw a b).nodes = g.nodes+(13*w+3+(booleanWordDivProgram (k+w)).nodes+(k+w)) := by
  simp [count]
  omega
end GrandDAGCounts
end QuantumAlgorithmResearch.CouplingCPCharacterization.General
