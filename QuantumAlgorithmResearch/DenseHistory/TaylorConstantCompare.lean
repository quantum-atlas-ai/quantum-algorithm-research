import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGConditionalSubtract
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGSplice
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-!
Finite constant comparisons for the Taylor length register. The conditional
subtraction kernel supplies the comparison theorem; there is no separate
lexicographic comparator or supplied predicate-correctness field.

These are computable BooleanDAGWord producers. Gate-tag compilation is a
separate consumer. The source captures each kernel and its selected wires
before constructing output callbacks; no callback rebuilds a child graph.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.TaylorConstantCompare


private theorem snoc_old {m n : ℕ} (g : BooleanDAG m n)
    (node : BooleanNode (m+n)) (x : Reg m) (j : Fin (m+n)) :
    booleanDAGValue (g.snoc node) x (Fin.castLE (by omega) j) =
      booleanDAGValue g x j := by
  change booleanDAGValue (g.snoc node) x j.castSucc = _
  simp only [booleanDAGValue, Fin.lastCases_castSucc]

private theorem snoc_last {m n : ℕ} (g : BooleanDAG m n)
    (node : BooleanNode (m+n)) (x : Reg m) :
    booleanDAGValue (g.snoc node) x (Fin.last (m+n)) =
      booleanNodeValue node (booleanDAGValue g x) := by
  simp only [booleanDAGValue]
  exact Fin.lastCases_last (n := m+n) (motive := fun _ => Bool)
    (last := booleanNodeValue node (booleanDAGValue g x))
    (cast := booleanDAGValue g x)

private theorem input_value {m n : ℕ} (g : BooleanDAG m n)
    (x : Reg m) (j : Fin m) :
    booleanDAGValue g x (Fin.castLE (by omega) j) = x j := by
  induction g with
  | nil => rfl
  | @snoc n g node ih =>
    change booleanDAGValue (g.snoc node) x
      (Fin.castSucc (Fin.castLE (Nat.le_add_right m n) j)) = x j
    simpa only [booleanDAGValue, Fin.lastCases_castSucc] using ih

private theorem word_value_lt (q : ℕ) (x : Reg q) :
    booleanWordLSBValue q x < 2^q :=
  (bitVecEquiv q (fun j => x (Fin.rev j))).isLt

private def falseProgram (q : ℕ) : BooleanDAGWord q 1 :=
  let z : Fin (q+1) := Fin.last q
  ⟨1, .snoc .nil (.constant false), fun _ => z, z⟩

private theorem falseProgram_value (q : ℕ) (x : Reg q) :
    booleanDAGValue (falseProgram q).graph x ((falseProgram q).output 0) = false := by
  change booleanDAGValue ((.nil : BooleanDAG q 0).snoc (.constant false)) x
    (Fin.last q) = false
  exact snoc_last _ _ _

private def geStart (q : ℕ) : BooleanDAG q 2 :=
  (.snoc (.snoc .nil (.constant false)) (.constant true))

private theorem geStart_false (q : ℕ) (x : Reg q) :
    booleanDAGValue (geStart q) x ⟨q, by omega⟩ = false := by
  change booleanDAGValue
    (((.nil : BooleanDAG q 0).snoc (.constant false)).snoc (.constant true)) x
    (Fin.castLE (by omega) (Fin.last q)) = false
  exact (snoc_old _ _ _ _).trans (snoc_last _ _ _)

private theorem geStart_true (q : ℕ) (x : Reg q) :
    booleanDAGValue (geStart q) x ⟨q+1, by omega⟩ = true := by
  change booleanDAGValue
    (((.nil : BooleanDAG q 0).snoc (.constant false)).snoc (.constant true)) x
    (Fin.last (q+1)) = true
  exact snoc_last _ _ _

/-- Only raw input indices and the two captured constant wires feed the kernel. -/
private def geSources (q : ℕ) (bits : Reg q) : Fin (2*q) → Fin (q+2) :=
  fun i => if hi : i.val < q then ⟨i.val, by omega⟩
    else if bits ⟨i.val-q, by have := i.isLt; omega⟩ then
      ⟨q+1, by omega⟩ else ⟨q, by omega⟩

private theorem geSources_value (q c : ℕ) (x : Reg q) :
    (fun j => booleanDAGValue (geStart q) x
      (geSources q (booleanWordEncode q c) j)) =
      booleanWordAdderInput q x (booleanWordEncode q c) := by
  funext j
  by_cases hj : j.val < q
  · simp only [geSources, booleanWordAdderInput, dif_pos hj]
    exact input_value (geStart q) x ⟨j.val, hj⟩
  · cases hb : booleanWordEncode q c ⟨j.val-q, by have := j.isLt; omega⟩ with
    | false => simp [geSources, booleanWordAdderInput, hj, hb, geStart_false]
    | true => simp [geSources, booleanWordAdderInput, hj, hb, geStart_true]

private def geKernelProgram (q c : ℕ) : BooleanDAGWord q 1 :=
  let bits := booleanWordEncode q c
  let sources := geSources q bits
  let kernel := booleanWordCondSubDAG q
  let flag := booleanWordCondSubSelect q (Fin.last q)
  let graph := booleanDAGSplice (geStart q) sources kernel
  let out := booleanSpliceSource sources flag
  let zero : Fin (q+2) := ⟨q, by omega⟩
  ⟨2+(7*q+1+3*q+1), graph, fun _ => out, Fin.castLE (by omega) zero⟩

/-- Total unsigned comparison. Out-of-range constants give one false node,
instead of silently reducing the comparison threshold modulo 2^q. -/
def geProgram (q c : ℕ) : BooleanDAGWord q 1 :=
  if c < 2^q then geKernelProgram q c else falseProgram q

theorem geProgram_value (q c : ℕ) (x : Reg q) :
    booleanDAGValue (geProgram q c).graph x ((geProgram q c).output 0) =
      decide (c ≤ booleanWordLSBValue q x) := by
  by_cases hc : c < 2^q
  · rw [geProgram, if_pos hc]
    dsimp only [geKernelProgram]
    rw [boolean_dag_splice_value, geSources_value]
    have h := (boolean_word_cond_sub_value q x (booleanWordEncode q c)).1
    rw [boolean_word_encode_value, Nat.mod_eq_of_lt hc] at h
    exact h
  · have hn : ¬ c ≤ booleanWordLSBValue q x := by
      have hv := word_value_lt q x
      omega
    rw [geProgram, if_neg hc]
    simpa only [hn, decide_false] using falseProgram_value q x

theorem geProgram_zero (q c : ℕ) (x : Reg q) :
    booleanDAGValue (geProgram q c).graph x (geProgram q c).zero = false := by
  by_cases hc : c < 2^q
  · rw [geProgram, if_pos hc]
    dsimp only [geKernelProgram]
    rw [boolean_dag_splice_prefix]
    exact geStart_false q x
  · rw [geProgram, if_neg hc]
    exact falseProgram_value q x

theorem geProgram_nodes_le (q c : ℕ) : (geProgram q c).nodes ≤ 10*q+4 := by
  by_cases hc : c < 2^q
  · rw [geProgram, if_pos hc]
    change 2+(7*q+1+3*q+1) ≤ 10*q+4
    omega
  · rw [geProgram, if_neg hc]
    change 1 ≤ 10*q+4
    omega

theorem geProgram_out_of_range_nodes (q c : ℕ) (hc : 2^q ≤ c) :
    (geProgram q c).nodes = 1 := by
  have hn : ¬ c < 2^q := by omega
  simp [geProgram, hn, falseProgram]

/-- The zero-width input is handled by the same producer; no Fin 0 target is
created. Its one output still lives after actual graph nodes. -/
theorem geProgram_zeroWidth (c : ℕ) (x : Reg 0) :
    booleanDAGValue (geProgram 0 c).graph x ((geProgram 0 c).output 0) =
      decide (c = 0) := by
  simpa [boolean_word_lsb_value] using geProgram_value 0 c x

/-- Run two captured child graphs on the same raw input, then append NOT and
AND. The output closure retains only the already-selected final wire. -/
def andNotProgram {q : ℕ} (p r : BooleanDAGWord q 1) : BooleanDAGWord q 1 :=
  let raw : Fin q → Fin (q+p.nodes) := Fin.castLE (by omega)
  let rGraph := r.graph
  let rOut := r.output 0
  let pOut := p.output 0
  let pZero := p.zero
  let g₀ := booleanDAGSplice p.graph raw rGraph
  let a : Fin (q+(p.nodes+r.nodes)) := Fin.castLE (by omega) pOut
  let b := booleanSpliceSource raw rOut
  let z : Fin (q+(p.nodes+r.nodes)) := Fin.castLE (by omega) pZero
  let g₁ := g₀.snoc (.neg b)
  let g₂ := g₁.snoc (.conj (Fin.castLE (by omega) a) (Fin.last (q+(p.nodes+r.nodes))))
  let out := Fin.last (q+(p.nodes+r.nodes+1))
  ⟨p.nodes+r.nodes+1+1, g₂, fun _ => out,
    Fin.castLE (by omega) (Fin.castLE (show q+(p.nodes+r.nodes) ≤
      q+(p.nodes+r.nodes+1) by omega) z)⟩

theorem andNotProgram_value {q : ℕ} (p r : BooleanDAGWord q 1) (x : Reg q) :
    booleanDAGValue (andNotProgram p r).graph x ((andNotProgram p r).output 0) =
      (booleanDAGValue p.graph x (p.output 0) &&
        !(booleanDAGValue r.graph x (r.output 0))) := by
  dsimp only [andNotProgram]
  rw [snoc_last]
  simp only [booleanNodeValue]
  rw [snoc_old, snoc_last]
  simp only [booleanNodeValue]
  rw [boolean_dag_splice_prefix, boolean_dag_splice_value]
  simp only [input_value]

theorem andNotProgram_zero {q : ℕ} (p r : BooleanDAGWord q 1) (x : Reg q)
    (hp : booleanDAGValue p.graph x p.zero = false) :
    booleanDAGValue (andNotProgram p r).graph x (andNotProgram p r).zero = false := by
  dsimp only [andNotProgram]
  rw [snoc_old, snoc_old, boolean_dag_splice_prefix]
  exact hp

theorem andNotProgram_nodes {q : ℕ} (p r : BooleanDAGWord q 1) :
    (andNotProgram p r).nodes = p.nodes+r.nodes+2 := rfl

/-- j ≤ length ≤ K, including thresholds outside the binary register range. -/
def activeProgram (q K j : ℕ) : BooleanDAGWord q 1 :=
  let lower := geProgram q j
  let above := geProgram q (K+1)
  andNotProgram lower above

theorem activeProgram_value (q K j : ℕ) (x : Reg q) :
    booleanDAGValue (activeProgram q K j).graph x ((activeProgram q K j).output 0) =
      decide (j ≤ booleanWordLSBValue q x ∧ booleanWordLSBValue q x ≤ K) := by
  rw [activeProgram, andNotProgram_value, geProgram_value, geProgram_value]
  by_cases hj : j ≤ booleanWordLSBValue q x
  · by_cases hK : booleanWordLSBValue q x ≤ K
    · have hn : ¬ K+1 ≤ booleanWordLSBValue q x := by omega
      simp [hj, hK, hn]
    · have hs : K+1 ≤ booleanWordLSBValue q x := by omega
      simp [hj, hK, hs]
  · simp [hj]

theorem activeProgram_zero (q K j : ℕ) (x : Reg q) :
    booleanDAGValue (activeProgram q K j).graph x (activeProgram q K j).zero = false :=
  andNotProgram_zero _ _ _ (geProgram_zero q j x)

theorem activeProgram_nodes_le (q K j : ℕ) :
    (activeProgram q K j).nodes ≤ 20*q+10 := by
  have h₁ := geProgram_nodes_le q j
  have h₂ := geProgram_nodes_le q (K+1)
  rw [activeProgram, andNotProgram_nodes]
  omega

/-- Constant equality does not wrap c+1 at 2^q: geProgram handles that case. -/
def eqProgram (q c : ℕ) : BooleanDAGWord q 1 :=
  let lower := geProgram q c
  let above := geProgram q (c+1)
  andNotProgram lower above

theorem eqProgram_value (q c : ℕ) (x : Reg q) :
    booleanDAGValue (eqProgram q c).graph x ((eqProgram q c).output 0) =
      decide (booleanWordLSBValue q x = c) := by
  rw [eqProgram, andNotProgram_value, geProgram_value, geProgram_value]
  by_cases he : booleanWordLSBValue q x = c
  · simp [he]
  · by_cases hc : c ≤ booleanWordLSBValue q x
    · have hs : c+1 ≤ booleanWordLSBValue q x := by omega
      simp [he, hc, hs]
    · simp [he, hc]

theorem eqProgram_zero (q c : ℕ) (x : Reg q) :
    booleanDAGValue (eqProgram q c).graph x (eqProgram q c).zero = false :=
  andNotProgram_zero _ _ _ (geProgram_zero q c x)

theorem eqProgram_nodes_le (q c : ℕ) : (eqProgram q c).nodes ≤ 20*q+10 := by
  have h₁ := geProgram_nodes_le q c
  have h₂ := geProgram_nodes_le q (c+1)
  rw [eqProgram, andNotProgram_nodes]
  omega

/-- Both real padding labels and every larger value are excluded by the
actual upper comparison, independently of the lower bound j. -/
theorem activeProgram_above (q K j : ℕ) (x : Reg q)
    (hx : K < booleanWordLSBValue q x) :
    booleanDAGValue (activeProgram q K j).graph x ((activeProgram q K j).output 0) = false := by
  rw [activeProgram_value]
  have hn : ¬ booleanWordLSBValue q x ≤ K := by omega
  simp [hn]

end QuantumAlgorithmResearch.DenseHistory.TaylorConstantCompare
