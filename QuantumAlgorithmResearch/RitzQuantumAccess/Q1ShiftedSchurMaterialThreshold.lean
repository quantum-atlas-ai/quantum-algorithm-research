import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComputedMean
import Mathlib.Data.Rat.Floor
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGMultiplierData
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath

/-! A finite TWO-VALUE material threshold.
The physical input is n LSB cell bits followed by the actual low/high row
tags. A fixed eight-node Boolean DAG selects the literal rationally computed
threshold bits. It is compiled by the existing paid compute/copy/uncompute
and MSB comparison-mean words. No supplied correct-K or lookup oracle occurs.

Physical rational range/rounding bounds and transport into the complete
cell-Fourier frame are separate consumers. The program is total outside
those bounds, with the MSB word interpreted modulo 2^(q+1). Classical cost
of generating the two rational constant bit templates is not certified here.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurMaterialThreshold
open Matrix
open scoped Classical BigOperators
set_option autoImplicit false

def inputWidth (n : ℕ) : ℕ := n+2

def materialWire (n J : ℕ) : Fin (inputWidth n) := ⟨n-J,by unfold inputWidth; omega⟩
def lowWire (n : ℕ) : Fin (inputWidth n) := ⟨n,by unfold inputWidth; omega⟩
def highWire (n : ℕ) : Fin (inputWidth n) := ⟨n+1,by unfold inputWidth; omega⟩

def input (n : ℕ) (cell : Reg n) (lo hi : Bool) : Reg (inputWidth n) := fun j =>
  if hj : j.val<n then cell ⟨j.val,hj⟩ else if j.val=n then lo else hi

theorem input_read (n J : ℕ) (hJ : 1≤J) (hJn : J≤n)
    (cell : Reg n) (lo hi : Bool) :
    input n cell lo hi (materialWire n J)=cell ⟨n-J,by omega⟩ ∧
      input n cell lo hi (lowWire n)=lo ∧ input n cell lo hi (highWire n)=hi := by
  have hj : n-J<n := by omega
  simp [input,materialWire,lowWire,highWire,hj]

/-- The actual inward count from the original explicit rational material.
Nat.floor is intentionally total; physical nonnegativity/range are not
silently assumed by this definition. -/
def count (q : ℕ) (a sigma H : ℚ) : ℕ :=
  ⌊(((2^q : ℕ) : ℚ)*(1-a/sigma)/(1-1/H))⌋₊

/-- Actual MSB-first comparison word, including the mandatory half offset.
K=0 means threshold 2^q and therefore comparison amplitude zero. -/
def thresholdWord (q K : ℕ) : Reg (q+1) :=
  (bitVecEquiv (q+1)).symm
    ⟨(2^q+K) % 2^(q+1),Nat.mod_lt _ (Nat.two_pow_pos (q+1))⟩

theorem threshold_decode (q K : ℕ) :
    (bitVecEquiv (q+1) (thresholdWord q K)).val=(2^q+K)%2^(q+1) := by
  simp only [thresholdWord,Equiv.apply_symm_apply]

theorem threshold_decode_no_wrap (q K : ℕ) (hK : K<2^q) :
    (bitVecEquiv (q+1) (thresholdWord q K)).val=2^q+K := by
  rw [threshold_decode,Nat.mod_eq_of_lt]
  rw [pow_succ]
  omega

theorem threshold_mean (q K : ℕ) (hK : K<2^q) :
    q1ComparisonValue (q+1) (thresholdWord q K)=(K:ℝ)/(2:ℝ)^q := by
  unfold q1ComparisonValue
  rw [threshold_decode_no_wrap q K hK]
  push_cast
  rw [pow_succ]
  field_simp
  ring

theorem invalid_mean (q : ℕ) : q1ComparisonValue (q+1) (thresholdWord q 0)=0 := by
  rw [threshold_mean q 0 (Nat.two_pow_pos q)]
  simp

/-- Partition nodes: I=invalid, V=not I, B=V and selector,
A=V xor B, not A, not B, true, false. A/B/I are disjoint and exhaustive.
The source selector is the original cell bit n-J. -/
def graph (n J : ℕ) : BooleanDAG (inputWidth n) 8 :=
  let M := inputWidth n
  let g0 : BooleanDAG M 0 := .nil
  let g1 := g0.snoc (.conj (lowWire n) (highWire n))
  let g2 := g1.snoc (.neg ⟨M,by omega⟩)
  let g3 := g2.snoc (.conj ⟨M+1,by omega⟩ ⟨n-J,by dsimp only [M,inputWidth]; omega⟩)
  let g4 := g3.snoc (.xor ⟨M+1,by omega⟩ ⟨M+2,by omega⟩)
  let g5 := g4.snoc (.neg ⟨M+3,by omega⟩)
  let g6 := g5.snoc (.neg ⟨M+2,by omega⟩)
  let g7 := g6.snoc (.constant true)
  g7.snoc (.constant false)

/-- Every output is an already computed Boolean wire. Constants here are
literal bits in the finite instruction description, not dynamic oracles. -/
def output (n q Ka Kb : ℕ) (j : Fin (q+1)) : Fin (inputWidth n+8) :=
  let a := thresholdWord q Ka j
  let b := thresholdWord q Kb j
  let i := thresholdWord q 0 j
  let t : ℕ := if i then
    (if a then (if b then 6 else 5) else (if b then 4 else 0))
    else (if a then (if b then 1 else 3) else (if b then 2 else 7))
  ⟨inputWidth n+t,by dsimp only [t]; split_ifs <;> omega⟩

def countsProgram (n J q Ka Kb : ℕ) : BooleanDAGWord (inputWidth n) (q+1) :=
  ⟨8,graph n J,output n q Ka Kb,⟨inputWidth n+7,by omega⟩⟩

/-- The public rational program computes its two counts from a,b,sigma,H.
The final program takes only the actual cell/tag frame as quantum input. -/
def program (n J q : ℕ) (a b sigma H : ℚ) : BooleanDAGWord (inputWidth n) (q+1) :=
  countsProgram n J q (count q a sigma H) (count q b sigma H)

private theorem snoc_value {M C : ℕ} (g : BooleanDAG M C) (node : BooleanNode (M+C))
    (x : Reg M) (j : Fin (M+(C+1))) :
    booleanDAGValue (g.snoc node) x j = if h : j.val < M+C then
      booleanDAGValue g x ⟨j.val,h⟩ else booleanNodeValue node (booleanDAGValue g x) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [booleanDAGValue]
  · simp [booleanDAGValue]

private theorem nil_value (M : ℕ) (x : Reg M) (j : Fin M) :
    booleanDAGValue (.nil : BooleanDAG M 0) x j=x j := rfl

private theorem graph_values (n J : ℕ) (x : Reg (inputWidth n)) :
    let y := booleanDAGValue (graph n J) x
    let I := x (lowWire n) && x (highWire n)
    let V := !I
    let B := V && x (materialWire n J)
    y ⟨inputWidth n,by omega⟩=I ∧
      y ⟨inputWidth n+1,by omega⟩=V ∧
      y ⟨inputWidth n+2,by omega⟩=B ∧
      y ⟨inputWidth n+3,by omega⟩=(V ^^ B) ∧
      y ⟨inputWidth n+4,by omega⟩=!(V ^^ B) ∧
      y ⟨inputWidth n+5,by omega⟩=!B ∧
      y ⟨inputWidth n+6,by omega⟩=true ∧
      y ⟨inputWidth n+7,by omega⟩=false := by
  simp (disch := omega) [graph,snoc_value,nil_value,booleanNodeValue,
    inputWidth,lowWire,highWire,materialWire]
  simp only [dif_pos (show n ≤ n+2+J by omega),
    dif_pos (show n-J < n+2 by omega)]
  trivial

def selectedWord (n J q Ka Kb : ℕ) (x : Reg (inputWidth n)) : Reg (q+1) :=
  if x (lowWire n) && x (highWire n) then thresholdWord q 0
  else if x (materialWire n J) then thresholdWord q Kb else thresholdWord q Ka

theorem counts_produced_word (n J q Ka Kb : ℕ) (x : Reg (inputWidth n)) :
    q1ComputedMeanWord (countsProgram n J q Ka Kb) x=selectedWord n J q Ka Kb x := by
  have hv := graph_values n J x
  dsimp only at hv
  rcases hv with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  funext j
  dsimp only [q1ComputedMeanWord,countsProgram,output,selectedWord]
  by_cases ha : thresholdWord q Ka j=true <;> by_cases hb : thresholdWord q Kb j=true <;>
    by_cases hi : thresholdWord q 0 j=true <;>
    by_cases hs : x (materialWire n J)=true <;> by_cases hl : x (lowWire n)=true <;>
    by_cases hh : x (highWire n)=true <;> simp_all

theorem produced_word (n J q : ℕ) (a b sigma H : ℚ) (x : Reg (inputWidth n)) :
    q1ComputedMeanWord (program n J q a b sigma H) x=
      selectedWord n J q (count q a sigma H) (count q b sigma H) x :=
  counts_produced_word n J q (count q a sigma H) (count q b sigma H) x

/-- Literal physical address/tag consumer; no supplied selector readback. -/
theorem produced_literal (n J q : ℕ) (hJ : 1≤J) (hJn : J≤n)
    (a b sigma H : ℚ) (cell : Reg n) (lo hi : Bool) :
    q1ComputedMeanWord (program n J q a b sigma H) (input n cell lo hi)=
      if lo && hi then thresholdWord q 0 else
      if cell ⟨n-J,by omega⟩ then thresholdWord q (count q b sigma H)
      else thresholdWord q (count q a sigma H) := by
  rw [produced_word]
  unfold selectedWord
  have hr := input_read n J hJ hJn cell lo hi
  rw [hr.1,hr.2.1,hr.2.2]

noncomputable def steps (n J q : ℕ) (a b sigma H : ℚ) :=
  q1ComputedMeanSteps (program n J q a b sigma H)

/-- Same exact finite word/corner, with actual rationally generated constants.
Its arithmetic and comparison scratch are charged by the existing compiler. -/
theorem corner (n J q : ℕ) (a b sigma H : ℚ) :
    let p := program n J q a b sigma H
    (q1ComputedMeanFrame p)ᴴ * reflectionProgramMatrix (steps n J q a b sigma H) *
      q1ComputedMeanFrame p =
      Matrix.diagonal (fun x : Reg (inputWidth n) =>
        (q1ComparisonValue (q+1)
          (selectedWord n J q (count q a sigma H) (count q b sigma H) x) : ℂ)) := by
  dsimp only
  rw [steps,q1_computed_mean_corner]
  congr 1
  funext x
  rw [produced_word]

theorem resources (n J q : ℕ) (a b sigma H : ℚ) :
    let p := program n J q a b sigma H
    let L := (booleanDAGSteps p.graph p.output).length
    p.nodes=8 ∧
      q1ComputedMeanWires p=n+2+8+(4*(q+1)+1) ∧
      reflectionLegal (steps n J q a b sigma H) ∧
      (steps n J q a b sigma H).length=2*L+16*(q+1)^2+28*(q+1)+1 ∧
      (steps n J q a b sigma H).length≤480+16*(q+1)^2+30*(q+1)+1 ∧
      QueryCount (reflectionCompile (steps n J q a b sigma H))=0 ∧
      GateCount (reflectionCompile (steps n J q a b sigma H))=
        (steps n J q a b sigma H).length ∧
      reflectionProgramMatrix (steps n J q a b sigma H) ∈
        Matrix.unitaryGroup (Reg (q1ComputedMeanWires p)) ℂ := by
  have hr := q1_computed_mean_resources (inputWidth n) (q+1) (program n J q a b sigma H)
  exact ⟨rfl,rfl,hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,hr.2.2.2.2.2⟩

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurMaterialThreshold
