import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AllFormedQuotient
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGCoarseBranchData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators
set_option autoImplicit false

example (V b : ℕ) (hb : b < V) (hV : 5 ≤ V)
    (i k : Fin 2 × Fin 2) :
    booleanZeroDetailValue V b hb hV (q1FormedEntryBits i k) = (q1IntegerZeroGreenScan b).entries i k :=
  q1_zero_detail_circuit_value V b hb hV i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_zero_detail_circuit_value

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ)
    (i k : Fin 2 × Fin 2) :
    q1AllFormedCoarseFlag N j l B d b i k = decide ((j,l)=(0,0)) :=
  q1_all_formed_coarse_flag N j l B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_all_formed_coarse_flag

example (N : ℕ) [NeZero N] (j l : Fin N)
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let w := q1AngleFormingWidth N B d
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanWordCoarseProgram N.size w b d
    let gs := booleanDAGSteps p.graph p.output
    q1AllFormedQuotientKernel N j l B d b i k =
      (q1AngleRetainedAllRitzCorrectionScan N j l B d b).entries i k ∧
      reflectionLegal gs ∧
      gs.length ≤ 1200*V^2+1111*V+7260*w^2+27000*w+180*N.size+20223 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      booleanWordCoarseInputWidth N.size w+p.nodes+(V+3) ≤
        40*V^2+38*V+242*w^2+916*w+8*N.size+697 :=
  q1_all_retained_formed_quotient_kernel N j l B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_all_retained_formed_quotient_kernel

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (0,0) (0,0) = 0 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (0,0) (0,0)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (0,0) (1,0) = 0 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (0,0) (1,0)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (0,0) (0,1) = 0 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (0,0) (0,1)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (0,0) (1,1) = 0 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (0,0) (1,1)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (1,0) (0,0) = 0 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (1,0) (0,0)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (1,0) (1,0) = 5 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (1,0) (1,0)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (1,0) (0,1) = 0 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (1,0) (0,1)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (1,0) (1,1) = 0 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (1,0) (1,1)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (0,1) (0,0) = 0 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (0,1) (0,0)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (0,1) (1,0) = 0 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (0,1) (1,0)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (0,1) (0,1) = 5 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (0,1) (0,1)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (0,1) (1,1) = 0 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (0,1) (1,1)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (1,1) (0,0) = 0 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (1,1) (0,0)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (1,1) (1,0) = 0 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (1,1) (1,0)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (1,1) (0,1) = 0 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (1,1) (0,1)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 6 (1,1) (1,1) = 2 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 6 (1,1) (1,1)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 7 (0,1) (0,1) = 10 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 7 (0,1) (0,1)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 7 (1,0) (1,0) = 10 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 7 (1,0) (1,0)).1
  exact h.trans (by decide)

example : q1AllFormedQuotientKernel 1 0 0 0 0 7 (1,1) (1,1) = 5 := by
  have h := (q1_all_retained_formed_quotient_kernel 1 0 0 0 0 7 (1,1) (1,1)).1
  exact h.trans (by decide)

example : q1AllFormedCoarseFlag 1 0 0 0 0 6 (1,1) (1,1) = true := by
  rw [q1_all_formed_coarse_flag]
  decide
example : q1AllFormedCoarseFlag 4 0 2 0 1 2 (0,1) (1,0) = false := by
  rw [q1_all_formed_coarse_flag]
  decide
example : q1AllFormedCoarseFlag 4 2 0 0 1 2 (0,1) (1,0) = false := by
  rw [q1_all_formed_coarse_flag]
  decide

example : q1AllFormedQuotientKernel 4 1 2 0 1 2 (0,1) (1,0) =
    (q1AngleRetainedAllRitzCorrectionScan 4 1 2 0 1 2).entries (0,1) (1,0) :=
  (q1_all_retained_formed_quotient_kernel 4 1 2 0 1 2 (0,1) (1,0)).1
example : q1AllFormedQuotientKernel 4 0 0 0 1 6 (1,1) (1,1) = 2 := by
  have h := (q1_all_retained_formed_quotient_kernel 4 0 0 0 1 6 (1,1) (1,1)).1
  exact h.trans (by decide)

example (N : ℕ) [NeZero N] (j l : Fin N) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    QueryCount (reflectionCompile (booleanDAGSteps
      (booleanWordCoarseProgram N.size (q1AngleFormingWidth N B d) b d).graph
      (booleanWordCoarseProgram N.size (q1AngleFormingWidth N B d) b d).output)) = 0 :=
  (q1_all_retained_formed_quotient_kernel N j l B d b i k).2.2.2.1
