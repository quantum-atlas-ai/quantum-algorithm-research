import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FormedQuotient
import Mathlib.LinearAlgebra.Matrix.Notation
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGBilinearQuotientData
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

open Matrix QuantumAlgorithmResearch.RitzQuantumAccess
open scoped Classical BigOperators
set_option autoImplicit false

example (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (L_K L_W : ℕ) (hK : K.natAbs.size ≤ L_K)
    (hL : ∀ i m, (L i m).natAbs.size ≤ L_K)
    (hW : ∀ m n, (W m n).natAbs.size ≤ L_W) :
    ∀ i k s, (q1FormingCoefficients K L W i k s).natAbs.size ≤ max L_K L_W :=
  q1_forming_coefficients_bits K L W L_K L_W hK hL hW

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_forming_coefficients_bits

example (K : ℤ)
    (L : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ) (W : Matrix (Fin 3) (Fin 3) ℤ)
    (d b L_K L_W : ℕ) (hK : K.natAbs.size ≤ L_K)
    (hL : ∀ i m, (L i m).natAbs.size ≤ L_K)
    (hW : ∀ m n, (W m n).natAbs.size ≤ L_W) :
    ∀ i k, q1FormedQuotientKernel (max L_K L_W) K L W d b i k =
      (q1IntegerRitzCorrectionScan K L W d b).entries i k :=
  q1_correction_formed_quotient_kernel K L W d b L_K L_W hK hL hW

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_correction_formed_quotient_kernel

example (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j,l) ≠ (0,0)) (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    let w := q1AngleFormingWidth N B d
    let V := booleanWordBilinearQuotientWidth w b d
    let p := booleanWordBilinearQuotientProgram w b d
    let gs := booleanDAGSteps p.graph p.output
    q1AngleFormedQuotientKernel N j l B d b i k =
      (q1AngleRetainedRitzCorrectionScan N j l B d b).entries i k ∧
      reflectionLegal gs ∧
      gs.length ≤ 600*V^2+511*V+7260*w^2+27000*w+19263 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      16*(w+1)+p.nodes+(V+3) ≤ 20*V^2+18*V+242*w^2+916*w+661 :=
  q1_angle_retained_formed_quotient_kernel N j l hne B d b i k

#print axioms QuantumAlgorithmResearch.RitzQuantumAccess.q1_angle_retained_formed_quotient_kernel

private def suppliedL : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ := fun i =>
  if i=(0,0) then ![1,2,-1] else ![2,-1,3]
private def suppliedW : Matrix (Fin 3) (Fin 3) ℤ := !![1,3,0; -2,1,4; 5,0,-1]

example : q1FormedQuotientKernel 3 (2) suppliedL suppliedW 0 0 (0,0) (1,1) = 1 := by
  have h := q1_correction_formed_quotient_kernel (2) suppliedL suppliedW 0 0 3 3
    (by decide) (by decide) (by decide) (0,0) (1,1)
  exact h.trans (by decide)

example : q1FormedQuotientKernel 3 (-2) suppliedL suppliedW 0 0 (0,0) (1,1) = 1 := by
  have h := q1_correction_formed_quotient_kernel (-2) suppliedL suppliedW 0 0 3 3
    (by decide) (by decide) (by decide) (0,0) (1,1)
  exact h.trans (by decide)

example : q1FormedQuotientKernel 3 (2) suppliedL suppliedW 0 0 (1,1) (0,0) = 9 := by
  have h := q1_correction_formed_quotient_kernel (2) suppliedL suppliedW 0 0 3 3
    (by decide) (by decide) (by decide) (1,1) (0,0)
  exact h.trans (by decide)

example : q1FormedQuotientKernel 3 (2) suppliedL suppliedW 1 2 (0,0) (1,1) = 3 := by
  have h := q1_correction_formed_quotient_kernel (2) suppliedL suppliedW 1 2 3 3
    (by decide) (by decide) (by decide) (0,0) (1,1)
  exact h.trans (by decide)

example : q1FormedQuotientKernel 3 (0) suppliedL suppliedW 0 0 (0,0) (1,1) = 0 := by
  have h := q1_correction_formed_quotient_kernel (0) suppliedL suppliedW 0 0 3 3
    (by decide) (by decide) (by decide) (0,0) (1,1)
  exact h.trans (by decide)

-- A genuinely negative noninteger correction is formed before division.
private def floorL : Matrix (Fin 2 × Fin 2) (Fin 3) ℤ := fun _ => ![1,0,0]
private def floorW : Matrix (Fin 3) (Fin 3) ℤ := !![-1,0,0; 0,0,0; 0,0,0]
example : q1FormedQuotientKernel 2 2 floorL floorW 0 0 (0,0) (1,1) = -1 := by
  have h := q1_correction_formed_quotient_kernel 2 floorL floorW 0 0 2 2
    (by decide) (by decide) (by decide) (0,0) (1,1)
  exact h.trans (by decide)

-- No extra component word bound is assumed for this actual nonzero frequency.
example : q1AngleFormedQuotientKernel 4 1 2 0 1 2 (0,1) (1,0) =
    (q1AngleRetainedRitzCorrectionScan 4 1 2 0 1 2).entries (0,1) (1,0) :=
  (q1_angle_retained_formed_quotient_kernel 4 1 2 (by decide) 0 1 2 (0,1) (1,0)).1

example : q1AngleFormingWidth 4 0 1 = 29 := by decide
example : booleanWordBilinearQuotientWidth (q1AngleFormingWidth 4 0 1) 2 1 = 125 := by decide

-- At arbitrary B/d/b the original initial-word input is the same-size static graph.
example (N : ℕ) [NeZero N] (j l : Fin N) (hne : (j,l) ≠ (0,0))
    (B d b : ℕ) (i k : Fin 2 × Fin 2) :
    QueryCount (reflectionCompile (booleanDAGSteps
      (booleanWordBilinearQuotientProgram (q1AngleFormingWidth N B d) b d).graph
      (booleanWordBilinearQuotientProgram (q1AngleFormingWidth N B d) b d).output)) = 0 :=
  (q1_angle_retained_formed_quotient_kernel N j l hne B d b i k).2.2.2.1
