import QuantumAlgorithmResearch.DenseHistory.DyadicPauliClockEvolution
import QuantumAlgorithmResearch.DenseHistory.PaidLocalY
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
The actual known word E ++ Y ++ literal-adjoint(E), on the exact common
register and initialization frame of DyadicPauliClockEvolution. Y is the
paid local center observable, with its proved strong frame intertwining.

The complete output error includes all source/OAA work, passive clocks,
predicate flag and AND scratch. The first residual is propagated by the
actual full-space unitaries Y and E-adjoint. Only the ideal trajectory
returns to the comparison frame before applying the existing inverse
error estimate. No reset or ideal action on dirty work is assumed.

All finite source packets and controller precisions are those of the same
actual E. The empty pulse list still executes the paid Y word; n=0 uses
the actual empty local observable word. No coefficient corner, state
preparation, weighted signal, purifier or AE construction is added.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.PauliClockObservableSandwich

open Matrix TaylorFiniteInstructions
open FiniteKnownControlWord DyadicClockPulses
open scoped Classical Matrix.Norms.L2Operator

def instructions (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) : List (Instruction
      (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps+n+2*q+2)) :=
  (DyadicPauliClockEvolution.instructions n R hRn q s h J ps ++
    PaidLocalY.instructions (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps) n (2*q)) ++
      wordAdjoint (DyadicPauliClockEvolution.instructions n R hRn q s h J ps)

def inverseInstructions (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) : List (Instruction
      (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps+n+2*q+2)) :=
  wordAdjoint (instructions n R hRn q s h J ps)

noncomputable def target (n R q : ℕ) (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    Matrix (Reg n × Reg (2*q)) (Reg n × Reg (2*q)) ℂ :=
  (DyadicPauliClockEvolution.target n R q h J ps)ᴴ * PaidLocalY.target n (2*q) *
    DyadicPauliClockEvolution.target n R q h J ps

/-- Unitarity is derived from the actual compiled list's original-cut targets. -/
theorem evolutionTarget_unitary (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    DyadicPauliClockEvolution.target n R q h J ps ∈
      Matrix.unitaryGroup (Reg n × Reg (2*q)) ℂ := by
  have hu := PredicatePauliPulseSequence.targetProduct_unitary n R h J
    (DyadicPauliClockEvolution.compilePulses n R hRn q s h J ps)
  rw [DyadicPauliClockEvolution.targetProduct_compile] at hu
  exact hu

theorem target_unitary (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    target n R q h J ps ∈ Matrix.unitaryGroup (Reg n × Reg (2*q)) ℂ :=
  (Matrix.unitaryGroup _ ℂ).mul_mem
    ((Matrix.unitaryGroup _ ℂ).mul_mem
      (adjoint_unitary (evolutionTarget_unitary n R hRn q s h J ps))
      (PaidLocalY.target_unitary n (2*q)))
    (evolutionTarget_unitary n R hRn q s h J ps)

theorem instructions_matrix (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    matrix (instructions n R hRn q s h J ps)=
      (matrix (DyadicPauliClockEvolution.instructions n R hRn q s h J ps))ᴴ *
        matrix (PaidLocalY.instructions
          (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps) n (2*q)) *
        matrix (DyadicPauliClockEvolution.instructions n R hRn q s h J ps) := by
  simp only [instructions,matrix_append]
  rw [matrix_wordAdjoint _ (DyadicPauliClockEvolution.resources n R hRn q s h J ps).1]
  exact (Matrix.mul_assoc _ _ _).symm

private theorem sandwich_error {O I : Type*} [Fintype O] [DecidableEq O]
    [Fintype I] [DecidableEq I] (E Y : Matrix O O ℂ) (F : Matrix O I ℂ)
    (U Z : Matrix I I ℂ) (hE : E ∈ Matrix.unitaryGroup O ℂ)
    (hY : Y ∈ Matrix.unitaryGroup O ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup I ℂ) (hYF : Y*F=F*Z) (ε : ℝ)
    (hf : ∀ Ψ : Qatlib.Foundations.PureStateMath.QState I,
      ‖toEuclidean_fromVec (E*ᵥ(F*ᵥΨ)-F*ᵥ(U*ᵥΨ))‖ ≤ ε*‖toEuclidean_fromVec Ψ‖)
    (hi : ∀ Ψ : Qatlib.Foundations.PureStateMath.QState I,
      ‖toEuclidean_fromVec (Eᴴ*ᵥ(F*ᵥΨ)-F*ᵥ(Uᴴ*ᵥΨ))‖ ≤ ε*‖toEuclidean_fromVec Ψ‖)
    (Ψ : Qatlib.Foundations.PureStateMath.QState I) :
    ‖toEuclidean_fromVec ((Eᴴ*Y*E)*ᵥ(F*ᵥΨ)-F*ᵥ((Uᴴ*Z*U)*ᵥΨ))‖ ≤
      (2*ε)*‖toEuclidean_fromVec Ψ‖ := by
  have hy : Y*ᵥ(F*ᵥ(U*ᵥΨ))=F*ᵥ(Z*ᵥ(U*ᵥΨ)) := by
    have hh := congrArg (fun A => A*ᵥ(U*ᵥΨ)) hYF
    simpa only [← Matrix.mulVec_mulVec] using hh
  have he : (Eᴴ*Y*E)*ᵥ(F*ᵥΨ)-F*ᵥ((Uᴴ*Z*U)*ᵥΨ)=
      Eᴴ*ᵥ(Y*ᵥ(E*ᵥ(F*ᵥΨ)-F*ᵥ(U*ᵥΨ)))+
        (Eᴴ*ᵥ(F*ᵥ(Z*ᵥ(U*ᵥΨ)))-F*ᵥ(Uᴴ*ᵥ(Z*ᵥ(U*ᵥΨ)))) := by
    simp only [← Matrix.mulVec_mulVec,Matrix.mulVec_sub]
    rw [hy]
    abel
  have hnE := norm_applyGate_of_mem_unitaryGroup (adjoint_unitary hE)
    (Y*ᵥ(E*ᵥ(F*ᵥΨ)-F*ᵥ(U*ᵥΨ)))
  have hnY := norm_applyGate_of_mem_unitaryGroup hY (E*ᵥ(F*ᵥΨ)-F*ᵥ(U*ᵥΨ))
  have hnZ := norm_applyGate_of_mem_unitaryGroup hZ (U*ᵥΨ)
  have hnU := norm_applyGate_of_mem_unitaryGroup hU Ψ
  simp only [ApplyGate] at hnE hnY hnZ hnU
  rw [he]
  calc
    _ ≤ ‖toEuclidean_fromVec (Eᴴ*ᵥ(Y*ᵥ(E*ᵥ(F*ᵥΨ)-F*ᵥ(U*ᵥΨ))))‖+
        ‖toEuclidean_fromVec
          (Eᴴ*ᵥ(F*ᵥ(Z*ᵥ(U*ᵥΨ)))-F*ᵥ(Uᴴ*ᵥ(Z*ᵥ(U*ᵥΨ))))‖ := norm_add_le _ _
    _ = ‖toEuclidean_fromVec (E*ᵥ(F*ᵥΨ)-F*ᵥ(U*ᵥΨ))‖+
        ‖toEuclidean_fromVec
          (Eᴴ*ᵥ(F*ᵥ(Z*ᵥ(U*ᵥΨ)))-F*ᵥ(Uᴴ*ᵥ(Z*ᵥ(U*ᵥΨ))))‖ := by rw [hnE,hnY]
    _ ≤ ε*‖toEuclidean_fromVec Ψ‖+ε*‖toEuclidean_fromVec (Z*ᵥ(U*ᵥΨ))‖ :=
      add_le_add (hf Ψ) (hi (Z*ᵥ(U*ᵥΨ)))
    _ = (2*ε)*‖toEuclidean_fromVec Ψ‖ := by rw [hnZ,hnU]; ring

/-- Complete actual E-adjoint/Y/E output on the same original-cut common frame. -/
theorem output_error (n R : ℕ) (hRn : R ≤ n) (q s : ℕ) (h J : ℕ → ℚ)
    (ps : List (Pulse q)) (Ψ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*q))) :
    ‖toEuclidean_fromVec
      (matrix (instructions n R hRn q s h J ps)*ᵥ
          (DyadicPauliClockEvolution.initialFrame n R hRn q s h J ps*ᵥΨ)-
        DyadicPauliClockEvolution.initialFrame n R hRn q s h J ps*ᵥ
          (target n R q h J ps*ᵥΨ))‖ ≤
      (2*((ps.length:ℝ)/(2:ℝ)^s))*‖toEuclidean_fromVec Ψ‖ := by
  have hE := (DyadicPauliClockEvolution.resources n R hRn q s h J ps).1
  have hi : ∀ Φ : Qatlib.Foundations.PureStateMath.QState (Reg n × Reg (2*q)),
      ‖toEuclidean_fromVec
        ((matrix (DyadicPauliClockEvolution.instructions n R hRn q s h J ps))ᴴ*ᵥ
            (DyadicPauliClockEvolution.initialFrame n R hRn q s h J ps*ᵥΦ)-
          DyadicPauliClockEvolution.initialFrame n R hRn q s h J ps*ᵥ
            ((DyadicPauliClockEvolution.target n R q h J ps)ᴴ*ᵥΦ))‖ ≤
        ((ps.length:ℝ)/(2:ℝ)^s)*‖toEuclidean_fromVec Φ‖ := by
    intro Φ
    simpa only [DyadicPauliClockEvolution.inverseInstructions,matrix_wordAdjoint _ hE] using
      DyadicPauliClockEvolution.inverse_output_error n R hRn q s h J ps Φ
  rw [instructions_matrix]
  exact sandwich_error _ _ _ _ _ (reflectionProgramMatrix_unitary _ hE)
    (PaidLocalY.instructions_unitary _ n (2*q))
    (evolutionTarget_unitary n R hRn q s h J ps) (PaidLocalY.target_unitary n (2*q))
    (PaidLocalY.intertwining _ n (2*q)) _
    (DyadicPauliClockEvolution.output_error n R hRn q s h J ps) hi Ψ

theorem instructions_legal (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    reflectionLegal ((instructions n R hRn q s h J ps).map interpret) := by
  simp only [instructions,List.map_append,reflectionLegal_append]
  refine ⟨⟨(DyadicPauliClockEvolution.resources n R hRn q s h J ps).1,
    PaidLocalY.instructions_legal _ n (2*q)⟩,?_⟩
  rw [interpret_wordAdjoint]
  exact reflectionAdjoint_legal _ (DyadicPauliClockEvolution.resources n R hRn q s h J ps).1

theorem instructions_unitary (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    matrix (instructions n R hRn q s h J ps) ∈ Matrix.unitaryGroup
      (Reg (DyadicPauliClockEvolution.commonWork n R hRn q s h J ps+n+2*q+2)) ℂ :=
  reflectionProgramMatrix_unitary _ (instructions_legal n R hRn q s h J ps)

theorem instructions_length (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    (instructions n R hRn q s h J ps).length=
      2*(DyadicPauliClockEvolution.instructions n R hRn q s h J ps).length+
        (if 0<n then 5 else 0) := by
  simp only [instructions,List.length_append,wordAdjoint_length,PaidLocalY.instructions_length]
  omega

theorem resources (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    reflectionLegal ((instructions n R hRn q s h J ps).map interpret) ∧
      QueryCount (reflectionCompile ((instructions n R hRn q s h J ps).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions n R hRn q s h J ps).map interpret))=
        2*(DyadicPauliClockEvolution.instructions n R hRn q s h J ps).length+
          (if 0<n then 5 else 0) := by
  refine ⟨instructions_legal n R hRn q s h J ps,queryCount_reflectionCompile _,?_⟩
  simpa only [gateCount_reflectionCompile,List.length_map] using
    instructions_length n R hRn q s h J ps

theorem inverse_matrix (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    matrix (inverseInstructions n R hRn q s h J ps)=
      (matrix (instructions n R hRn q s h J ps))ᴴ :=
  matrix_wordAdjoint _ (instructions_legal n R hRn q s h J ps)

theorem inverse_resources (n R : ℕ) (hRn : R ≤ n) (q s : ℕ)
    (h J : ℕ → ℚ) (ps : List (Pulse q)) :
    reflectionLegal ((inverseInstructions n R hRn q s h J ps).map interpret) ∧
      (inverseInstructions n R hRn q s h J ps).length=(instructions n R hRn q s h J ps).length ∧
      QueryCount (reflectionCompile ((inverseInstructions n R hRn q s h J ps).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions n R hRn q s h J ps).map interpret))=
        2*(DyadicPauliClockEvolution.instructions n R hRn q s h J ps).length+
          (if 0<n then 5 else 0) := by
  refine ⟨?_,wordAdjoint_length _,queryCount_reflectionCompile _,?_⟩
  · rw [inverseInstructions,interpret_wordAdjoint]
    exact reflectionAdjoint_legal _ (instructions_legal n R hRn q s h J ps)
  · simpa only [gateCount_reflectionCompile,List.length_map,inverseInstructions,wordAdjoint_length] using
      instructions_length n R hRn q s h J ps

end QuantumAlgorithmResearch.DenseHistory.PauliClockObservableSandwich
