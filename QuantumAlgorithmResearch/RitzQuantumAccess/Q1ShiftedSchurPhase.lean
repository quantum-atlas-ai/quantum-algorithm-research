import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurPhaseData
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-! Actual raw-basis execution. The same fixed phase word is proved against
its actual CNOT-prepared raw basis, without a promised correct phase matrix.
The adjoint prefix restores the entire original basis, including copy scratch.
The clean four-tag readback is proved separately in Q1ShiftedSchurPhaseClean;
the raw theorem here retains the actual phase on arbitrary dirty input.
No full-column or controlled-external-call certificate is claimed here. -/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical
set_option autoImplicit false

def q1ShiftedSchurPreparePairs (n : ℕ) :
    List (Fin (q1NodalNewNodePhaseWidth n) × Fin (q1NodalNewNodePhaseWidth n)) :=
  (List.finRange n).map (fun j =>
    (q1NodalNewNodePhaseFrequencyWire n 0 j,q1NodalNewNodePhaseFrequencyWire n 1 j)) ++
    [(q1NodalNewNodePhaseParityWire n 0,q1NodalNewNodePhaseParityWire n 1)]

def q1ShiftedSchurPreparedBasis (n : ℕ) (x : Reg (q1NodalNewNodePhaseWidth n)) :
    Reg (q1NodalNewNodePhaseWidth n) :=
  (q1ShiftedSchurPreparePairs n).foldl
    (fun s p => Function.update s p.2 (s p.2 ^^ s p.1)) x

private theorem sp_pair_distinct (n : ℕ)
    (p : Fin (q1NodalNewNodePhaseWidth n) × Fin (q1NodalNewNodePhaseWidth n))
    (hp : p ∈ q1ShiftedSchurPreparePairs n) : p.1 ≠ p.2 := by
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    intro h
    have hv := congrArg Fin.val h
    dsimp [q1NodalNewNodePhaseFrequencyWire] at hv
    have := j.isLt
    omega
  · have hp' := List.mem_singleton.mp hp
    subst p
    intro h
    have hv := congrArg Fin.val h
    dsimp [q1NodalNewNodePhaseParityWire] at hv
    omega

private theorem sp_cnots_run {W : ℕ} (ps : List (Fin W × Fin W))
    (hp : ∀ p ∈ ps, p.1 ≠ p.2) (x : Reg W) :
    Run 1 (reflectionCompile (ps.map (fun p => Sum.inr p))) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (ps.foldl (fun s p => Function.update s p.2 (s p.2 ^^ s p.1)) x) := by
  induction ps generalizing x with
  | nil => simp [reflectionCompile]
  | cons p ps ih =>
      simp only [List.map_cons,reflectionCompile,List.map_cons,run_gate,List.foldl_cons]
      change Run 1 (reflectionCompile (ps.map (fun p => Sum.inr p)))
        (ApplyGate (cnotGate W p.1 p.2) (Qatlib.Foundations.PureStateMath.Ket x)) = _
      rw [applyGate_cnotGate_ket W p.1 p.2 (hp p List.mem_cons_self)]
      exact ih (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) _

private theorem sp_prepare_legal (n : ℕ) :
    reflectionLegal ((q1ShiftedSchurPreparePairs n).map (fun p => Sum.inr p)) := by
  intro g hg
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
  exact sp_pair_distinct n p hp

/-- This uses the actual old full matrix and actual reversed/adjointed list.
It does not take a desired diagonal phase as input. -/
theorem q1_shifted_schur_middle_adjoint_raw (n : ℕ)
    (x : Reg (q1NodalNewNodePhaseWidth n)) :
    Run 1 (reflectionCompile (reflectionAdjoint (q1NodalNewNodePhaseSteps n))) (Qatlib.Foundations.PureStateMath.Ket x) =
      star (q1NodalNewNodePhaseRawValue n x) • Qatlib.Foundations.PureStateMath.Ket x := by
  rw [run_reflectionCompile,
    reflectionAdjoint_matrix _ (q1_nodal_new_node_phase_resources.1 n).1,
    (q1_nodal_new_node_phase_matrix n).1,q1NodalNewNodePhaseTarget,
    Matrix.diagonal_conjTranspose,applyGate_diagonal_ket]
  rfl

private theorem sp_wire_diagonal (W : ℕ) (w : Fin W) (d : Bool → ℂ) (x : Reg W) :
    ApplyGate (wireGate W w (Matrix.diagonal d)) (Qatlib.Foundations.PureStateMath.Ket x) = d (x w) • Qatlib.Foundations.PureStateMath.Ket x := by
  rw [applyGate_wireGate_ket]
  have hup : Function.update x w (x w) = x := Function.update_eq_self w x
  cases hx : x w <;> simp only [Matrix.diagonal_apply,if_true,if_false,
    Bool.false_eq_true,Bool.true_eq_false,zero_smul,add_zero,zero_add]
  all_goals rw [hx] at hup; rw [hup]

private theorem sp_final_i (n : ℕ) (x : Reg (q1NodalNewNodePhaseWidth n)) :
    Run 1 (reflectionCompile
      [.inl (q1NodalNewNodePhaseParityWire n 1,Rz (Real.pi/2))]) (Qatlib.Foundations.PureStateMath.Ket x) =
      (if x (q1NodalNewNodePhaseParityWire n 1) then Complex.I else 1) • Qatlib.Foundations.PureStateMath.Ket x := by
  rw [run_reflectionCompile]
  simp only [reflectionProgramMatrix,Matrix.one_mul,reflectionGateMatrix]
  rw [Rz,sp_wire_diagonal]
  simp only [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]

/-- Complete actual phase-word semantics at its true raw prepared basis.
Every original bit, including any copy bank, is restored. Clean special phases
require the finite prepared-basis readback stated below, not a new oracle. -/
theorem q1_shifted_schur_phase_raw_run (n : ℕ)
    (x : Reg (q1NodalNewNodePhaseWidth n)) :
    Run 1 (reflectionCompile (q1ShiftedSchurPhaseSteps n)) (Qatlib.Foundations.PureStateMath.Ket x) =
      (star (q1NodalNewNodePhaseRawValue n (q1ShiftedSchurPreparedBasis n x)) *
        (if x (q1NodalNewNodePhaseParityWire n 1) then Complex.I else 1)) • Qatlib.Foundations.PureStateMath.Ket x := by
  let T : List (ReflectionGate (q1NodalNewNodePhaseWidth n)) :=
    (q1ShiftedSchurPreparePairs n).map (fun p => Sum.inr p)
  have hTleg : reflectionLegal T := sp_prepare_legal n
  have hT : Run 1 (reflectionCompile T) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (q1ShiftedSchurPreparedBasis n x) :=
    sp_cnots_run _ (sp_pair_distinct n) x
  have hTi : Run 1 (reflectionCompile (reflectionAdjoint T))
      (Qatlib.Foundations.PureStateMath.Ket (q1ShiftedSchurPreparedBasis n x)) = Qatlib.Foundations.PureStateMath.Ket x := by
    rw [← hT,run_reflectionCompile,run_reflectionCompile,reflectionAdjoint_matrix _ hTleg]
    change (reflectionProgramMatrix T)ᴴ *ᵥ (reflectionProgramMatrix T *ᵥ Qatlib.Foundations.PureStateMath.Ket x) = _
    rw [Matrix.mulVec_mulVec]
    have hu := reflectionProgramMatrix_unitary T hTleg
    rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose] at hu
    rw [hu,Matrix.one_mulVec]
  have hword : q1ShiftedSchurPhaseSteps n = T ++
      reflectionAdjoint (q1NodalNewNodePhaseSteps n) ++ reflectionAdjoint T ++
      [.inl (q1NodalNewNodePhaseParityWire n 1,Rz (Real.pi/2))] := by
    simp [T,q1ShiftedSchurPreparePairs,q1ShiftedSchurPhaseSteps,
      q1ShiftedSchurPhaseCopySteps,q1ShiftedSchurPhaseTagSteps,
      reflectionAdjoint,reflectionGateAdjoint,List.append_assoc,Function.comp_def]
  rw [hword]
  simp only [reflectionCompile_append,run_append]
  rw [hT,q1_shifted_schur_middle_adjoint_raw,run_reflectionCompile_smul,hTi,
    run_reflectionCompile_smul,sp_final_i]
  simp only [smul_smul]

end QuantumAlgorithmResearch.RitzQuantumAccess
