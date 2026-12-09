import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshCorners
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitudeAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeAccess
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.BlockEncoding

/-! Same-word fresh mass access for the original complex new-node lift. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1MassAmplitudeRootProgram
  q1MassAmplitudeNumeratorProgram q1NodalNewNodeEntryProgram q1NodalNewNodeEntryFullProgram
  q1NodalGreenEntryPrefix q1CosWordProgram

private theorem mj_cancel_fine {H O I K : Type*} [Fintype H] [Fintype O] [Fintype I]
    [Fintype K] [DecidableEq H] (A : Matrix H O ℂ) (L : Matrix H K ℂ) (R : Matrix H I ℂ)
    (Q U : Matrix H H ℂ) (W : Matrix K O ℂ) (hQ : Qᴴ*Q=1)
    (hp : Q*A=L*W) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress A U R=Wᴴ*Qatlib.Concepts.Execution.WorkspaceCP.compress L (Q*U) R := by
  have hh := congrArg (fun X : Matrix O H ℂ => X*Q) (congrArg Matrix.conjTranspose hp)
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,hQ,Matrix.mul_one] at hh
  simp only [Qatlib.Concepts.Execution.WorkspaceCP.compress]
  rw [hh]
  simp only [Matrix.mul_assoc]

private theorem mj_partial_corner (n p : ℕ) :
    Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessFamilyFrame n (p+1))
      (reflectionProgramMatrix (q1MassFreshJOldSteps n p))
      (q1NodalNewNodeAccessRightFrame n (p+1)) =
    (q1NodalAliasFourier2D (2^n))ᴴ*
      Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessLeftFrame n (p+1))
        (reflectionProgramMatrix (q1NodalNewNodeAccessSteps n (p+1)))
        (q1NodalNewNodeAccessRightFrame n (p+1)) := by
  have hport := (q1_nodal_new_node_access_ports n (p+1)).2.2.2.2.2.2
  have hl : reflectionLegal (q1NodalNewNodeAccessFineSteps n (p+1)) :=
    (q1_nodal_qft_lift n _ (q1NodalNewNodeAccessFineWires n (p+1)) (fun _ => false)).1
  have hu : (reflectionProgramMatrix (q1NodalNewNodeAccessFineSteps n (p+1)))ᴴ*
      reflectionProgramMatrix (q1NodalNewNodeAccessFineSteps n (p+1))=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (reflectionProgramMatrix_unitary _ hl)
  have he : reflectionProgramMatrix (q1NodalNewNodeAccessSteps n (p+1)) =
      reflectionProgramMatrix (q1NodalNewNodeAccessFineSteps n (p+1))*
        reflectionProgramMatrix (q1MassFreshJOldSteps n p) := by
    change reflectionProgramMatrix (q1MassFreshJOldSteps n p ++ _)=_
    exact reflectionProgramMatrix_append _ _
  rw [he]
  exact mj_cancel_fine (q1NodalNewNodeAccessFamilyFrame n (p+1))
    (q1NodalNewNodeAccessLeftFrame n (p+1)) (q1NodalNewNodeAccessRightFrame n (p+1))
    (reflectionProgramMatrix (q1NodalNewNodeAccessFineSteps n (p+1)))
    (reflectionProgramMatrix (q1MassFreshJOldSteps n p)) (q1NodalAliasFourier2D (2^n)) hu hport

private theorem mj_coarse_unitary (N : ℕ) [NeZero N] :
    (q1NodalNewNodeCoarseFourier N)ᴴ*q1NodalNewNodeCoarseFourier N=1 ∧
      q1NodalNewNodeCoarseFourier N*(q1NodalNewNodeCoarseFourier N)ᴴ=1 := by
  have he : q1NodalNewNodeCoarseFourier N=
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (QFTMatrix N ⊗ₖ QFTMatrix N) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp only [q1NodalNewNodeCoarseFourier,Matrix.kronecker_apply,Matrix.one_apply]
    split_ifs <;> simp
  have hq := q1_grid_fourier_unitary N
  constructor <;> simp only [he,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ←Matrix.mul_kronecker_mul,hq.1,hq.2,Matrix.one_mul,Matrix.one_kronecker_one]

private theorem mj_target_fourier (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ*q1NodalNewNodeRitzLift N =
      (q1NodalNewNodeMesh N : ℂ) •
        (q1NodalNewNodeLiftFourierFamily N*(q1NodalNewNodeCoarseFourier N)ᴴ) := by
  have h := congrArg (fun X : Matrix (Q1AliasCoords N) (Q1NodalNewNodeCoords N) ℂ =>
    X*(q1NodalNewNodeCoarseFourier N)ᴴ) (q1_nodal_new_node_lift_fourier N)
  simpa only [Matrix.mul_assoc,(mj_coarse_unitary N).2,Matrix.mul_one,Matrix.smul_mul] using h

private theorem mj_mesh_pos (N : ℕ) [NeZero N] : 0<q1NodalNewNodeMesh N := by
  have hn : 0<N := NeZero.pos N
  unfold q1NodalNewNodeMesh
  positivity


private theorem mj_fourier_adjoint_norm (N : ℕ) [NeZero N] :
    ‖(q1NodalAliasFourier2D N)ᴴ‖≤1 := by
  apply isometry_norm_le
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  simpa only [Matrix.conjTranspose_conjTranspose] using (q1_nodal_alias_fourier_2d_unitary N).2

private theorem mj_base_norm (N : ℕ) [NeZero N] :
    ‖q1NodalNewNodeLiftFourierFamily N*(q1NodalNewNodeCoarseFourier N)ᴴ‖≤7 := by
  let B := q1NodalNewNodeLiftFourierFamily N*(q1NodalNewNodeCoarseFourier N)ᴴ
  have hh := mj_mesh_pos N
  have ht : (q1NodalAliasFourier2D N)ᴴ*q1NodalNewNodeRitzLift N =
      q1NodalNewNodeMesh N • B := by
    dsimp only [B]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact mj_target_fourier N
  have hn : q1NodalNewNodeMesh N * ‖B‖ ≤ 7*q1NodalNewNodeMesh N := by
    calc
      _ = ‖q1NodalNewNodeMesh N • B‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]
      _ = ‖(q1NodalAliasFourier2D N)ᴴ*q1NodalNewNodeRitzLift N‖ := congrArg norm ht.symm
      _ ≤ ‖(q1NodalAliasFourier2D N)ᴴ‖*‖q1NodalNewNodeRitzLift N‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 7*q1NodalNewNodeMesh N := by
        calc _ ≤ 1*‖q1NodalNewNodeRitzLift N‖ :=
                mul_le_mul_of_nonneg_right (mj_fourier_adjoint_norm N) (norm_nonneg _)
             _ ≤ _ := by simpa only [one_mul] using q1_nodal_new_node_lift_norm N
  nlinarith

private theorem mj_old_error (n p : ℕ) :
    ‖q1NodalNewNodeLiftFourierFamily (2^n)*(q1NodalNewNodeCoarseFourier (2^n))ᴴ -
      (128 : ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessFamilyFrame n (p+1))
        (reflectionProgramMatrix (q1MassFreshJOldSteps n p))
        (q1NodalNewNodeAccessRightFrame n (p+1))‖ ≤ 1/(2:ℝ)^(p+1) := by
  let N := 2^n
  let h := q1NodalNewNodeMesh N
  let B := q1NodalNewNodeLiftFourierFamily N*(q1NodalNewNodeCoarseFourier N)ᴴ
  let Cold := Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessFamilyFrame n (p+1))
    (reflectionProgramMatrix (q1MassFreshJOldSteps n p)) (q1NodalNewNodeAccessRightFrame n (p+1))
  let Cfull := Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessLeftFrame n (p+1))
    (reflectionProgramMatrix (q1NodalNewNodeAccessSteps n (p+1))) (q1NodalNewNodeAccessRightFrame n (p+1))
  have hh : 0<h := mj_mesh_pos N
  have ht : (q1NodalAliasFourier2D N)ᴴ*q1NodalNewNodeRitzLift N=h • B := by
    dsimp only [h,B]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact mj_target_fourier N
  have hc : Cold=(q1NodalAliasFourier2D N)ᴴ*Cfull := mj_partial_corner n p
  have he : (q1NodalAliasFourier2D N)ᴴ*
      (q1NodalNewNodeRitzLift N - (128*h : ℝ) • Cfull)=h • (B-(128:ℝ) • Cold) := by
    rw [Matrix.mul_sub,Matrix.mul_smul,ht,←hc,smul_sub,smul_smul]
    congr 1
    congr 1
    ring
  have hn : h*‖B-(128:ℝ) • Cold‖≤h/(2:ℝ)^(p+1) := by
    calc
      _ = ‖h • (B-(128:ℝ) • Cold)‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]
      _ = ‖(q1NodalAliasFourier2D N)ᴴ*(q1NodalNewNodeRitzLift N-(128*h:ℝ) • Cfull)‖ :=
        congrArg norm he.symm
      _ ≤ ‖(q1NodalAliasFourier2D N)ᴴ‖*‖q1NodalNewNodeRitzLift N-(128*h:ℝ) • Cfull‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ h/(2:ℝ)^(p+1) := by
        calc _ ≤ 1*‖q1NodalNewNodeRitzLift N-(128*h:ℝ) • Cfull‖ :=
                mul_le_mul_of_nonneg_right (mj_fourier_adjoint_norm N) (norm_nonneg _)
             _ ≤ _ := by simpa only [one_mul,N,h,Cfull] using
               (q1_nodal_new_node_access_block_encoding n (p+1)).error_le
  change ‖B-(128:ℝ) • Cold‖≤_
  exact (mul_le_mul_iff_right₀ hh).mp (by simpa only [mul_one_div] using hn)


private theorem md_true_norm (N : ℕ) [NeZero N] :
    ‖q1MassAmplitudeFamily N‖ ≤ 1 := by
  rw [q1MassAmplitudeFamily, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro a
  have h := q1_mass_amplitude_signal_error N 0 a.2.1 a.2.2 a.1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_trans (by norm_num) h.1)]
  exact h.2.1

private theorem md_mean_norm (N : ℕ) [NeZero N] (r : ℕ) :
    ‖q1MassFreshMeanDiagonal N r‖ ≤ 1 := by
  rw [q1MassFreshMeanDiagonal, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro a
  have h := q1_mass_amplitude_signal_error N r a.2.1 a.2.2 a.1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.2.2.1]
  exact h.2.2.2.1

private theorem md_mean_error (N : ℕ) [NeZero N] (r : ℕ) :
    ‖q1MassFreshMeanDiagonal N r - q1MassAmplitudeFamily N‖ ≤ 1/(2:ℝ)^r := by
  rw [q1MassFreshMeanDiagonal,q1MassAmplitudeFamily,
    Matrix.diagonal_sub,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1/(2:ℝ)^r)).mpr
  intro a
  have h := (q1_mass_amplitude_signal_error N r a.2.1 a.2.2 a.1).2.2.2.2
  simpa only [Pi.sub_apply,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using h



private theorem mj_mass_perturb {O I : Type*} [Fintype O] [Fintype I]
    (Q H : Matrix O O ℂ) (B C : Matrix O I ℂ) (d e : ℝ)
    (hH : ‖H‖≤1) (hB : ‖B‖≤7) (hd : ‖Q-H‖≤d)
    (he : ‖B-(128:ℝ) • C‖≤e) :
    ‖Q*B-(128:ℝ) • (H*C)‖≤7*d+e := by
  have hh : Q*B-(128:ℝ) • (H*C)=(Q-H)*B+H*(B-(128:ℝ) • C) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul]
    abel
  rw [hh]
  have h1 : ‖(Q-H)*B‖≤d*7 := by
    calc _ ≤ ‖Q-H‖*‖B‖ := Matrix.l2_opNorm_mul _ _
         _ ≤ ‖Q-H‖*7 := mul_le_mul_of_nonneg_left hB (norm_nonneg _)
         _ ≤ d*7 := mul_le_mul_of_nonneg_right hd (by norm_num)
  have h2 : ‖H*(B-(128:ℝ) • C)‖≤e := by
    calc _ ≤ ‖H‖*‖B-(128:ℝ) • C‖ := Matrix.l2_opNorm_mul _ _
         _ ≤ 1*‖B-(128:ℝ) • C‖ := mul_le_mul_of_nonneg_right hH (norm_nonneg _)
         _ ≤ e := by simpa only [one_mul] using he
  exact (norm_add_le _ _).trans (by nlinarith)

private theorem mj_margin (p : ℕ) :
    7*(1/(2:ℝ)^(p+4))+1/(2:ℝ)^(p+1)≤1/(2:ℝ)^p := by
  have hp : 0<(2:ℝ)^p := by positivity
  rw [pow_add,pow_add]
  norm_num
  field_simp
  nlinarith

private theorem mj_error (n p : ℕ) :
    ‖q1MassFreshJTarget n - (128:ℝ) •
      Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshJFamilyFrame n p)
        (reflectionProgramMatrix (q1MassFreshJSteps n p)) (q1MassFreshJRightFrame n p)‖≤1/(2:ℝ)^p := by
  have hc := (q1_mass_fresh_exact_corners n p).2.2.2.2
  rw [hc]
  have hd : ‖q1MassAmplitudeFamily (2^n)-q1MassFreshMeanDiagonal (2^n) (p+4)‖≤
      1/(2:ℝ)^(p+4) := by
    rw [norm_sub_rev]
    exact md_mean_error (2^n) (p+4)
  have he := mj_mass_perturb (q1MassAmplitudeFamily (2^n))
    (q1MassFreshMeanDiagonal (2^n) (p+4))
    (q1NodalNewNodeLiftFourierFamily (2^n)*(q1NodalNewNodeCoarseFourier (2^n))ᴴ)
    (Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalNewNodeAccessFamilyFrame n (p+1))
      (reflectionProgramMatrix (q1MassFreshJOldSteps n p)) (q1NodalNewNodeAccessRightFrame n (p+1)))
    (1/(2:ℝ)^(p+4)) (1/(2:ℝ)^(p+1)) (md_mean_norm (2^n) (p+4))
    (mj_base_norm (2^n)) hd (mj_old_error n p)
  apply le_trans ?_ (mj_margin p)
  simpa only [q1MassFreshJTarget,Matrix.mul_assoc] using he

private theorem mj_old_legal (n p : ℕ) : reflectionLegal (q1MassFreshJOldSteps n p) := by
  have h := (q1_nodal_new_node_access_resources n (p+1)).1
  change reflectionLegal (q1MassFreshJOldSteps n p ++ q1NodalNewNodeAccessFineSteps n (p+1)) at h
  rw [reflectionLegal_append] at h
  exact h.1

private theorem mj_resources (n p : ℕ) :
  let r := p+4
  let m := q1MassAmplitudeThresholdBits r
  let C := q1MassAmplitudeNodeBound (2^n) r
  let gs := q1MassFreshJSteps n p
  reflectionLegal gs ∧
  reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1MassFreshJWidth n p)) ℂ ∧
  QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
  gs.length = (q1NodalNewNodeAccessCoarseAdjointSteps n (p+1)).length+
    (q1NodalNewNodeAccessPhaseSteps n (p+1)).length+
    (q1NodalNewNodeAccessFrequencySteps n (p+1)).length+
    (q1MassAmplitudeAccessSteps (2^n) r).length ∧
  gs.length ≤ (q1MassFreshJOldSteps n p).length+60*C+16*m^2+30*m+1 ∧
  q1MassFreshJWidth n p = q1NodalNewNodeAccessWidth n (p+1)+
    ((q1MassAmplitudeProgram (2^n) r).nodes+(4*m+1)) := by
  dsimp only
  have hm := q1_mass_amplitude_access_resources (2^n) (p+4)
  have hl : reflectionLegal (q1MassFreshJSteps n p) := by
    rw [q1MassFreshJSteps,reflectionLegal_append]
    exact ⟨knownWireMapList_legal _ _ (mj_old_legal n p),
      knownWireMapList_legal _ _ hm.1⟩
  refine ⟨hl,reflectionProgramMatrix_unitary _ hl,queryCount_reflectionCompile _,
    gateCount_reflectionCompile _,?_,?_,?_⟩
  · simp only [q1MassFreshJSteps,q1MassFreshJMassSteps,q1MassFreshJOldSteps,
      List.length_append,List.length_map]
  · have hb := hm.2.2.2.2.1
    simp only [q1MassFreshJSteps,q1MassFreshJMassSteps,List.length_append,List.length_map]
    omega
  · simp only [q1MassFreshJWidth,q1MassFreshWidth,q1MassFreshAux,one_mul]


/-- The actual fresh-bank word accesses the original mass-weighted complex lift. -/
theorem q1_mass_fresh_J_access :
  ∀ n p : ℕ,
  let r := p+4
  let m := q1MassAmplitudeThresholdBits r
  let C := q1MassAmplitudeNodeBound (2^n) r
  let gs := q1MassFreshJSteps n p
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshJTarget n) (reflectionProgramMatrix gs)
    (q1MassFreshJFamilyFrame n p) (q1MassFreshJRightFrame n p) 128 (1/(2:ℝ)^p) ∧
  reflectionLegal gs ∧
  reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1MassFreshJWidth n p)) ℂ ∧
  QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
  gs.length = (q1NodalNewNodeAccessCoarseAdjointSteps n (p+1)).length+
    (q1NodalNewNodeAccessPhaseSteps n (p+1)).length+
    (q1NodalNewNodeAccessFrequencySteps n (p+1)).length+
    (q1MassAmplitudeAccessSteps (2^n) r).length ∧
  gs.length ≤ (q1MassFreshJOldSteps n p).length+60*C+16*m^2+30*m+1 ∧
  q1MassFreshJWidth n p = q1NodalNewNodeAccessWidth n (p+1)+
    ((q1MassAmplitudeProgram (2^n) r).nodes+(4*m+1)) := by
  intro n p
  dsimp only
  have hr := mj_resources n p
  dsimp only at hr
  have hf := q1_mass_fresh_exact_corners n p
  refine ⟨?_,hr⟩
  exact ⟨hr.2.1,hf.2.1,hf.2.2.1,by norm_num,by positivity,mj_error n p⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
