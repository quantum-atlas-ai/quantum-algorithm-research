import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassFreshCorners
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassAmplitudeAccess
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectAccess
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Basic
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding

/-! The actual two-bank word accesses the full dimensionless mass-weighted Ritz family. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false
attribute [local irreducible] q1MassAmplitudeProgram q1NodalDirectEntryProgram
  q1NodalNewNodeEntryProgram q1NodalGreenEntryPrefix q1CosWordProgram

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

private theorem md_resources (N p : ℕ) :
    let r := p+6
    let m := q1MassAmplitudeThresholdBits r
    let C := q1MassAmplitudeNodeBound N r
    let gs := q1MassFreshGeneralSteps N p
    reflectionLegal gs ∧
    reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1MassFreshGeneralWidth N p)) ℂ ∧
    QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
    gs.length = 2*(q1MassAmplitudeAccessSteps N r).length+
      (q1NodalDirectFrequencySteps N (p+1)).length ∧
    gs.length ≤ (q1NodalDirectFrequencySteps N (p+1)).length+
      2*(60*C+16*m^2+30*m+1) ∧
    q1MassFreshGeneralWidth N p = q1NodalDirectFrequencyWidth N (p+1)+
      2*((q1MassAmplitudeProgram N r).nodes+(4*m+1)) := by
  dsimp only
  have hm := q1_mass_amplitude_access_resources N (p+6)
  have ho := (q1_tail_matrix_resources (2*N.size)
    (q1NodalDirectEntryThresholdBits (p+1)) (q1NodalDirectEntryProgram N (p+1))).1
  have hl : reflectionLegal (q1MassFreshGeneralSteps N p) := by
    rw [q1MassFreshGeneralSteps,reflectionLegal_append,reflectionLegal_append]
    exact ⟨⟨knownWireMapList_legal _ _ hm.1,
      knownWireMapList_legal _ _ ho⟩,knownWireMapList_legal _ _ hm.1⟩
  have hlen : (q1MassFreshGeneralSteps N p).length =
      2*(q1MassAmplitudeAccessSteps N (p+6)).length+
        (q1NodalDirectFrequencySteps N (p+1)).length := by
    simp only [q1MassFreshGeneralSteps,q1MassFreshGeneralMassSteps,List.length_append,List.length_map]
    omega
  refine ⟨hl,reflectionProgramMatrix_unitary _ hl,queryCount_reflectionCompile _,
    gateCount_reflectionCompile _,hlen,?_,rfl⟩
  rw [hlen]
  have hb := hm.2.2.2.2.1
  omega

private theorem md_triple_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : Matrix I I ℂ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) (hC : ‖C‖ ≤ c) :
    ‖A*B*C‖ ≤ a*b*c := by
  calc
    ‖A*B*C‖ ≤ ‖A*B‖*‖C‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖A‖*‖B‖)*‖C‖ := mul_le_mul_of_nonneg_right
      (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (a*b)*c := mul_le_mul
      (mul_le_mul hA hB (norm_nonneg _) ha) hC (norm_nonneg _) (mul_nonneg ha hb)

private theorem md_sandwich_error {I : Type*} [Fintype I] [DecidableEq I]
    (Q H D E : Matrix I I ℂ) (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hQ : ‖Q‖ ≤ 1) (hH : ‖H‖ ≤ 1) (hD : ‖D‖ ≤ 12)
    (hΔ : ‖H-Q‖ ≤ δ) (hE : ‖D-E‖ ≤ ε) :
    ‖Q*D*Q-H*E*H‖ ≤ ε+24*δ := by
  have hΔ' : ‖Q-H‖ ≤ δ := by rw [norm_sub_rev]; exact hΔ
  have he : Q*D*Q-H*E*H =
      (Q-H)*D*Q + H*D*(Q-H) + H*(D-E)*H := by
    simp only [Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖(Q-H)*D*Q+H*D*(Q-H)‖+‖H*(D-E)*H‖ := norm_add_le _ _
    _ ≤ (‖(Q-H)*D*Q‖+‖H*D*(Q-H)‖)+‖H*(D-E)*H‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (δ*12*1+1*12*δ)+1*ε*1 := add_le_add
      (add_le_add (md_triple_bound _ _ _ δ 12 1 hδ (by norm_num) hΔ' hD hQ)
        (md_triple_bound _ _ _ 1 12 δ (by norm_num) (by norm_num) hH hD hΔ'))
      (md_triple_bound _ _ _ 1 ε 1 (by norm_num) hε hH hE hH)
    _ = ε+24*δ := by ring

private theorem md_precision (p : ℕ) :
    1/(2:ℝ)^(p+1)+24*(1/(2:ℝ)^(p+6)) ≤ 1/(2:ℝ)^p := by
  have hp : 0 < (2:ℝ)^p := by positivity
  rw [pow_add,pow_add]
  norm_num
  field_simp
  nlinarith

private theorem md_error (N : ℕ) [NeZero N] (p : ℕ) :
    ‖q1MassFreshGeneralTarget N - (128:ℝ) •
      Qatlib.Concepts.Execution.WorkspaceCP.compress (q1MassFreshGeneralFrame N p)
        (reflectionProgramMatrix (q1MassFreshGeneralSteps N p)) (q1MassFreshGeneralFrame N p)‖ ≤
      1/(2:ℝ)^p := by
  have hc := (q1_mass_fresh_D_exact_corner_all_sizes N p).2
  rw [hc,q1MassFreshGeneralTarget]
  have he := md_sandwich_error (q1MassAmplitudeFamily N)
    (q1MassFreshMeanDiagonal N (p+6)) (q1NodalRationalRitzFamily N)
    ((128:ℝ) • Qatlib.Concepts.Execution.WorkspaceCP.compress (q1NodalDirectFrequencyFrame N (p+1))
      (reflectionProgramMatrix (q1NodalDirectFrequencySteps N (p+1)))
      (q1NodalDirectFrequencyFrame N (p+1)))
    (1/(2:ℝ)^(p+6)) (1/(2:ℝ)^(p+1)) (by positivity) (by positivity)
    (md_true_norm N) (md_mean_norm N (p+6))
    (q1_nodal_rational_ritz_family_norm N) (md_mean_error N (p+6))
    (q1_nodal_direct_frequency_block_encoding_all_sizes N (p+1)).error_le
  simp only [Matrix.mul_smul,Matrix.smul_mul] at he
  exact he.trans (md_precision p)

/-- For every positive grid size, the same paid two-bank word encodes the
complete dimensionless mass-weighted family. Both mass calls retain the full
old workspace and have independent auxiliary tails. This is not a literal
fine-label alias-packing or global end-to-end resource theorem. -/
theorem q1_mass_fresh_D_access_all_sizes :
∀ (N : ℕ) [NeZero N] (p : ℕ),
  let r := p+6
  let m := q1MassAmplitudeThresholdBits r
  let C := q1MassAmplitudeNodeBound N r
  let gs := q1MassFreshGeneralSteps N p
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshGeneralTarget N) (reflectionProgramMatrix gs)
    (q1MassFreshGeneralFrame N p) (q1MassFreshGeneralFrame N p) 128 (1/(2:ℝ)^p) ∧
  reflectionLegal gs ∧
  reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1MassFreshGeneralWidth N p)) ℂ ∧
  QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
  gs.length = 2*(q1MassAmplitudeAccessSteps N r).length+
    (q1NodalDirectFrequencySteps N (p+1)).length ∧
  gs.length ≤ (q1NodalDirectFrequencySteps N (p+1)).length+
    2*(60*C+16*m^2+30*m+1) ∧
  q1MassFreshGeneralWidth N p = q1NodalDirectFrequencyWidth N (p+1)+
    2*((q1MassAmplitudeProgram N r).nodes+(4*m+1)) := by
  intro N _ p
  dsimp only
  have hr := md_resources N p
  have hi := (q1_mass_fresh_D_exact_corner_all_sizes N p).1
  refine ⟨?_,hr⟩
  exact ⟨hr.2.1,hi,hi,by norm_num,by positivity,md_error N p⟩


/-- The same paid two-bank word encodes the complete mass-weighted dimensionless family. -/
theorem q1_mass_fresh_D_access :
∀ n p : ℕ,
  let r := p+6
  let m := q1MassAmplitudeThresholdBits r
  let C := q1MassAmplitudeNodeBound (2^n) r
  let gs := q1MassFreshDSteps n p
  Qatlib.Concepts.BlockEncoding.BlockEncoding (q1MassFreshDTarget n) (reflectionProgramMatrix gs)
    (q1MassFreshDFrame n p) (q1MassFreshDFrame n p) 128 (1/(2:ℝ)^p) ∧
  reflectionLegal gs ∧
  reflectionProgramMatrix gs ∈ Matrix.unitaryGroup (Reg (q1MassFreshDWidth n p)) ℂ ∧
  QueryCount (reflectionCompile gs)=0 ∧ GateCount (reflectionCompile gs)=gs.length ∧
  gs.length = 2*(q1MassAmplitudeAccessSteps (2^n) r).length+
    (q1NodalDirectAccessFrequencySteps n (p+1)).length ∧
  gs.length ≤ (q1NodalDirectAccessFrequencySteps n (p+1)).length+
    2*(60*C+16*m^2+30*m+1) ∧
  q1MassFreshDWidth n p = q1NodalDirectAccessWidth n (p+1)+
    2*((q1MassAmplitudeProgram (2^n) r).nodes+(4*m+1)) := by
  intro n p
  exact q1_mass_fresh_D_access_all_sizes (2^n) p

end QuantumAlgorithmResearch.RitzQuantumAccess
