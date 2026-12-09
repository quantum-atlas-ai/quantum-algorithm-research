import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeSchurData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitz
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1FrequencyGuard
import Qatlib.Concepts.GramQueryCore.GammaDuality.FilteredGamma2Optimization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Explicit phase-aware inverses of the original nodal Schur frequency blocks. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false

private theorem si_h_iso : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry q1NodalNewNodeParityHadamard := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [q1NodalNewNodeParityHadamard,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,q1NodalNewNodeParitySign,q1DetailIndex]

private theorem si_h_complete :
    q1NodalNewNodeParityHadamard*q1NodalNewNodeParityHadamardᴴ =
      1-q1NodalNewNodeOldParityColumn*q1NodalNewNodeOldParityColumnᴴ := by
  ext ⟨i,j⟩ ⟨r,s⟩
  fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
    norm_num [q1NodalNewNodeParityHadamard,q1NodalNewNodeOldParityColumn,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,
      q1NodalNewNodeParitySign,q1DetailIndex]

private theorem si_wh :
    q1NodalNewNodeOldParityColumnᴴ*q1NodalNewNodeParityHadamard=0 := by
  ext u d
  fin_cases d <;>
    norm_num [q1NodalNewNodeParityHadamard,q1NodalNewNodeOldParityColumn,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two,q1NodalNewNodeParitySign,q1DetailIndex]

private theorem si_w_iso : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry q1NodalNewNodeOldParityColumn := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext i j
  norm_num [q1NodalNewNodeOldParityColumn,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two]

private theorem si_wv (N : ℕ) (k : Fin N × Fin N) :
    q1NodalNewNodeOldParityColumnᴴ*q1NodalNewNodeAmplitudeColumn N k =
      (1/2:ℂ) • (1 : Matrix Unit Unit ℂ) := by
  ext i j
  norm_num [q1NodalNewNodeOldParityColumn,q1NodalNewNodeAmplitudeColumn,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Fin.sum_univ_two,q1NodalAliasV,q1NodalSignedCos]
  ring

private theorem si_v_gram (N : ℕ) (k : Fin N × Fin N) :
    (q1NodalNewNodeAmplitudeColumn N k)ᴴ*q1NodalNewNodeAmplitudeColumn N k =
      ((((1+(q1AliasCos N k.1)^2)*(1+(q1AliasCos N k.2)^2)/4:ℝ):ℂ)) •
        (1 : Matrix Unit Unit ℂ) := by
  ext i j
  norm_num [q1NodalNewNodeAmplitudeColumn,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two,q1NodalAliasV,q1NodalSignedCos]
  ring

private theorem si_v_norm (N : ℕ) (k : Fin N × Fin N) :
    ‖q1NodalNewNodeAmplitudeColumn N k‖≤1 := by
  let c₁ := q1AliasCos N k.1
  let c₂ := q1AliasCos N k.2
  have h₁ : -1≤c₁ ∧ c₁≤1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have h₂ : -1≤c₂ ∧ c₂≤1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hs₁ : c₁^2≤1 := by nlinarith
  have hs₂ : c₂^2≤1 := by nlinarith
  have hp : 0≤(1+c₁^2)*(1+c₂^2)/4 := by positivity
  have hh : (1+c₁^2)*(1+c₂^2)/4≤1 := by
    have := mul_le_mul (show 1+c₁^2≤2 by linarith) (show 1+c₂^2≤2 by linarith)
      (by positivity : (0:ℝ)≤1+c₂^2) (by norm_num : (0:ℝ)≤2)
    nlinarith
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (q1NodalNewNodeAmplitudeColumn N k)
  rw [si_v_gram,norm_smul,CStarRing.norm_one,mul_one,Complex.norm_real] at hn
  change |(1+c₁^2)*(1+c₂^2)/4| = _ at hn
  rw [abs_of_nonneg hp] at hn
  nlinarith [norm_nonneg (q1NodalNewNodeAmplitudeColumn N k)]

private theorem si_vah (N : ℕ) (k : Fin N × Fin N) :
    (q1NodalNewNodeAmplitudeColumn N k)ᴴ*q1NodalNewNodeFineSymbolBlock N k*
      q1NodalNewNodeParityHadamard =
      (fun (_ : Unit) (d : Fin 3) =>
        (q1NodalNewNodeCouplingNumerator (q1AliasCos N k.1) (q1AliasCos N k.2) d:ℂ)) := by
  rw [Matrix.mul_assoc]
  ext u d
  fin_cases d <;>
    norm_num [q1NodalNewNodeAmplitudeColumn,q1NodalNewNodeFineSymbolBlock,
      q1NodalNewNodeParityHadamard,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,q1NodalAliasV,q1NodalSignedCos,
      q1NodalAliasMu,q1NodalNewNodeCouplingNumerator,q1NodalNewNodeParitySign,q1DetailIndex]
    <;> ring

private theorem si_phase_unitary (N : ℕ) (k : Fin N × Fin N) :
    (q1NodalNewNodeColumnPhaseDiagonal N k)ᴴ*q1NodalNewNodeColumnPhaseDiagonal N k=1 ∧
    q1NodalNewNodeColumnPhaseDiagonal N k*(q1NodalNewNodeColumnPhaseDiagonal N k)ᴴ=1 := by
  have h (d : Fin 3) : (starRingEnd ℂ) (q1NodalNewNodeColumnPhase N k d)*
      q1NodalNewNodeColumnPhase N k d=1 := by
    rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    simp only [q1NodalNewNodeColumnPhase,Complex.norm_exp_ofReal_mul_I,one_pow,
      Complex.ofReal_one]
  constructor <;>
    simp only [q1NodalNewNodeColumnPhaseDiagonal,Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal] <;> ext i j
  · simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  · have h' (d : Fin 3) : q1NodalNewNodeColumnPhase N k d*
        (starRingEnd ℂ) (q1NodalNewNodeColumnPhase N k d)=1 := by rw [mul_comm]; exact h d
    simp [Matrix.diagonal_apply,Matrix.one_apply,h']

private theorem si_gap_cos_square_gap (N : ℕ) [NeZero N] (k : Fin N) (hk : k ≠ 0) :
    4/(N:ℝ)^2 ≤ 1-(q1AliasCos N k)^2 := by
  have hs := q1_frequency_sin_lower N k hk
  have hN : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  have hs0 : 0 ≤ Real.sin (Real.pi*(k.val:ℝ)/(N:ℝ)) :=
    (by positivity : (0:ℝ) ≤ 2/(N:ℝ)).trans hs
  have hs2 := mul_le_mul hs hs (by positivity : (0:ℝ)≤2/(N:ℝ)) hs0
  have htr := Real.sin_sq_add_cos_sq (Real.pi*(k.val:ℝ)/(N:ℝ))
  change _ + (q1AliasCos N k)^2 = 1 at htr
  have he : (2/(N:ℝ))*(2/(N:ℝ)) = 4/(N:ℝ)^2 := by ring
  rw [he] at hs2
  nlinarith

private theorem si_gap_signed_bounds (c : ℝ) (e : Fin 2) (hc : -1≤c ∧ c≤1) :
    -1≤q1NodalSignedCos c e ∧ q1NodalSignedCos c e≤1 := by
  unfold q1NodalSignedCos
  split_ifs <;> constructor <;> linarith

private theorem si_gap_signed_square (c : ℝ) (e : Fin 2) :
    (q1NodalSignedCos c e)^2 = c^2 := by
  unfold q1NodalSignedCos
  split_ifs <;> ring

private theorem si_gap_mu_gap_generic (x y t : ℝ) (ht : 0≤t)
    (hx : -1≤x ∧ x≤1) (hy : -1≤y ∧ y≤1)
    (hgap : 4*t≤1-x^2 ∨ 4*t≤1-y^2) :
    t ≤ (2/3:ℝ)*(4-x-y-2*x*y) := by
  rcases hgap with hg | hg
  · have hm1 := mul_nonneg (sub_nonneg.mpr hx.2) (by linarith : 0≤1+y)
    have hm2 := mul_nonneg (sub_nonneg.mpr hy.2) (by linarith : 0≤2+x)
    nlinarith [sq_nonneg (1-x)]
  · have hm1 := mul_nonneg (sub_nonneg.mpr hy.2) (by linarith : 0≤1+x)
    have hm2 := mul_nonneg (sub_nonneg.mpr hx.2) (by linarith : 0≤2+y)
    nlinarith [sq_nonneg (1-y)]

private theorem si_gap_g_gap_generic (A B t : ℝ)
    (hA : 0≤A ∧ A≤1) (hB : 0≤B ∧ B≤1)
    (hgap : 4*t≤A ∨ 4*t≤B) :
    t ≤ A+B-(4/3:ℝ)*A*B := by
  have hp1 := mul_nonneg hA.1 (sub_nonneg.mpr hB.2)
  have hp2 := mul_nonneg hB.1 (sub_nonneg.mpr hA.2)
  rcases hgap with hg | hg <;> nlinarith

private theorem si_gap_actual_gaps (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j,l) ≠ (0,0)) :
    (∀ e : Fin 2 × Fin 2,
      1/(N:ℝ)^2 ≤ q1NodalAliasMu (q1AliasCos N j) (q1AliasCos N l) e) ∧
    1/(N:ℝ)^2 ≤ q1NodalAliasG (q1AliasCos N j) (q1AliasCos N l) := by
  have hj : -1≤q1AliasCos N j ∧ q1AliasCos N j≤1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hl : -1≤q1AliasCos N l ∧ q1AliasCos N l≤1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hnon : j ≠ 0 ∨ l ≠ 0 := by
    by_cases h : j=0
    · right
      intro hh
      exact hne (Prod.ext h hh)
    · exact Or.inl h
  have hg : 4*(1/(N:ℝ)^2)≤1-(q1AliasCos N j)^2 ∨
      4*(1/(N:ℝ)^2)≤1-(q1AliasCos N l)^2 := by
    rcases hnon with h | h
    · exact Or.inl (by simpa only [mul_one_div] using si_gap_cos_square_gap N j h)
    · exact Or.inr (by simpa only [mul_one_div] using si_gap_cos_square_gap N l h)
  constructor
  · intro e
    exact si_gap_mu_gap_generic _ _ _ (by positivity)
      (si_gap_signed_bounds _ e.1 hj) (si_gap_signed_bounds _ e.2 hl)
      (by simpa only [si_gap_signed_square] using hg)
  · have hA : 0≤1-(q1AliasCos N j)^2 ∧ 1-(q1AliasCos N j)^2≤1 := by
      constructor <;> nlinarith [sq_nonneg (q1AliasCos N j)]
    have hB : 0≤1-(q1AliasCos N l)^2 ∧ 1-(q1AliasCos N l)^2≤1 := by
      constructor <;> nlinarith [sq_nonneg (q1AliasCos N l)]
    exact si_gap_g_gap_generic _ _ _ hA hB hg




private noncomputable def siRow (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    Matrix Unit (Fin 2 × Fin 2) ℂ :=
  if k=(0,0) then (q1NodalNewNodeAmplitudeColumn N k)ᴴ else
    ((q1NodalAliasG (q1AliasCos N k.1) (q1AliasCos N k.2):ℂ)⁻¹) •
      ((q1NodalNewNodeAmplitudeColumn N k)ᴴ*q1NodalNewNodeFineSymbolBlock N k)

private noncomputable def siP (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  1-q1NodalNewNodeAmplitudeColumn N k*siRow N k

private noncomputable def siT (N : ℕ) (k : Fin N × Fin N) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  1-(2:ℂ) • (q1NodalNewNodeAmplitudeColumn N k*q1NodalNewNodeOldParityColumnᴴ)

private theorem si_g_ne (N : ℕ) [NeZero N] (k : Fin N × Fin N) (hk : k≠(0,0)) :
    (q1NodalAliasG (q1AliasCos N k.1) (q1AliasCos N k.2):ℂ)≠0 := by
  have h := (si_gap_actual_gaps N k.1 k.2 hk).2
  have hN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hp : 0<(1:ℝ)/(N:ℝ)^2 := by positivity
  exact_mod_cast (ne_of_gt (hp.trans_le h))

private theorem si_mu_ne (N : ℕ) [NeZero N] (k : Fin N × Fin N) (hk : k≠(0,0))
    (e : Fin 2 × Fin 2) :
    (q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e:ℂ)≠0 := by
  have h := (si_gap_actual_gaps N k.1 k.2 hk).1 e
  have hN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hp : 0<(1:ℝ)/(N:ℝ)^2 := by positivity
  exact_mod_cast (ne_of_gt (hp.trans_le h))

private theorem si_vav (N : ℕ) (k : Fin N × Fin N) :
    (q1NodalNewNodeAmplitudeColumn N k)ᴴ*q1NodalNewNodeFineSymbolBlock N k*
      q1NodalNewNodeAmplitudeColumn N k =
      (q1NodalAliasG (q1AliasCos N k.1) (q1AliasCos N k.2):ℂ) •
        (1 : Matrix Unit Unit ℂ) := by
  ext i j
  simp only [q1NodalNewNodeFineSymbolBlock]
  norm_num [q1NodalNewNodeAmplitudeColumn,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two,q1NodalAliasV,q1NodalSignedCos,
    q1NodalAliasMu,q1NodalAliasG]
  ring

private theorem si_row_v (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    siRow N k*q1NodalNewNodeAmplitudeColumn N k=1 := by
  by_cases hk : k=(0,0)
  · subst k
    ext i j
    norm_num [siRow,q1NodalNewNodeAmplitudeColumn,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      q1NodalAliasV,q1NodalSignedCos,q1AliasCos]
  · rw [siRow,if_neg hk,Matrix.smul_mul,si_vav,smul_smul,
      inv_mul_cancel₀ (si_g_ne N k hk),one_smul]

private theorem si_pv (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    siP N k*q1NodalNewNodeAmplitudeColumn N k=0 := by
  simp only [siP,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,si_row_v,Matrix.mul_one,
    sub_self]

private theorem si_ph (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    siP N k*q1NodalNewNodeParityHadamard =
      (q1NodalNewNodeRationalLiftBlock N k).map Complex.ofReal := by
  by_cases hk : k=(0,0)
  · subst k
    ext ⟨i,j⟩ d
    fin_cases i <;> fin_cases j <;> fin_cases d <;>
      norm_num [siP,siRow,q1NodalNewNodeParityHadamard,q1NodalNewNodeAmplitudeColumn,
        q1NodalNewNodeRationalLiftBlock,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Fintype.sum_prod_type,Fin.sum_univ_two,q1AliasCos,q1NodalAliasV,
        q1NodalSignedCos,q1NodalNewNodeParitySign,q1DetailIndex]
  · rw [siP,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,siRow,if_neg hk,
      Matrix.smul_mul,si_vah,Matrix.mul_smul]
    ext e d
    simp only [Matrix.map_apply,q1NodalNewNodeRationalLiftBlock,if_neg hk,
      Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_unique,
      q1NodalNewNodeAmplitudeColumn,q1NodalNewNodeParityHadamard]
    push_cast
    ring

private theorem si_r (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1NodalNewNodeLiftFourierBlock N k =
      siP N k*q1NodalNewNodeParityHadamard*q1NodalNewNodeColumnPhaseDiagonal N k := by
  rw [si_ph]
  ext e d
  simp only [q1NodalNewNodeColumnPhaseDiagonal,Matrix.mul_diagonal,Matrix.map_apply,
    q1NodalNewNodeLiftFourierBlock]


private theorem si_tv (N : ℕ) (k : Fin N × Fin N) :
    siT N k*q1NodalNewNodeAmplitudeColumn N k=0 := by
  rw [siT,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,si_wv,
    Matrix.mul_smul,Matrix.mul_one,smul_smul]
  norm_num

private theorem si_th (N : ℕ) (k : Fin N × Fin N) :
    siT N k*q1NodalNewNodeParityHadamard=q1NodalNewNodeParityHadamard := by
  simp only [siT,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,
    si_wh,Matrix.mul_zero,smul_zero,sub_zero]

private theorem si_wt (N : ℕ) (k : Fin N × Fin N) :
    q1NodalNewNodeOldParityColumnᴴ*siT N k=0 := by
  rw [siT,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,←Matrix.mul_assoc,si_wv,
    Matrix.smul_mul,Matrix.one_mul,smul_smul]
  norm_num

private theorem si_tp (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    siT N k*siP N k=siT N k := by
  rw [siP,Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,si_tv,Matrix.zero_mul,sub_zero]

private theorem si_pt (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    siP N k*siT N k=siP N k := by
  rw [siT,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,←Matrix.mul_assoc,si_pv,
    Matrix.zero_mul,smul_zero,sub_zero]

private theorem si_lr (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1NodalNewNodeLeftInverseBlock N k*q1NodalNewNodeLiftFourierBlock N k=1 := by
  have hH : q1NodalNewNodeParityHadamardᴴ*q1NodalNewNodeParityHadamard=1 := si_h_iso
  change (q1NodalNewNodeColumnPhaseDiagonal N k)ᴴ*q1NodalNewNodeParityHadamardᴴ*
    siT N k*q1NodalNewNodeLiftFourierBlock N k=1
  rw [si_r]
  calc
    _ = (q1NodalNewNodeColumnPhaseDiagonal N k)ᴴ*
        (q1NodalNewNodeParityHadamardᴴ*((siT N k*siP N k)*q1NodalNewNodeParityHadamard))*
          q1NodalNewNodeColumnPhaseDiagonal N k := by simp only [Matrix.mul_assoc]
    _ = (q1NodalNewNodeColumnPhaseDiagonal N k)ᴴ*
        (q1NodalNewNodeParityHadamardᴴ*q1NodalNewNodeParityHadamard)*
          q1NodalNewNodeColumnPhaseDiagonal N k := by rw [si_tp,si_th]
    _ = 1 := by rw [hH,Matrix.mul_one,(si_phase_unitary N k).1]

private theorem si_rl (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1NodalNewNodeLiftFourierBlock N k*q1NodalNewNodeLeftInverseBlock N k=siP N k := by
  change q1NodalNewNodeLiftFourierBlock N k*
    ((q1NodalNewNodeColumnPhaseDiagonal N k)ᴴ*q1NodalNewNodeParityHadamardᴴ*siT N k)=_
  rw [si_r]
  calc
    _ = siP N k*(q1NodalNewNodeParityHadamard*
        (q1NodalNewNodeColumnPhaseDiagonal N k*(q1NodalNewNodeColumnPhaseDiagonal N k)ᴴ)*
          q1NodalNewNodeParityHadamardᴴ)*siT N k := by simp only [Matrix.mul_assoc]
    _ = siP N k*(q1NodalNewNodeParityHadamard*q1NodalNewNodeParityHadamardᴴ)*siT N k := by
      rw [(si_phase_unitary N k).2,Matrix.mul_one]
    _ = siP N k*(1-q1NodalNewNodeOldParityColumn*q1NodalNewNodeOldParityColumnᴴ)*siT N k := by
      rw [si_h_complete]
    _ = siP N k*siT N k-(siP N k*q1NodalNewNodeOldParityColumn)*
        (q1NodalNewNodeOldParityColumnᴴ*siT N k) := by
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc]
    _ = siP N k := by rw [si_wt,Matrix.mul_zero,sub_zero,si_pt]

private theorem si_da (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1NodalRationalRitzBlock N k*q1NodalNewNodeFineSymbolBlock N k=siP N k := by
  by_cases hk : k=(0,0)
  · subst k
    ext ⟨i,j⟩ ⟨r,s⟩
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
      norm_num [q1NodalRationalRitzBlock,q1NodalRitzZeroBlock2D,
        q1NodalNewNodeFineSymbolBlock,siP,siRow,q1NodalNewNodeAmplitudeColumn,
        Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
        Fin.sum_univ_two,q1AliasCos,q1NodalAliasV,q1NodalAliasMu,q1NodalSignedCos]
  · have hd : q1NodalRationalRitzBlock N k =
        Matrix.diagonal (fun e =>
          (q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e:ℂ)⁻¹)-
        ((q1NodalAliasG (q1AliasCos N k.1) (q1AliasCos N k.2):ℂ)⁻¹) •
          (q1NodalNewNodeAmplitudeColumn N k*(q1NodalNewNodeAmplitudeColumn N k)ᴴ) := by
      ext e f
      simp only [q1NodalRationalRitzBlock,if_neg hk,Matrix.sub_apply,Matrix.of_apply,
        Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fintype.sum_unique,
        q1NodalNewNodeAmplitudeColumn,Matrix.conjTranspose_apply,Complex.star_def,
        Complex.conj_ofReal]
      push_cast
      ring
    have hi : Matrix.diagonal (fun e =>
        (q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e:ℂ)⁻¹)*
        q1NodalNewNodeFineSymbolBlock N k=1 := by
      ext e f
      by_cases hef : e=f
      · subst f
        simpa [q1NodalNewNodeFineSymbolBlock,Matrix.diagonal_apply] using
          inv_mul_cancel₀ (si_mu_ne N k hk e)
      · simp [q1NodalNewNodeFineSymbolBlock,hef]
    rw [hd,Matrix.sub_mul,hi,Matrix.smul_mul,siP,siRow,if_neg hk]
    simp only [Matrix.mul_smul,Matrix.mul_assoc]


private theorem si_a_herm (N : ℕ) (k : Fin N × Fin N) :
    (q1NodalNewNodeFineSymbolBlock N k)ᴴ=q1NodalNewNodeFineSymbolBlock N k := by
  ext e f
  by_cases hef : e=f
  · subst f
    simp [q1NodalNewNodeFineSymbolBlock,Matrix.conjTranspose_apply]
  · simp [q1NodalNewNodeFineSymbolBlock,Matrix.conjTranspose_apply,hef,Ne.symm hef]

private theorem si_d_herm (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    (q1NodalRationalRitzBlock N k)ᴴ=q1NodalRationalRitzBlock N k := by
  ext e f
  by_cases hk : k=(0,0)
  · subst k
    rcases e with ⟨e₁,e₂⟩
    rcases f with ⟨f₁,f₂⟩
    fin_cases e₁ <;> fin_cases e₂ <;> fin_cases f₁ <;> fin_cases f₂ <;>
      norm_num [q1NodalRationalRitzBlock,q1NodalRitzZeroBlock2D,
        Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  · by_cases hef : e=f
    · subst f
      simp [q1NodalRationalRitzBlock,hk,Matrix.conjTranspose_apply]
    · simp [q1NodalRationalRitzBlock,hk,Matrix.conjTranspose_apply,hef,Ne.symm hef,mul_comm]

private theorem si_pr (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    siP N k*q1NodalNewNodeLiftFourierBlock N k=q1NodalNewNodeLiftFourierBlock N k := by
  have hp : siP N k*siP N k=siP N k := by
    calc
      _ = siP N k*(1-q1NodalNewNodeAmplitudeColumn N k*siRow N k) := rfl
      _ = siP N k-(siP N k*q1NodalNewNodeAmplitudeColumn N k)*siRow N k := by
        rw [Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc]
      _ = siP N k := by rw [si_pv,Matrix.zero_mul,sub_zero]
  rw [si_r,←Matrix.mul_assoc,←Matrix.mul_assoc,hp]

private theorem si_dar (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1NodalRationalRitzBlock N k*q1NodalNewNodeFineSymbolBlock N k*
      q1NodalNewNodeLiftFourierBlock N k=q1NodalNewNodeLiftFourierBlock N k := by
  rw [si_da,si_pr]

private theorem si_ad (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1NodalNewNodeFineSymbolBlock N k*q1NodalRationalRitzBlock N k=(siP N k)ᴴ := by
  have h := congrArg Matrix.conjTranspose (si_da N k)
  simpa only [Matrix.conjTranspose_mul,si_a_herm,si_d_herm] using h

private theorem si_pd (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    siP N k*q1NodalRationalRitzBlock N k=q1NodalRationalRitzBlock N k := by
  have hr : siRow N k*q1NodalRationalRitzBlock N k=0 := by
    by_cases hk : k=(0,0)
    · subst k
      ext u ⟨i,j⟩
      fin_cases i <;> fin_cases j <;>
        norm_num [siRow,q1NodalRationalRitzBlock,q1NodalRitzZeroBlock2D,
          q1NodalNewNodeAmplitudeColumn,Matrix.mul_apply,Matrix.conjTranspose_apply,
          Fintype.sum_prod_type,Fin.sum_univ_two,q1AliasCos,q1NodalAliasV,q1NodalSignedCos]
    · rw [siRow,if_neg hk,Matrix.smul_mul,Matrix.mul_assoc,si_ad]
      have hz := congrArg Matrix.conjTranspose (si_pv N k)
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_zero] at hz
      rw [hz,smul_zero]
  rw [siP,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hr,Matrix.mul_zero,sub_zero]

private theorem si_rld (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1NodalNewNodeLiftFourierBlock N k*q1NodalNewNodeLeftInverseBlock N k*
      q1NodalRationalRitzBlock N k=q1NodalRationalRitzBlock N k := by
  rw [si_rl,si_pd]

private theorem sl_left_block_norm (N : ℕ) (k : Fin N × Fin N) :
    ‖q1NodalNewNodeLeftInverseBlock N k‖ ≤ 3 := by
  have hH : ‖q1NodalNewNodeParityHadamardᴴ‖≤1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact isometry_norm_le si_h_iso
  have hW : ‖q1NodalNewNodeOldParityColumnᴴ‖≤1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact isometry_norm_le si_w_iso
  have hC : ‖(q1NodalNewNodeColumnPhaseDiagonal N k)ᴴ‖≤1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact isometry_norm_le (si_phase_unitary N k).1
  have hvw : ‖q1NodalNewNodeAmplitudeColumn N k*q1NodalNewNodeOldParityColumnᴴ‖≤1 := by
    exact (Matrix.l2_opNorm_mul _ _).trans (by
      simpa only [one_mul] using
        mul_le_mul (si_v_norm N k) hW (norm_nonneg _) (by norm_num : (0:ℝ)≤1))
  have hT : ‖(1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)-
      (2:ℂ) • (q1NodalNewNodeAmplitudeColumn N k*q1NodalNewNodeOldParityColumnᴴ)‖≤3 := by
    calc
      _ ≤ ‖(1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)‖+
        ‖(2:ℂ) • (q1NodalNewNodeAmplitudeColumn N k*q1NodalNewNodeOldParityColumnᴴ)‖ :=
          norm_sub_le _ _
      _ = 1+2*‖q1NodalNewNodeAmplitudeColumn N k*q1NodalNewNodeOldParityColumnᴴ‖ := by
        rw [CStarRing.norm_one,norm_smul]
        norm_num
      _ ≤ 3 := by linarith
  unfold q1NodalNewNodeLeftInverseBlock
  calc
    _ ≤ (‖(q1NodalNewNodeColumnPhaseDiagonal N k)ᴴ‖*
        ‖q1NodalNewNodeParityHadamardᴴ‖)*
      ‖(1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)-
        (2:ℂ) • (q1NodalNewNodeAmplitudeColumn N k*q1NodalNewNodeOldParityColumnᴴ)‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ (1*1)*3 := mul_le_mul
      (mul_le_mul hC hH (norm_nonneg _) (by norm_num : (0:ℝ)≤1))
      hT (norm_nonneg _) (by norm_num : (0:ℝ)≤1*1)
    _ = 3 := by norm_num

private theorem sl_block_diagonal_slice {A I K : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (B : K → Matrix A I ℂ) (v : Qatlib.Foundations.PureStateMath.QState (I × K)) (a : A) (k : K) :
    (Matrix.blockDiagonal B *ᵥ v) (a,k) =
      (B k *ᵥ (fun b => v (b,k))) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  simp [ite_mul]

private theorem sl_block_diagonal_norm_le {A I K : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (B : K → Matrix A I ℂ) (C : ℝ) (hC : 0 ≤ C) (hB : ∀ k, ‖B k‖ ≤ C) :
    ‖Matrix.blockDiagonal B‖ ≤ C := by
  refine l2_opNorm_le_of_mulVec_le hC (Matrix.blockDiagonal B) fun v => ?_
  have hs : (∑ r, ‖(Matrix.blockDiagonal B *ᵥ v) r‖ ^ 2) ≤
      C ^ 2 * ∑ r, ‖v r‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hb := (l2_norm_mulVec_fromVec_le (B k) (fun a => v (a,k))).trans
      (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [mul_pow, norm_toEuclidean_fromVec_sq, norm_toEuclidean_fromVec_sq] at hsq
    simpa only [sl_block_diagonal_slice] using hsq
  rw [← norm_toEuclidean_fromVec_sq, ← norm_toEuclidean_fromVec_sq] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simpa only [mul_pow] using hs


private theorem sl_left_family_norm (N : ℕ) :
    ‖q1NodalNewNodeLeftInverseFamily N‖ ≤ 3 := by
  have he : q1NodalNewNodeLeftInverseFamily N=
      Matrix.blockDiagonal (q1NodalNewNodeLeftInverseBlock N) := by
    ext a b
    simp only [q1NodalNewNodeLeftInverseFamily,Matrix.blockDiagonal_apply]
  rw [he]
  exact sl_block_diagonal_norm_le _ 3 (by norm_num) (sl_left_block_norm N)



private theorem si_d_lh_rh (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1NodalRationalRitzBlock N k*(q1NodalNewNodeLeftInverseBlock N k)ᴴ*
      (q1NodalNewNodeLiftFourierBlock N k)ᴴ=q1NodalRationalRitzBlock N k := by
  have h := congrArg Matrix.conjTranspose (si_rld N k)
  simpa only [Matrix.conjTranspose_mul,si_d_herm,Matrix.mul_assoc] using h

private theorem si_xs (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1NodalNewNodeSchurInverseBlock N k*q1NodalNewNodeSchurFourierBlock N k=1 := by
  calc
    _ = q1NodalNewNodeLeftInverseBlock N k*
        (q1NodalRationalRitzBlock N k*(q1NodalNewNodeLeftInverseBlock N k)ᴴ*
          (q1NodalNewNodeLiftFourierBlock N k)ᴴ)*
        (q1NodalNewNodeFineSymbolBlock N k*q1NodalNewNodeLiftFourierBlock N k) := by
      simp only [q1NodalNewNodeSchurInverseBlock,q1NodalNewNodeSchurFourierBlock,
        Matrix.mul_assoc]
    _ = q1NodalNewNodeLeftInverseBlock N k*q1NodalRationalRitzBlock N k*
        (q1NodalNewNodeFineSymbolBlock N k*q1NodalNewNodeLiftFourierBlock N k) := by
      rw [si_d_lh_rh]
    _ = q1NodalNewNodeLeftInverseBlock N k*
        (q1NodalRationalRitzBlock N k*q1NodalNewNodeFineSymbolBlock N k*
          q1NodalNewNodeLiftFourierBlock N k) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [si_dar,si_lr]

private theorem si_s_herm (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    (q1NodalNewNodeSchurFourierBlock N k)ᴴ=q1NodalNewNodeSchurFourierBlock N k := by
  simp only [q1NodalNewNodeSchurFourierBlock,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,si_a_herm,Matrix.mul_assoc]

private theorem si_x_herm (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    (q1NodalNewNodeSchurInverseBlock N k)ᴴ=q1NodalNewNodeSchurInverseBlock N k := by
  simp only [q1NodalNewNodeSchurInverseBlock,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,si_d_herm,Matrix.mul_assoc]

private theorem si_sx (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1NodalNewNodeSchurFourierBlock N k*q1NodalNewNodeSchurInverseBlock N k=1 := by
  have h := congrArg Matrix.conjTranspose (si_xs N k)
  simpa only [Matrix.conjTranspose_mul,si_s_herm,si_x_herm,Matrix.conjTranspose_one] using h

private theorem si_d_factor (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1NodalRationalRitzBlock N k =
      q1NodalNewNodeLiftFourierBlock N k*q1NodalNewNodeSchurInverseBlock N k*
        (q1NodalNewNodeLiftFourierBlock N k)ᴴ := by
  symm
  calc
    _ = (q1NodalNewNodeLiftFourierBlock N k*q1NodalNewNodeLeftInverseBlock N k*
        q1NodalRationalRitzBlock N k)*(q1NodalNewNodeLeftInverseBlock N k)ᴴ*
        (q1NodalNewNodeLiftFourierBlock N k)ᴴ := by
      simp only [q1NodalNewNodeSchurInverseBlock,Matrix.mul_assoc]
    _ = q1NodalRationalRitzBlock N k*(q1NodalNewNodeLeftInverseBlock N k)ᴴ*
        (q1NodalNewNodeLiftFourierBlock N k)ᴴ := by rw [si_rld]
    _ = q1NodalRationalRitzBlock N k := si_d_lh_rh N k

/-- The explicit left inverse controls the whole family and gives both genuine
Schur inverse equations and the original D0 factorization in every frequency. -/
theorem q1_nodal_new_node_schur_block_inverse :
    ∀ (N : ℕ) [NeZero N],
    ‖q1NodalNewNodeLeftInverseFamily N‖ ≤ (3 : ℝ) ∧
    ∀ k : Fin N × Fin N,
      q1NodalNewNodeLeftInverseBlock N k * q1NodalNewNodeLiftFourierBlock N k = 1 ∧
      q1NodalRationalRitzBlock N k * q1NodalNewNodeFineSymbolBlock N k *
        q1NodalNewNodeLiftFourierBlock N k = q1NodalNewNodeLiftFourierBlock N k ∧
      q1NodalNewNodeLiftFourierBlock N k * q1NodalNewNodeLeftInverseBlock N k *
        q1NodalRationalRitzBlock N k = q1NodalRationalRitzBlock N k ∧
      q1NodalNewNodeSchurFourierBlock N k * q1NodalNewNodeSchurInverseBlock N k = 1 ∧
      q1NodalNewNodeSchurInverseBlock N k * q1NodalNewNodeSchurFourierBlock N k = 1 ∧
      q1NodalRationalRitzBlock N k =
        q1NodalNewNodeLiftFourierBlock N k * q1NodalNewNodeSchurInverseBlock N k *
          (q1NodalNewNodeLiftFourierBlock N k)ᴴ := by
  intro N _
  exact ⟨sl_left_family_norm N,fun k =>
    ⟨si_lr N k,si_dar N k,si_rld N k,si_sx N k,si_xs N k,si_d_factor N k⟩⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
