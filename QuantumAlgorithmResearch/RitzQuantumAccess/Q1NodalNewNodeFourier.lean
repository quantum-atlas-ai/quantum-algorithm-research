import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalNewNodeData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalGreenFourier
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1NodalDirectRitz
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicTransfer
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1RitzMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator
set_option autoImplicit false
private theorem nj_qft_natural_power (N : ℕ) (i k : Fin N) :
    QFTMatrix N i k = (Real.sqrt (N : ℝ) : ℂ)⁻¹ *
      (primRoot N ^ k.val) ^ i.val := by
  rw [qftMatrix_apply,
    show (i.val : ℤ) * (k.val : ℤ) = ((k.val * i.val : ℕ) : ℤ) by
      push_cast; ring,
    zpow_natCast, pow_mul]

private theorem nj_root_double_square (N : ℕ) [NeZero N] :
    primRoot (2 * N) ^ 2 = primRoot N := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  unfold primRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hN]

private theorem nj_root_double_half (N : ℕ) [NeZero N] :
    primRoot (2 * N) ^ N = -1 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  unfold primRoot
  rw [← Complex.exp_nat_mul]
  have hangle : (N : ℂ) * (2 * Real.pi * Complex.I / ((2 * N : ℕ) : ℝ)) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp [hN]
  rw [hangle, Complex.exp_pi_mul_I]

private theorem nj_alias_phase_exp (N : ℕ) [NeZero N] (k : Fin N) :
    primRoot (2 * N) ^ k.val =
      Complex.exp (((Real.pi * (k.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  unfold primRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hN]


private theorem nj_alias_phase_square (N : ℕ) [NeZero N] (k : Fin N) :
    (primRoot (2 * N) ^ k.val) ^ 2 = primRoot N ^ k.val := by
  rw [← pow_mul, Nat.mul_comm k.val 2, pow_mul, nj_root_double_square]


private theorem nj_alias_qft_low (N : ℕ) (k : Fin N) (i : Fin (2 * N)) :
    QFTMatrix (2 * N) i (q1AliasIndex N 0 k) =
      (Real.sqrt ((2 * N : ℕ) : ℝ) : ℂ)⁻¹ *
        (primRoot (2 * N) ^ k.val) ^ i.val := by
  rw [nj_qft_natural_power]
  simp [q1AliasIndex, finProdFinEquiv]

private theorem nj_alias_qft_high (N : ℕ) [NeZero N] (k : Fin N)
    (i : Fin (2 * N)) :
    QFTMatrix (2 * N) i (q1AliasIndex N 1 k) =
      (Real.sqrt ((2 * N : ℕ) : ℝ) : ℂ)⁻¹ *
        (-(primRoot (2 * N) ^ k.val)) ^ i.val := by
  rw [nj_qft_natural_power]
  have hi : (q1AliasIndex N 1 k).val = k.val + N := by
    simp [q1AliasIndex, finProdFinEquiv]
  rw [hi, pow_add, nj_root_double_half, mul_neg_one]


private def njNode (N : ℕ) (p : Fin 2) (j : Fin N) : Fin (2*N) :=
  ⟨2*j.val+p.val, by have := j.isLt; have := p.isLt; omega⟩

private theorem nj_sqrt_scale (N : ℕ) :
    (Real.sqrt ((2*N : ℕ) : ℝ) : ℂ)⁻¹ =
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt (N : ℝ) : ℂ)⁻¹ := by
  push_cast
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  push_cast
  rw [_root_.mul_inv_rev,mul_comm]

private theorem nj_qft_node (N : ℕ) [NeZero N] (e p : Fin 2) (j k : Fin N) :
    QFTMatrix (2*N) (njNode N p j) (q1AliasIndex N e k) =
      (Real.sqrt 2 : ℂ)⁻¹ *
        ((-1 : ℂ)^(e.val*p.val)*(primRoot (2*N)^k.val)^p.val) * QFTMatrix N j k := by
  have hv : (q1AliasIndex N e k).val=k.val+N*e.val := rfl
  rw [nj_qft_natural_power,hv,pow_add,pow_mul,nj_root_double_half]
  rw [mul_pow]
  have hp : (primRoot (2*N)^k.val)^(2*j.val+p.val) =
      (primRoot N^k.val)^j.val*(primRoot (2*N)^k.val)^p.val := by
    rw [pow_add,pow_mul,nj_alias_phase_square]
  have hn : ((-1:ℂ)^e.val)^(2*j.val+p.val)=(-1:ℂ)^(e.val*p.val) := by
    have hs : ((-1:ℂ)^e.val)^2=1 := by
      rw [←pow_mul,Nat.mul_comm e.val 2,pow_mul]
      simp
    rw [pow_add,pow_mul,hs,one_pow,one_mul,←pow_mul]
  change (Real.sqrt ((2*N:ℕ):ℝ):ℂ)⁻¹ *
      ((primRoot (2*N)^k.val)^(2*j.val+p.val)*
        ((-1:ℂ)^e.val)^(2*j.val+p.val)) = _
  rw [hp,hn,nj_sqrt_scale,nj_qft_natural_power]
  ring

private theorem nj_phase (N : ℕ) [NeZero N] (k : Fin N × Fin N) (d : Fin 3) :
    star ((primRoot (2*N)^k.1.val)^(q1DetailIndex d).1.val) *
      star ((primRoot (2*N)^k.2.val)^(q1DetailIndex d).2.val) =
        q1NodalNewNodeColumnPhase N k d := by
  rw [nj_alias_phase_exp,nj_alias_phase_exp,←Complex.exp_nat_mul,←Complex.exp_nat_mul]
  change starRingEnd ℂ _ * starRingEnd ℂ _ = _
  rw [←Complex.exp_conj,←Complex.exp_conj,←Complex.exp_add]
  unfold q1NodalNewNodeColumnPhase q1NodalNewNodeColumnAngle
  congr 1
  simp only [map_mul,map_natCast,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

private noncomputable def njF (N : ℕ) := QFTMatrix N ⊗ₖ QFTMatrix N

private theorem nj_node_fourier_entry (N : ℕ) [NeZero N] (a : Q1AliasCoords N)
    (d : Fin 3) (j : Fin N × Fin N) :
    star (q1NodalAliasFourier2D N (q1NodalNewNodeIndex N (d,j)) a) =
      q1NodalNewNodeRawFourierBlock N a.2 a.1 d * star (njF N j a.2) := by
  change star (QFTMatrix (2*N) (njNode N (q1DetailIndex d).1 j.1)
      (q1AliasIndex N a.1.1 a.2.1) *
    QFTMatrix (2*N) (njNode N (q1DetailIndex d).2 j.2)
      (q1AliasIndex N a.1.2 a.2.2)) = _
  rw [nj_qft_node,nj_qft_node]
  simp only [star_mul,star_inv₀,star_pow,star_neg,star_one,Complex.star_def,
    Complex.conj_ofReal]
  have hs : (Real.sqrt 2 : ℂ)⁻¹*(Real.sqrt 2 : ℂ)⁻¹=1/2 := by
    have h := inv_sqrt_mul_inv_sqrt (M:=2) (by decide)
    norm_num at h ⊢
    exact h
  have hphase := nj_phase N a.2 d
  simp only [star_pow,Complex.star_def] at hphase
  unfold q1NodalNewNodeRawFourierBlock q1NodalNewNodeParitySign njF
  rw [←hphase]
  push_cast
  rw [pow_add]
  simp only [Matrix.kroneckerMap_apply,map_mul]
  linear_combination
    ((-1:ℂ)^(a.1.1.val*(q1DetailIndex d).1.val) *
      (-1:ℂ)^(a.1.2.val*(q1DetailIndex d).2.val) *
      (starRingEnd ℂ) (QFTMatrix N j.1 a.2.1) *
      (starRingEnd ℂ) (QFTMatrix N j.2 a.2.2) *
      (((starRingEnd ℂ) (primRoot (2*N)))^a.2.1.val)^(q1DetailIndex d).1.val *
      (((starRingEnd ℂ) (primRoot (2*N)))^a.2.2.val)^(q1DetailIndex d).2.val) * hs

private theorem njF_unitary (N : ℕ) [NeZero N] :
    (njF N)ᴴ*njF N=1 ∧ njF N*(njF N)ᴴ=1 := by
  have h := q1_grid_fourier_unitary N
  constructor <;> simp only [njF,Matrix.conjTranspose_kronecker,
    ←Matrix.mul_kronecker_mul,h.1,h.2,Matrix.one_kronecker_one]

private theorem nj_inclusion_entry (N : ℕ) [NeZero N] (a : Q1AliasCoords N)
    (d : Fin 3) (j : Fin N × Fin N) :
    ((q1NodalAliasFourier2D N)ᴴ * q1NodalNewNodeInclusion N) a (d,j) =
      q1NodalNewNodeRawFourierBlock N a.2 a.1 d * star (njF N j a.2) := by
  rw [Matrix.mul_apply]
  simp only [q1NodalNewNodeInclusion,Matrix.conjTranspose_apply,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ,ite_true]
  exact nj_node_fourier_entry N a d j

private theorem nj_raw_frame_fourier (N : ℕ) [NeZero N] (a : Q1AliasCoords N)
    (d : Fin 3) (k : Fin N × Fin N) :
    ((q1NodalAliasFourier2D N)ᴴ * q1NodalNewNodeInclusion N *
      q1NodalNewNodeCoarseFourier N) a (d,k) =
      if a.2=k then q1NodalNewNodeRawFourierBlock N a.2 a.1 d else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [nj_inclusion_entry,q1NodalNewNodeCoarseFourier]
  rw [Finset.sum_eq_single d]
  · simp only [ite_true]
    change (∑ j, (q1NodalNewNodeRawFourierBlock N a.2 a.1 d * star (njF N j a.2)) *
      njF N j k) = _
    rw [show (∑ j, (q1NodalNewNodeRawFourierBlock N a.2 a.1 d * star (njF N j a.2)) *
      njF N j k) = q1NodalNewNodeRawFourierBlock N a.2 a.1 d *
      ((njF N)ᴴ*njF N) a.2 k by
        simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring]
    rw [(njF_unitary N).1]
    by_cases h : a.2=k <;> simp [Matrix.one_apply,h]
  · intro d' _ hd
    simp [hd]
  · simp

private theorem nj_constant_column (N : ℕ) [NeZero N]
    (i : Fin (2*N) × Fin (2*N)) :
    q1NodalAliasFourier2D N i ((0,0),(0,0)) =
      q1PeriodicReducedConstant2D (2*N) i := by
  change QFTMatrix (2*N) i.1 0 * QFTMatrix (2*N) i.2 0 = _
  simp only [qftMatrix_apply,Fin.val_zero,Int.natCast_zero,mul_zero,zpow_zero,mul_one]
  rw [inv_sqrt_mul_inv_sqrt (Nat.mul_pos (by decide) (NeZero.pos N))]
  simp [q1PeriodicReducedConstant2D,one_div]

private theorem nj_meanfree_left (N : ℕ) [NeZero N] (a : Q1AliasCoords N)
    (i : Fin (2*N) × Fin (2*N)) :
    ((q1NodalAliasFourier2D N)ᴴ * q1NodalMeanFreeProjector2D (2*N)) a i =
      if a=((0,0),(0,0)) then 0 else star (q1NodalAliasFourier2D N i a) := by
  have hu := congrFun (congrFun (q1_nodal_alias_fourier_2d_unitary N).1 a) ((0,0),(0,0))
  change (∑ j, star (q1NodalAliasFourier2D N j a) *
      q1NodalAliasFourier2D N j ((0,0),(0,0))) = _ at hu
  simp only [nj_constant_column,Matrix.one_apply] at hu
  unfold q1NodalMeanFreeProjector2D
  rw [Matrix.mul_sub,Matrix.mul_one]
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply]
  rw [show (∑ j, star (q1NodalAliasFourier2D N j a) *
      (q1PeriodicReducedConstant2D (2*N) j * star (q1PeriodicReducedConstant2D (2*N) i))) =
    (∑ j, star (q1NodalAliasFourier2D N j a)*q1PeriodicReducedConstant2D (2*N) j) *
      star (q1PeriodicReducedConstant2D (2*N) i) by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring]
  rw [hu]
  by_cases h : a=((0,0),(0,0))
  · subst a
    simp [nj_constant_column]
  · simp [h]

/-- The original energy-scaled mean-free new-node frame has its exact Fourier labels. -/
theorem q1_nodal_new_node_frame_fourier :
    ∀ (N : ℕ) [NeZero N],
    (q1NodalAliasFourier2D N)ᴴ * q1NodalNewNodeFrame N *
      q1NodalNewNodeCoarseFourier N =
      (q1NodalNewNodeMesh N : ℂ) • q1NodalNewNodeFrameFourierFamily N := by
  intro N _
  unfold q1NodalNewNodeFrame
  rw [Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  rw [←Matrix.mul_assoc]
  have hr (a : Q1AliasCoords N) (b : Q1NodalNewNodeCoords N) :
      (((q1NodalAliasFourier2D N)ᴴ * q1NodalMeanFreeProjector2D (2*N)) *
        q1NodalNewNodeInclusion N) a b =
      if a=((0,0),(0,0)) then 0 else
        ((q1NodalAliasFourier2D N)ᴴ*q1NodalNewNodeInclusion N) a b := by
    rw [Matrix.mul_apply]
    simp only [nj_meanfree_left]
    by_cases h : a=((0,0),(0,0))
    · simp [h]
    · simp only [if_neg h]
      rfl
  ext a ⟨d,k⟩
  rw [Matrix.mul_apply]
  simp only [hr]
  by_cases hz : a=((0,0),(0,0))
  · subst a
    simp [q1NodalNewNodeFrameFourierFamily,q1NodalNewNodeFrameFourierBlock]
  · simp only [if_neg hz]
    change ((q1NodalAliasFourier2D N)ᴴ * q1NodalNewNodeInclusion N *
      q1NodalNewNodeCoarseFourier N) a (d,k) = _
    rw [nj_raw_frame_fourier]
    have hz' : ¬(a.2=(0,0) ∧ a.1=(0,0)) := by
      intro h
      exact hz (Prod.ext h.2 h.1)
    simp only [q1NodalNewNodeFrameFourierFamily,q1NodalNewNodeFrameFourierBlock,if_neg hz']



private noncomputable def jtF (N : ℕ) := QFTMatrix N ⊗ₖ QFTMatrix N
private noncomputable def jtMu (N : ℕ) (k : Fin N × Fin N) : ℝ :=
  (2/3 : ℝ)*(4-q1PeriodicCos N k.1-q1PeriodicCos N k.2-
    2*q1PeriodicCos N k.1*q1PeriodicCos N k.2)
private noncomputable def jtS (N : ℕ) (k : Fin N × Fin N) : ℂ :=
  (Real.sqrt (q1PeriodicMassSymbol N k.1) : ℂ)⁻¹ *
    (Real.sqrt (q1PeriodicMassSymbol N k.2) : ℂ)⁻¹
private noncomputable def jtG (N : ℕ) [NeZero N] (k : Fin N × Fin N) : ℂ :=
  if k=(0,0) then 0 else (jtMu N k : ℂ)⁻¹

private theorem jtF_unitary (N : ℕ) [NeZero N] :
    (jtF N)ᴴ * jtF N = 1 ∧ jtF N * (jtF N)ᴴ = 1 := by
  have h := q1_grid_fourier_unitary N
  constructor <;> simp only [jtF,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,h.1,h.2,Matrix.one_kronecker_one]


private theorem jt_mass_energy (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    q1PeriodicMassSymbol N k.1 * q1PeriodicMassSymbol N k.2 *
      q1PeriodicEnergySymbol2D N k = jtMu N k := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hc (j : Fin N) : 2+q1PeriodicCos N j ≠ 0 := by
    have h := Real.neg_one_le_cos (q1PeriodicAngle N j)
    change 2+Real.cos (q1PeriodicAngle N j) ≠ 0
    linarith
  unfold q1PeriodicMassSymbol q1PeriodicEnergySymbol2D q1PeriodicEnergySymbol q1Lambda jtMu
  field_simp [hn,hc k.1,hc k.2]
  ring

private theorem jtS_square (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    jtS N k * jtS N k =
      ((q1PeriodicMassSymbol N k.1 * q1PeriodicMassSymbol N k.2 : ℝ) : ℂ)⁻¹ := by
  have hs (j : Fin N) : (Real.sqrt (q1PeriodicMassSymbol N j) : ℂ) *
      (Real.sqrt (q1PeriodicMassSymbol N j) : ℂ) = (q1PeriodicMassSymbol N j : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (q1_periodic_mass_symbol_pos N j).le
  unfold jtS
  rw [← mul_inv,← mul_inv]
  congr 1
  push_cast
  calc
    _ = ((Real.sqrt (q1PeriodicMassSymbol N k.1) : ℂ)*
      (Real.sqrt (q1PeriodicMassSymbol N k.1) : ℂ))*
      ((Real.sqrt (q1PeriodicMassSymbol N k.2) : ℂ)*
      (Real.sqrt (q1PeriodicMassSymbol N k.2) : ℂ)) := by ring
    _ = _ := by rw [hs,hs]

private theorem jt_frame (N : ℕ) :
    q1PeriodicFrame2D N = jtF N * Matrix.diagonal (jtS N) := by
  unfold q1PeriodicFrame2D q1PeriodicFrame jtF
  rw [Matrix.mul_kronecker_mul]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [q1PeriodicNormalizer,Matrix.kroneckerMap_apply,Matrix.diagonal_apply,
    jtS,Prod.mk.injEq]
  by_cases h : i=k <;> by_cases h' : j=l <;> simp [h,h']

private theorem jt_green_fourier (N : ℕ) [NeZero N] :
    (jtF N)ᴴ * q1PeriodicGreen2D N * jtF N = Matrix.diagonal (jtG N) := by
  have hu := jtF_unitary N
  unfold q1PeriodicGreen2D
  rw [jt_frame,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (jtF N)ᴴ,hu.1,Matrix.one_mul]
  simp only [Matrix.mul_one,← Matrix.mul_assoc]
  simp only [q1PeriodicEnergyGreen2D,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  have hstar : star (jtS N k) = jtS N k := by simp [jtS]
  simp only [Pi.star_apply]
  rw [hstar]
  by_cases hk : k=(0,0)
  · simp [jtG,hk]
  · simp only [jtG,if_neg hk]
    calc
      _ = (jtS N k * jtS N k) * (q1PeriodicEnergySymbol2D N k : ℂ)⁻¹ := by ring
      _ = _ := by rw [jtS_square,← mul_inv,← Complex.ofReal_mul,jt_mass_energy]


private theorem jt_reduced_green_fourier (N : ℕ) [NeZero N] :
    (jtF N)ᴴ * q1PeriodicReducedGreen2D N * jtF N =
      Matrix.diagonal (fun k : Fin N × Fin N =>
        if k=(0,0) then (0:ℂ) else (((1/(N:ℝ))^2:ℝ):ℂ)*(jtMu N k:ℂ)⁻¹) := by
  unfold q1PeriodicReducedGreen2D
  rw [Matrix.mul_smul,Matrix.smul_mul,jt_green_fourier]
  ext i j
  simp only [Matrix.smul_apply,Matrix.diagonal_apply,jtG]
  by_cases h : i=j
  · subst j
    simp only [ite_true]
    split_ifs <;> simp
  · simp [h]

private theorem jt_left_pull {I J K L A : Type*} [Fintype I] [Fintype L]
    (F : Matrix I J ℂ) (B : Matrix I L ℂ) (C : Matrix L K ℂ) (e : A → J) :
    (F.submatrix id e)ᴴ * B * C = (Fᴴ * B * C).submatrix e id := by
  ext i j
  rfl

private noncomputable def jtT (N : ℕ) :
    Matrix (Q1AliasCoords N) (Fin N × Fin N) ℂ := fun a k =>
  if a.2=k then (2*q1NodalAliasV (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1 : ℝ) else 0

private theorem jt_transfer_entry (N : ℕ) (e : Fin 2) (k l : Fin N) :
    q1PeriodicFourierTransfer N (q1AliasIndex N e k) l =
      if k=l then (((1+q1NodalSignedCos (q1AliasCos N k) e)/Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  by_cases h : k=l
  · subst l
    fin_cases e <;> simp [q1PeriodicFourierTransfer,q1_alias_index_eq_iff,q1NodalSignedCos,sub_eq_add_neg]
  · fin_cases e <;> simp [q1PeriodicFourierTransfer,q1_alias_index_eq_iff,h]

private theorem jt_interpolation (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ * q1PeriodicInterpolation2D N * jtF N = jtT N := by
  have hi : q1PeriodicInterpolation2D N * jtF N =
      jtF (2*N) * (q1PeriodicFourierTransfer N ⊗ₖ q1PeriodicFourierTransfer N) := by
    unfold q1PeriodicInterpolation2D jtF
    rw [← Matrix.mul_kronecker_mul,q1_grid_interpolation_fourier_matrix,
      Matrix.mul_kronecker_mul]
  have ht : (jtF (2*N))ᴴ * q1PeriodicInterpolation2D N * jtF N =
      q1PeriodicFourierTransfer N ⊗ₖ q1PeriodicFourierTransfer N := by
    rw [Matrix.mul_assoc,hi,← Matrix.mul_assoc,(jtF_unitary (2*N)).1,Matrix.one_mul]
  change ((jtF (2*N)).submatrix id (q1NodalAliasIndex2D N))ᴴ *
    q1PeriodicInterpolation2D N * jtF N = jtT N
  rw [jt_left_pull,ht]
  ext ⟨⟨e,f⟩,⟨k,l⟩⟩ ⟨i,j⟩
  change q1PeriodicFourierTransfer N (q1AliasIndex N e k) i *
    q1PeriodicFourierTransfer N (q1AliasIndex N f l) j = _
  rw [jt_transfer_entry,jt_transfer_entry]
  by_cases hk : k=i <;> by_cases hl : l=j
  · subst i; subst j
    simp only [jtT,ite_true]
    have hs : (Real.sqrt 2 : ℂ)*(Real.sqrt 2 : ℂ)=2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)
    unfold q1NodalAliasV
    push_cast
    rw [div_mul_div_comm,hs]
    ring
  · simp [jtT,hk,hl]
  · simp [jtT,hk,hl]
  · simp [jtT,hk,hl]


private theorem jt_reduced_transfer_fourier (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ * q1PeriodicReducedTransfer2D N * jtF N =
      fun a k => if a.2=k then
        (q1NodalAliasV (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1 : ℂ) else 0 := by
  unfold q1PeriodicReducedTransfer2D
  rw [Matrix.mul_smul,Matrix.smul_mul,jt_interpolation]
  ext a k
  simp only [Matrix.smul_apply,jtT]
  split_ifs
  · push_cast
    ring
  · simp

private theorem jt_reduced_transfer_fourier_entry (N : ℕ) [NeZero N]
    (a : Q1AliasCoords N) (k : Fin N × Fin N) :
    ((q1NodalAliasFourier2D N)ᴴ * q1PeriodicReducedTransfer2D N * jtF N) a k =
      if a.2=k then
        (q1NodalAliasV (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1 : ℂ) else 0 := by
  rw [jt_reduced_transfer_fourier]



private noncomputable def jaF (N : ℕ) := QFTMatrix N ⊗ₖ QFTMatrix N
private noncomputable def jaMu (N : ℕ) (k : Fin N × Fin N) : ℝ :=
  (2/3 : ℝ)*(4-q1PeriodicCos N k.1-q1PeriodicCos N k.2-
    2*q1PeriodicCos N k.1*q1PeriodicCos N k.2)
private theorem ja_stiffness_fourier (N : ℕ) [NeZero N] :
    (jaF N)ᴴ*q1PeriodicStiffness2D N*jaF N=Matrix.diagonal (fun k => (jaMu N k:ℂ)) := by
  have h := q1_grid_fourier_diagonal N
  simp only [jaF,q1PeriodicStiffness2D,Matrix.mul_add,Matrix.add_mul,
    Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,h.1,h.2.1]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.add_apply,Matrix.kroneckerMap_apply,Matrix.diagonal_apply,
    Prod.mk.injEq]
  by_cases hi : i=k <;> by_cases hj : j=l
  · subst k;subst l
    simp only [and_self,ite_true]
    unfold q1PeriodicStiffnessSymbol q1PeriodicMassSymbol jaMu
    push_cast
    have hn : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
    field_simp
    ring
  · simp [hi,hj]
  · simp [hi,hj]
  · simp [hi,hj]
private theorem ja_pull {I J K : Type*} [Fintype I]
    (F : Matrix I J ℂ) (B : Matrix I I ℂ) (e : K → J) :
    (F.submatrix id e)ᴴ * B * F.submatrix id e =
      (Fᴴ * B * F).submatrix e e := by ext i j; rfl
private theorem ja_alias_cos (N : ℕ) [NeZero N] (e : Fin 2) (k : Fin N) :
    q1PeriodicCos (2*N) (q1AliasIndex N e k) = q1NodalSignedCos (q1AliasCos N k) e := by
  fin_cases e <;> simp [q1NodalSignedCos,q1_alias_cos_low,q1_alias_cos_high]
private theorem ja_fine_mu (N : ℕ) [NeZero N] (e : Fin 2 × Fin 2) (k : Fin N × Fin N) :
    jaMu (2*N) (q1NodalAliasIndex2D N (e,k)) =
      q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e := by
  change (2/3:ℝ)*(4-q1PeriodicCos (2*N) (q1AliasIndex N e.1 k.1)-
    q1PeriodicCos (2*N) (q1AliasIndex N e.2 k.2)-
    2*q1PeriodicCos (2*N) (q1AliasIndex N e.1 k.1)*
      q1PeriodicCos (2*N) (q1AliasIndex N e.2 k.2)) = _
  rw [ja_alias_cos,ja_alias_cos]
  rfl
private theorem ja_alias_stiffness (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ*q1PeriodicStiffness2D (2*N)*q1NodalAliasFourier2D N =
      Matrix.diagonal (fun a : Q1AliasCoords N =>
        (q1NodalAliasMu (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1:ℂ)) := by
  change ((jaF (2*N)).submatrix id (q1NodalAliasIndex2D N))ᴴ *
    q1PeriodicStiffness2D (2*N) *
    (jaF (2*N)).submatrix id (q1NodalAliasIndex2D N) = _
  rw [ja_pull,ja_stiffness_fourier]
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.diagonal_apply,
    (q1NodalAliasIndex2D N).injective.eq_iff]
  by_cases h : a=b
  · subst b; simp only [ite_true]; rw [ja_fine_mu]
  · simp [h]
private theorem ja_original_fine_stiffness (N : ℕ) [NeZero N] :
    (q1NodalAliasFourier2D N)ᴴ*q1NodalNewNodeFineStiffness N*q1NodalAliasFourier2D N =
      (((2*N:ℕ):ℂ)^2) • Matrix.diagonal (fun a : Q1AliasCoords N =>
        (q1NodalAliasMu (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1:ℂ)) := by
  unfold q1NodalNewNodeFineStiffness
  rw [Matrix.mul_smul,Matrix.smul_mul,ja_alias_stiffness]



private noncomputable def jnH : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ :=
  fun e d => (q1NodalNewNodeParitySign e d/2 : ℝ)

private theorem jnH_iso : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry jnH := by
  unfold Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jnH,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two,q1NodalNewNodeParitySign,q1DetailIndex]

private noncomputable def jnV (c₁ c₂ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 1) ℂ :=
  fun e _ => q1NodalAliasV c₁ c₂ e

private theorem jn_v_sq (c₁ c₂ : ℝ) :
    (jnV c₁ c₂)ᴴ*jnV c₁ c₂ =
      (((1+c₁^2)*(1+c₂^2)/4 : ℝ):ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [jnV,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Fin.sum_univ_two,q1NodalAliasV,q1NodalSignedCos,Matrix.smul_apply]
  ring

private theorem jn_v_norm (c₁ c₂ : ℝ) (h₁ : -1≤c₁ ∧ c₁≤1) (h₂ : -1≤c₂ ∧ c₂≤1) :
    ‖jnV c₁ c₂‖≤1 := by
  have hs₁ : c₁^2≤1 := by nlinarith
  have hs₂ : c₂^2≤1 := by nlinarith
  have hp : 0≤(1+c₁^2)*(1+c₂^2)/4 := by positivity
  have hh : (1+c₁^2)*(1+c₂^2)/4≤1 := by
    have := mul_le_mul (show 1+c₁^2≤2 by linarith) (show 1+c₂^2≤2 by linarith)
      (by positivity : (0:ℝ)≤1+c₂^2) (by norm_num : (0:ℝ)≤2)
    nlinarith
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (jnV c₁ c₂)
  rw [jn_v_sq,norm_smul,CStarRing.norm_one,mul_one,Complex.norm_real,Real.norm_of_nonneg hp] at hn
  nlinarith [norm_nonneg (jnV c₁ c₂)]

private noncomputable def jnRow (a b : ℝ) : Matrix (Fin 1) (Fin 3) ℂ :=
  fun _ => ![(a:ℂ),(b:ℂ),0]

private theorem jn_row_sq (a b : ℝ) : ‖jnRow a b‖^2=a^2+b^2 := by
  have hCC : jnRow a b*(jnRow a b)ᴴ = (((a^2+b^2:ℝ):ℂ)) •
      (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [jnRow,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_three,
      Matrix.smul_apply,pow_two]
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (jnRow a b)ᴴ
  rw [Matrix.conjTranspose_conjTranspose,hCC,norm_smul,CStarRing.norm_one,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)),
    Matrix.l2_opNorm_conjTranspose] at hn
  nlinarith only [hn]

private theorem jn_ratio_bound (c₁ c₂ : ℝ)
    (h₁ : -1≤c₁ ∧ c₁≤1) (h₂ : -1≤c₂ ∧ c₂≤1) :
    |c₂*(1-c₁^2)/q1NodalAliasG c₁ c₂|≤3 ∧
    |c₁*(1-c₂^2)/q1NodalAliasG c₁ c₂|≤3 := by
  let A := 1-c₁^2
  let B := 1-c₂^2
  let G := q1NodalAliasG c₁ c₂
  have hA : 0≤A ∧ A≤1 := by dsimp [A]; constructor <;> nlinarith [sq_nonneg c₁]
  have hB : 0≤B ∧ B≤1 := by dsimp [B]; constructor <;> nlinarith [sq_nonneg c₂]
  have hG : A+B≤3*G := by
    dsimp [G,q1NodalAliasG,A,B]
    have h0 := mul_nonneg hA.1 (sub_nonneg.mpr hB.2)
    have h1 := mul_nonneg hB.1 (sub_nonneg.mpr hA.2)
    dsimp [A,B] at h0 h1
    nlinarith
  have hgn : 0≤G := by linarith [hA.1,hB.1]
  have hc₁ : |c₁|≤1 := abs_le.mpr h₁
  have hc₂ : |c₂|≤1 := abs_le.mpr h₂
  have hnum₁ : |c₂*A|≤A := by
    rw [abs_mul,abs_of_nonneg hA.1]
    nlinarith
  have hnum₂ : |c₁*B|≤B := by
    rw [abs_mul,abs_of_nonneg hB.1]
    nlinarith
  change |c₂*A/G|≤3 ∧ |c₁*B/G|≤3
  by_cases hg : G=0
  · simp [hg]
  · have hgp : 0<G := lt_of_le_of_ne hgn (Ne.symm hg)
    rw [abs_div,abs_of_pos hgp,abs_div,abs_of_pos hgp]
    constructor
    · apply (div_le_iff₀ hgp).mpr
      linarith [hB.1]
    · apply (div_le_iff₀ hgp).mpr
      linarith [hA.1]

private theorem jn_row_norm (c₁ c₂ : ℝ)
    (h₁ : -1≤c₁ ∧ c₁≤1) (h₂ : -1≤c₂ ∧ c₂≤1) :
    ‖jnRow (c₂*(1-c₁^2)/q1NodalAliasG c₁ c₂)
      (c₁*(1-c₂^2)/q1NodalAliasG c₁ c₂)‖≤6 := by
  obtain ⟨ha,hb⟩ := jn_ratio_bound c₁ c₂ h₁ h₂
  have has : (c₂*(1-c₁^2)/q1NodalAliasG c₁ c₂)^2≤9 := by
    nlinarith [abs_le.mp ha]
  have hbs : (c₁*(1-c₂^2)/q1NodalAliasG c₁ c₂)^2≤9 := by
    nlinarith [abs_le.mp hb]
  have hs := jn_row_sq (c₂*(1-c₁^2)/q1NodalAliasG c₁ c₂)
    (c₁*(1-c₂^2)/q1NodalAliasG c₁ c₂)
  nlinarith [norm_nonneg (jnRow (c₂*(1-c₁^2)/q1NodalAliasG c₁ c₂)
    (c₁*(1-c₂^2)/q1NodalAliasG c₁ c₂))]

private theorem jn_phase_norm (N : ℕ) (k : Fin N × Fin N) :
    ‖Matrix.diagonal (q1NodalNewNodeColumnPhase N k)‖≤1 := by
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro d
  simp only [q1NodalNewNodeColumnPhase,Complex.norm_exp_ofReal_mul_I,le_refl]

private theorem jn_mask_norm :
    ‖Matrix.diagonal (fun e : Fin 2 × Fin 2 => if e=(0,0) then (0:ℂ) else 1)‖≤1 := by
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro e
  split_ifs <;> norm_num

private noncomputable def jnReal (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    Matrix (Fin 2 × Fin 2) (Fin 3) ℂ :=
  fun e d => q1NodalNewNodeRationalLiftBlock N k e d

private theorem jn_real_block_norm (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    ‖jnReal N k‖≤7 := by
  let R := jnReal N k
  have hh : ‖jnH‖≤1 := isometry_norm_le jnH_iso
  change ‖R‖≤7
  by_cases hk : k=(0,0)
  · have he : R=Matrix.diagonal (fun e : Fin 2 × Fin 2 =>
        if e=(0,0) then (0:ℂ) else 1)*jnH := by
      ext e d
      simp only [R,jnReal,q1NodalNewNodeRationalLiftBlock,hk,ite_true,Matrix.diagonal_mul,jnH]
      split_ifs <;> simp
    rw [he]
    have hb := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul jn_mask_norm hh (norm_nonneg _) (by norm_num : (0:ℝ)≤1))
    norm_num at hb ⊢
    linarith
  · let c₁ := q1AliasCos N k.1
    let c₂ := q1AliasCos N k.2
    let a := c₂*(1-c₁^2)/q1NodalAliasG c₁ c₂
    let b := c₁*(1-c₂^2)/q1NodalAliasG c₁ c₂
    have hc₁ : -1≤c₁ ∧ c₁≤1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    have hc₂ : -1≤c₂ ∧ c₂≤1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    have he : R=jnH-jnV c₁ c₂*jnRow a b := by
      ext e d
      fin_cases d <;>
        simp [R,jnReal,q1NodalNewNodeRationalLiftBlock,hk,jnH,jnV,jnRow,
          Matrix.mul_apply,q1NodalNewNodeCouplingNumerator,a,b,c₁,c₂,
          div_eq_mul_inv] <;> ring
    rw [he]
    calc
      _ ≤ ‖jnH‖+‖jnV c₁ c₂*jnRow a b‖ := norm_sub_le _ _
      _ ≤ 1+1*6 := add_le_add hh ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (jn_v_norm c₁ c₂ hc₁ hc₂) (jn_row_norm c₁ c₂ hc₁ hc₂)
          (norm_nonneg _) (by norm_num : (0:ℝ)≤1)))
      _ = 7 := by norm_num

private theorem jn_block_norm (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    ‖q1NodalNewNodeLiftFourierBlock N k‖≤7 := by
  have he : q1NodalNewNodeLiftFourierBlock N k=
      jnReal N k*
        Matrix.diagonal (q1NodalNewNodeColumnPhase N k) := by
    ext e d
    simp only [Matrix.mul_diagonal,q1NodalNewNodeLiftFourierBlock,jnReal]
  rw [he]
  have hb := (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul (jn_real_block_norm N k) (jn_phase_norm N k) (norm_nonneg _)
      (by norm_num : (0:ℝ)≤7))
  simpa only [mul_one] using hb

private theorem jn_block_diagonal_slice {A I K : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (B : K → Matrix A I ℂ) (v : Qatlib.Foundations.PureStateMath.QState (I × K)) (a : A) (k : K) :
    (Matrix.blockDiagonal B *ᵥ v) (a,k) =
      (B k *ᵥ (fun b => v (b,k))) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  simp [ite_mul]

private theorem jn_block_diagonal_norm_le {A I K : Type*}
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
    simpa only [jn_block_diagonal_slice] using hsq
  rw [← norm_toEuclidean_fromVec_sq, ← norm_toEuclidean_fromVec_sq] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  simpa only [mul_pow] using hs


private theorem jn_family_norm (N : ℕ) [NeZero N] :
    ‖q1NodalNewNodeLiftFourierFamily N‖≤7 := by
  have he : q1NodalNewNodeLiftFourierFamily N=
      Matrix.blockDiagonal (q1NodalNewNodeLiftFourierBlock N) := by
    ext a b
    simp only [q1NodalNewNodeLiftFourierFamily,Matrix.blockDiagonal_apply]
  rw [he]
  exact jn_block_diagonal_norm_le _ 7 (by norm_num) (jn_block_norm N)




private theorem jn_coarse_unitary (N : ℕ) [NeZero N] :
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


private noncomputable def njPV (N : ℕ) : Matrix (Q1AliasCoords N) (Fin N × Fin N) ℂ :=
  fun a k => if a.2=k then
    (q1NodalAliasV (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1 : ℂ) else 0

private noncomputable def njGC (N : ℕ) [NeZero N] (k : Fin N × Fin N) : ℂ :=
  if k=(0,0) then 0 else (((1/(N:ℝ))^2:ℝ):ℂ)*(jtMu N k:ℂ)⁻¹

private noncomputable def njAA (N : ℕ) : Matrix (Q1AliasCoords N) (Q1AliasCoords N) ℂ :=
  (((2*N:ℕ):ℂ)^2) • Matrix.diagonal (fun a : Q1AliasCoords N =>
    (q1NodalAliasMu (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1 : ℂ))

private theorem nj_weighted_frame (N : ℕ) [NeZero N] (k : Fin N × Fin N) (d : Fin 3) :
    (∑ e : Fin 2 × Fin 2,
      (q1NodalAliasV (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ) *
      (q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ) *
      q1NodalNewNodeFrameFourierBlock N k e d) =
      (q1NodalNewNodeCouplingNumerator (q1AliasCos N k.1) (q1AliasCos N k.2) d : ℂ) *
        q1NodalNewNodeColumnPhase N k d := by
  by_cases hk : k=(0,0)
  · subst k
    fin_cases d <;>
      norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,q1NodalNewNodeFrameFourierBlock,
        q1NodalNewNodeRawFourierBlock,q1NodalNewNodeParitySign,q1DetailIndex,
        q1NodalAliasV,q1NodalAliasMu,q1NodalSignedCos,q1NodalNewNodeCouplingNumerator,q1AliasCos]
  · fin_cases d <;>
      norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,q1NodalNewNodeFrameFourierBlock,hk,
        q1NodalNewNodeRawFourierBlock,q1NodalNewNodeParitySign,q1DetailIndex,
        q1NodalAliasV,q1NodalAliasMu,q1NodalSignedCos,q1NodalNewNodeCouplingNumerator]
    all_goals push_cast; ring

private theorem nj_p_diag_entry (N : ℕ) [NeZero N] (k : Fin N × Fin N) (a : Q1AliasCoords N) :
    ((njPV N)ᴴ*njAA N) k a =
      if a.2=k then (((2*N:ℕ):ℂ)^2) *
        ((q1NodalAliasV (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1 : ℂ)*
         (q1NodalAliasMu (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1 : ℂ)) else 0 := by
  rw [njAA,Matrix.mul_smul,Matrix.smul_apply,Matrix.mul_diagonal]
  simp only [Matrix.conjTranspose_apply,njPV]
  split_ifs <;> simp

private theorem nj_frequency_coupling (N : ℕ) [NeZero N] (k l : Fin N × Fin N) (d : Fin 3) :
    ((njPV N)ᴴ*njAA N*q1NodalNewNodeFrameFourierFamily N) k (d,l) =
      if k=l then (((2*N:ℕ):ℂ)^2) *
        (q1NodalNewNodeCouplingNumerator (q1AliasCos N k.1) (q1AliasCos N k.2) d : ℂ) *
        q1NodalNewNodeColumnPhase N k d else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [nj_p_diag_entry,q1NodalNewNodeFrameFourierFamily]
  have hs (e : Fin 2 × Fin 2) :
      (∑ j : Fin N × Fin N,
        (if j=k then (((2*N:ℕ):ℂ)^2)*
          ((q1NodalAliasV (q1AliasCos N j.1) (q1AliasCos N j.2) e : ℂ)*
           (q1NodalAliasMu (q1AliasCos N j.1) (q1AliasCos N j.2) e : ℂ)) else 0) *
        (if j=l then q1NodalNewNodeFrameFourierBlock N j e d else 0)) =
      (if k=l then (((2*N:ℕ):ℂ)^2)*
        ((q1NodalAliasV (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ)*
         (q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ))*
          q1NodalNewNodeFrameFourierBlock N k e d else 0) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  simp_rw [hs]
  by_cases h : k=l
  · simp only [if_pos h]
    rw [show (∑ e, (((2*N:ℕ):ℂ)^2)*
        ((q1NodalAliasV (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ)*
         (q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ))*
          q1NodalNewNodeFrameFourierBlock N k e d) =
      (((2*N:ℕ):ℂ)^2) * (∑ e : Fin 2 × Fin 2,
        (q1NodalAliasV (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ)*
        (q1NodalAliasMu (q1AliasCos N k.1) (q1AliasCos N k.2) e : ℂ)*
          q1NodalNewNodeFrameFourierBlock N k e d) by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring]
    rw [nj_weighted_frame]
    ring
  · simp [h]

private theorem nj_coarse_mu (N : ℕ) [NeZero N] (k : Fin N × Fin N) :
    jtMu N k = 4*q1NodalAliasG (q1AliasCos N k.1) (q1AliasCos N k.2) := by
  unfold jtMu q1NodalAliasG
  rw [q1_alias_cos_coarse,q1_alias_cos_coarse]
  ring

private theorem nj_gc_scale (N : ℕ) [NeZero N] (k : Fin N × Fin N) (hk : k≠(0,0)) :
    (((2*N:ℕ):ℂ)^2)*njGC N k =
      (q1NodalAliasG (q1AliasCos N k.1) (q1AliasCos N k.2) : ℂ)⁻¹ := by
  unfold njGC
  rw [if_neg hk,nj_coarse_mu]
  push_cast
  rw [_root_.mul_inv_rev]
  have hN : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  have hs : (((2*N:ℕ):ℂ)^2)*((1/(N:ℂ))^2)*(4:ℂ)⁻¹=1 := by
    push_cast
    field_simp [hN]
    ring
  calc
    _ = ((((2*N:ℕ):ℂ)^2)*((1/(N:ℂ))^2)*(4:ℂ)⁻¹) *
      (q1NodalAliasG (q1AliasCos N k.1) (q1AliasCos N k.2):ℂ)⁻¹ := by push_cast; ring
    _ = _ := by rw [hs,one_mul]

private theorem nj_correction_entry (N : ℕ) [NeZero N] (a : Q1AliasCoords N)
    (d : Fin 3) (k : Fin N × Fin N) :
    (njPV N * Matrix.diagonal (njGC N) * (njPV N)ᴴ * njAA N *
      q1NodalNewNodeFrameFourierFamily N) a (d,k) =
      if a.2=k then
        (q1NodalAliasV (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1 : ℂ)*
        njGC N a.2 * (((2*N:ℕ):ℂ)^2) *
        (q1NodalNewNodeCouplingNumerator (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) d:ℂ)*
        q1NodalNewNodeColumnPhase N a.2 d else 0 := by
  have he : njPV N * Matrix.diagonal (njGC N) * (njPV N)ᴴ * njAA N *
      q1NodalNewNodeFrameFourierFamily N =
    njPV N * (Matrix.diagonal (njGC N) *
      ((njPV N)ᴴ * njAA N*q1NodalNewNodeFrameFourierFamily N)) := by simp only [Matrix.mul_assoc]
  rw [he,Matrix.mul_apply,Finset.sum_eq_single a.2]
  · rw [Matrix.diagonal_mul,nj_frequency_coupling]
    simp only [njPV,ite_true]
    split_ifs <;> simp
    ring
  · intro j _ hj
    simp [njPV,Ne.symm hj]
  · simp

private theorem nj_family_difference (N : ℕ) [NeZero N] :
    q1NodalNewNodeFrameFourierFamily N -
      njPV N * Matrix.diagonal (njGC N) * (njPV N)ᴴ * njAA N *
        q1NodalNewNodeFrameFourierFamily N = q1NodalNewNodeLiftFourierFamily N := by
  ext a ⟨d,k⟩
  rw [Matrix.sub_apply,nj_correction_entry]
  by_cases h : a.2=k
  · cases h
    simp only [q1NodalNewNodeFrameFourierFamily,q1NodalNewNodeLiftFourierFamily,ite_true]
    by_cases hz : a.2=(0,0)
    · simp [q1NodalNewNodeFrameFourierBlock,q1NodalNewNodeLiftFourierBlock,
        q1NodalNewNodeRationalLiftBlock,njGC,hz,q1NodalNewNodeRawFourierBlock]
      split_ifs <;> simp
    · have hs :
        (q1NodalAliasV (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1:ℂ)*
          njGC N a.2 * (((2*N:ℕ):ℂ)^2) =
        (q1NodalAliasV (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1:ℂ)*
          (q1NodalAliasG (q1AliasCos N a.2.1) (q1AliasCos N a.2.2):ℂ)⁻¹ := by
        calc
          _ = (q1NodalAliasV (q1AliasCos N a.2.1) (q1AliasCos N a.2.2) a.1:ℂ)*
            ((((2*N:ℕ):ℂ)^2)*njGC N a.2) := by ring
          _ = _ := by rw [nj_gc_scale N a.2 hz]
      rw [hs]
      simp only [q1NodalNewNodeFrameFourierBlock,hz,false_and,if_false,
        q1NodalNewNodeRawFourierBlock,q1NodalNewNodeLiftFourierBlock,
        q1NodalNewNodeRationalLiftBlock]
      push_cast
      ring
  · simp [q1NodalNewNodeFrameFourierFamily,q1NodalNewNodeLiftFourierFamily,h]

/-- Original assembled coarse subtraction has exactly the stated unrotated Fourier block. -/
theorem q1_nodal_new_node_lift_fourier :
    ∀ (N : ℕ) [NeZero N],
    (q1NodalAliasFourier2D N)ᴴ * q1NodalNewNodeRitzLift N *
      q1NodalNewNodeCoarseFourier N =
      (q1NodalNewNodeMesh N : ℂ) • q1NodalNewNodeLiftFourierFamily N := by
  intro N _
  let W := q1NodalAliasFourier2D N
  let F := jtF N
  let P := q1PeriodicReducedTransfer2D N
  let G := q1PeriodicReducedGreen2D N
  let A := q1NodalNewNodeFineStiffness N
  let B := q1NodalNewNodeFrame N
  let C := q1NodalNewNodeCoarseFourier N
  have hF : F*Fᴴ=1 := (jtF_unitary N).2
  have hW : W*Wᴴ=1 := (q1_nodal_alias_fourier_2d_unitary N).2
  have ht : Wᴴ * (P*G*Pᴴ*A*B) * C =
      (Wᴴ*P*F)*(Fᴴ*G*F)*(Wᴴ*P*F)ᴴ*(Wᴴ*A*W)*(Wᴴ*B*C) := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    simp only [←Matrix.mul_assoc F Fᴴ,←Matrix.mul_assoc W Wᴴ,hF,hW,Matrix.one_mul]
  change Wᴴ*(B-P*G*(Pᴴ*A*B))*C = _
  have he : P*G*(Pᴴ*A*B)=P*G*Pᴴ*A*B := by simp only [Matrix.mul_assoc]
  rw [he,Matrix.mul_sub,Matrix.sub_mul,ht]
  change _ = _
  dsimp only [W,F,P,G,A,B,C]
  rw [jt_reduced_transfer_fourier,jt_reduced_green_fourier,ja_original_fine_stiffness,
    q1_nodal_new_node_frame_fourier]
  change (q1NodalNewNodeMesh N:ℂ) • q1NodalNewNodeFrameFourierFamily N -
    (njPV N * Matrix.diagonal (njGC N) * (njPV N)ᴴ * njAA N *
      ((q1NodalNewNodeMesh N:ℂ) • q1NodalNewNodeFrameFourierFamily N)) = _
  rw [Matrix.mul_smul,←smul_sub,nj_family_difference]

/-- The original whole-grid mean-free new-node Ritz lift is uniformly O(h). -/
theorem q1_nodal_new_node_lift_norm :
    ∀ (N : ℕ) [NeZero N],
    ‖q1NodalNewNodeRitzLift N‖ ≤ 7*q1NodalNewNodeMesh N := by
  intro N _
  let W := q1NodalAliasFourier2D N
  let F := q1NodalNewNodeCoarseFourier N
  let J := q1NodalNewNodeRitzLift N
  have hW := q1_nodal_alias_fourier_2d_unitary N
  have hF := jn_coarse_unitary N
  have hnW : ‖W‖≤1 := isometry_norm_le hW.1
  have hnF : ‖Fᴴ‖≤1 := isometry_norm_le (by
    change (Fᴴ)ᴴ*Fᴴ=1
    simpa only [Matrix.conjTranspose_conjTranspose] using hF.2)
  have hw' : W*Wᴴ=1 := hW.2
  have hf' : F*Fᴴ=1 := hF.2
  have he : J=W*(Wᴴ*J*F)*Fᴴ := by
    calc
      J=(W*Wᴴ)*J*(F*Fᴴ) := by rw [hw',hf',Matrix.one_mul,Matrix.mul_one]
      _=W*(Wᴴ*J*F)*Fᴴ := by simp only [Matrix.mul_assoc]
  have hh : 0≤q1NodalNewNodeMesh N := by unfold q1NodalNewNodeMesh; positivity
  calc
    ‖J‖ = ‖W*(Wᴴ*J*F)*Fᴴ‖ := congrArg norm he
    _ ≤ (‖W‖*‖Wᴴ*J*F‖)*‖Fᴴ‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ‖Wᴴ*J*F‖ := by
      calc
        _ ≤ (1*‖Wᴴ*J*F‖)*1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hnW (norm_nonneg _)) hnF
            (norm_nonneg _) (by simpa only [one_mul] using norm_nonneg (Wᴴ*J*F))
        _ = _ := by ring
    _ ≤ 7*q1NodalNewNodeMesh N := by
      change ‖(q1NodalAliasFourier2D N)ᴴ*q1NodalNewNodeRitzLift N*
        q1NodalNewNodeCoarseFourier N‖≤_
      rw [q1_nodal_new_node_lift_fourier,norm_smul,Complex.norm_real,
        Real.norm_of_nonneg hh]
      nlinarith [jn_family_norm N]


end QuantumAlgorithmResearch.RitzQuantumAccess
