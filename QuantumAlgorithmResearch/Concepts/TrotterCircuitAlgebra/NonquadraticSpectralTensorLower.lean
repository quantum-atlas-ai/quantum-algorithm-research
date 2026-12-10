module

public import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorSource.TensorPhaseLowerBound
public import Mathlib.Analysis.Matrix.Spectrum
public import Qatlib.Concepts.WalkSearch.RankOneSpectralSearch

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker

private theorem tensor_eigenline_residual {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (V : Matrix J J ℂ) (u : QState I) (φ : QState J) (z : ℂ)
    (hu : Normalized u) (hφ : Normalized φ) (hAu : A *ᵥ u = z • u) :
    ‖toEuclidean_fromVec (z • (V *ᵥ φ)-φ)‖ ≤ ‖A ⊗ₖ V-1‖ := by
  have he : (A ⊗ₖ V-1) *ᵥ TensorState u φ =
      TensorState u (z • (V *ᵥ φ)-φ) := by
    rw [Matrix.sub_mulVec,kronecker_mulVec_tensorState,Matrix.one_mulVec,hAu]
    funext ij
    change (z*u ij.1)*(V *ᵥ φ) ij.2-u ij.1*φ ij.2 =
      u ij.1*(z*(V *ᵥ φ) ij.2-φ ij.2)
    ring_nf
  have hb := l2_norm_mulVec_fromVec_le (A ⊗ₖ V-1) (TensorState u φ)
  rw [he,tensorState_l2_norm,tensorState_l2_norm,
    (normalized_iff_norm_toEuclidean_fromVec u).mp hu,
    (normalized_iff_norm_toEuclidean_fromVec φ).mp hφ] at hb
  simpa only [one_mul,mul_one] using hb

/-- Two actual left eigenlines cannot both be cancelled by an arbitrary
right unitary. The right factor need not have matching eigenvectors,
matching dimensions, or any relation to the left matrix. -/
theorem tensor_eigenphase_separation {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty J]
    (A : Matrix I I ℂ) (V : Matrix J J ℂ) (hV : V ∈ Matrix.unitaryGroup J ℂ)
    (u v : QState I) (hu : Normalized u) (hv : Normalized v)
    (z w : ℂ) (hAu : A *ᵥ u = z • u) (hAv : A *ᵥ v = w • v) :
    ‖z-w‖/2 ≤ ‖A ⊗ₖ V-1‖ := by
  let φ : QState J := Ket (Classical.arbitrary J)
  have hφ : Normalized φ := normalized_ket _
  have hVφ : ‖toEuclidean_fromVec (V *ᵥ φ)‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec _).mp (normalized_applyGate hV hφ)
  have hz := tensor_eigenline_residual A V u φ z hu hφ hAu
  have hw := tensor_eigenline_residual A V v φ w hv hφ hAv
  have he : toEuclidean_fromVec (z • (V *ᵥ φ)-φ) -
      toEuclidean_fromVec (w • (V *ᵥ φ)-φ) =
      (z-w) • toEuclidean_fromVec (V *ᵥ φ) := by
    ext j
    change (z*(V *ᵥ φ) j-φ j)-(w*(V *ᵥ φ) j-φ j) = (z-w)*(V *ᵥ φ) j
    ring_nf
  have ht := norm_sub_le (toEuclidean_fromVec (z • (V *ᵥ φ)-φ))
    (toEuclidean_fromVec (w • (V *ᵥ φ)-φ))
  rw [he,norm_smul,hVφ,mul_one] at ht
  linarith

/-- A traceless Hermitian matrix has two actual eigenvalues bracketing
zero whose separation dominates its operator norm. -/
theorem traceless_hermitian_spectral_diameter {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (htrace : Matrix.trace A = 0) :
    ∃ i j : I, hA.eigenvalues i ≤ 0 ∧ 0 ≤ hA.eigenvalues j ∧
      ‖A‖ ≤ hA.eigenvalues j-hA.eigenvalues i ∧
        hA.eigenvalues j-hA.eigenvalues i ≤ 2*‖A‖ := by
  obtain ⟨i,_hi,hmin⟩ := Finset.exists_min_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  obtain ⟨j,_hj,hmax⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  have hs : ∑ k : I, hA.eigenvalues k = 0 := by
    have ht := hA.trace_eq_sum_eigenvalues
    rw [htrace] at ht
    simpa using congrArg Complex.re ht.symm
  have hc : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hsumlo : (Fintype.card I : ℝ)*hA.eigenvalues i ≤ 0 := by
    have h := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset I)) =>
      hmin k (Finset.mem_univ k))
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hs] using h
  have hsumhi : 0 ≤ (Fintype.card I : ℝ)*hA.eigenvalues j := by
    have h := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset I)) =>
      hmax k (Finset.mem_univ k))
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hs] using h
  have hlo : hA.eigenvalues i ≤ 0 := by nlinarith
  have hhi : 0 ≤ hA.eigenvalues j := by nlinarith
  have hn : ‖A‖ = ‖fun k : I => (hA.eigenvalues k : ℂ)‖ := by
    conv_lhs => rw [hA.spectral_theorem,Unitary.conjStarAlgAut_apply]
    rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hA.eigenvectorUnitary.property),
      CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]
    congr 1
  have hdiam : 0 ≤ hA.eigenvalues j-hA.eigenvalues i := by linarith
  have hnorm : ‖A‖ ≤ hA.eigenvalues j-hA.eigenvalues i := by
    rw [hn]
    apply (pi_norm_le_iff_of_nonneg hdiam).mpr
    intro k
    rw [Complex.norm_real,Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [hmin k (Finset.mem_univ k),hmax k (Finset.mem_univ k)]
  have heig (k : I) : |hA.eigenvalues k| ≤ ‖A‖ := by
    rw [hn]
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      norm_le_pi_norm (fun k : I => (hA.eigenvalues k : ℂ)) k
  refine ⟨i,j,hlo,hhi,hnorm,?_⟩
  linarith [(abs_le.mp (heig i)).1,(abs_le.mp (heig j)).2]

private theorem spectral_phase_chord (x y : ℝ) (hxy : |x-y| ≤ Real.pi) :
    |x-y|/Real.pi ≤
      ‖Complex.exp (Complex.I*(x : ℂ))-Complex.exp (Complex.I*(y : ℂ))‖/2 := by
  have he : Complex.exp (Complex.I*(x : ℂ))-Complex.exp (Complex.I*(y : ℂ)) =
      Complex.exp (Complex.I*(y : ℂ))*(Complex.exp (Complex.I*((x-y : ℝ) : ℂ))-1) := by
    rw [mul_sub,← Complex.exp_add,mul_one]
    congr 1
    push_cast
    ring_nf
  have hu : ‖Complex.exp (Complex.I*(y : ℂ))‖ = 1 := by simp [Complex.norm_exp]
  rw [he,norm_mul,hu,one_mul,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
  have hh : |(x-y)/2| ≤ Real.pi/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    exact div_le_div_of_nonneg_right hxy (by norm_num)
  have hs := Real.mul_abs_le_abs_sin hh
  calc
    _ = (2/Real.pi)*|(x-y)/2| := by
      rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
      ring_nf
    _ ≤ |Real.sin ((x-y)/2)| := hs
    _ = _ := by ring_nf

/-- A small traceless skew exponential has a dimension-independent tensor
lower bound against every nonempty right unitary, with no spectral witness
or noncancellation assumption supplied by the consumer. -/
theorem traceless_skew_exp_tensor_lower {I J : Type}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    (D : Matrix I I ℂ) (hD : Dᴴ = -D) (htrace : Matrix.trace D = 0)
    (a : ℝ) (ha : |a| * ‖D‖ ≤ 1)
    (V : Matrix J J ℂ) (hV : V ∈ Matrix.unitaryGroup J ℂ) :
    |a| * ‖D‖/Real.pi ≤ ‖(NormedSpace.exp (a • D)) ⊗ₖ V-1‖ := by
  let A : Matrix I I ℂ := Complex.I • D
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp only [A]
    rw [Matrix.conjTranspose_smul,hD]
    simp
  have htA : Matrix.trace A = 0 := by simp [A,Matrix.trace_smul,htrace]
  have hnA : ‖A‖ = ‖D‖ := by simp [A,norm_smul]
  obtain ⟨i,j,hlo,hhi,hdiam,hdiamUpper⟩ := traceless_hermitian_spectral_diameter A hA htA
  rw [hnA] at hdiam hdiamUpper
  let u : I → QState I := fun k => ⇑(hA.eigenvectorBasis k)
  have hnu (k : I) : Normalized (u k) := by
    apply (normalized_iff_norm_toEuclidean_fromVec _).mpr
    change ‖hA.eigenvectorBasis k‖ = 1
    exact hA.eigenvectorBasis.orthonormal.1 k
  have hevol : HamiltonianEvolution A a = NormedSpace.exp (a • D) := by
    unfold HamiltonianEvolution A
    congr 1
    rw [smul_smul]
    have hc : (-Complex.I*(a : ℂ))*Complex.I = (a : ℂ) := by
      calc
        _ = -(Complex.I*Complex.I)*(a : ℂ) := by ring_nf
        _ = _ := by rw [Complex.I_mul_I]; ring_nf
    rw [hc]
    ext x y
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  have heigen (k : I) : NormedSpace.exp (a • D) *ᵥ u k =
      Complex.exp (Complex.I*((-a*hA.eigenvalues k : ℝ) : ℂ)) • u k := by
    have hbase : A *ᵥ u k = (hA.eigenvalues k : ℂ) • u k := by
      have h := hA.mulVec_eigenvectorBasis k
      apply h.trans
      ext x
      simp only [u,Pi.smul_apply,Complex.real_smul,smul_eq_mul]
    have h := hamiltonianEvolution_eigenvector A (u k) (hA.eigenvalues k) a hbase
    rw [hevol] at h
    have hphase : (-Complex.I*(a : ℂ))*(hA.eigenvalues k : ℂ) =
        Complex.I*((-a*hA.eigenvalues k : ℝ) : ℂ) := by
      push_cast
      ring_nf
    rw [hphase] at h
    exact h
  have hab : |(-a*hA.eigenvalues j)-(-a*hA.eigenvalues i)| =
      |a| * (hA.eigenvalues j-hA.eigenvalues i) := by
    rw [show (-a*hA.eigenvalues j)-(-a*hA.eigenvalues i) =
      -a*(hA.eigenvalues j-hA.eigenvalues i) by ring_nf,
      abs_mul,abs_neg,abs_of_nonneg (by linarith : 0 ≤ hA.eigenvalues j-hA.eigenvalues i)]
  have hphase : |(-a*hA.eigenvalues j)-(-a*hA.eigenvalues i)| ≤ Real.pi := by
    rw [hab]
    have h := mul_le_mul_of_nonneg_left hdiamUpper (abs_nonneg a)
    nlinarith [Real.pi_gt_three]
  calc
    _ ≤ |a| * (hA.eigenvalues j-hA.eigenvalues i)/Real.pi :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiam (abs_nonneg a)) Real.pi_pos.le
    _ = |(-a*hA.eigenvalues j)-(-a*hA.eigenvalues i)|/Real.pi := by rw [hab]
    _ ≤ ‖Complex.exp (Complex.I*((-a*hA.eigenvalues j : ℝ) : ℂ))-
        Complex.exp (Complex.I*((-a*hA.eigenvalues i : ℝ) : ℂ))‖/2 :=
      spectral_phase_chord _ _ hphase
    _ ≤ _ := tensor_eigenphase_separation _ V hV (u j) (u i) (hnu j) (hnu i)
      _ _ (heigen j) (heigen i)

#print axioms tensor_eigenphase_separation
#print axioms traceless_hermitian_spectral_diameter
#print axioms traceless_skew_exp_tensor_lower

end TrotterNonquadraticResearch
