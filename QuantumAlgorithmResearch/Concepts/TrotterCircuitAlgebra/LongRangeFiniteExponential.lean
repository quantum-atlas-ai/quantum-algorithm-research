module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticExponentialStability
public import Qatlib.Concepts.LocalMachine.LocalTransport.MatrixRepresentationBridges
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

@[expose] public section

/-! Finite-entry Hermitian symmetrization, an explicit Taylor remainder, and
the actual rounded-squaring trace for a full-phase matrix exponential.
Grid extraction and the Python execution trace are separate obligations. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge
open scoped Classical BigOperators Matrix.Norms.L2Operator

variable {D : ℕ}

def finiteHermitianPart (M : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  (1/2 : ℂ) • (M+Mᴴ)

theorem finiteHermitianPart_hermitian (M : Matrix (Fin D) (Fin D) ℂ) :
    (finiteHermitianPart M).IsHermitian := by
  rw [Matrix.IsHermitian, finiteHermitianPart, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  simp [add_comm]

private theorem finiteEntry_operator_error (A B : Matrix (Fin D) (Fin D) ℂ)
    (eta : ℝ) (heta : 0 ≤ eta) (hentry : ∀ i j, ‖A i j-B i j‖ ≤ eta) :
    ‖A-B‖ ≤ (D : ℝ)*eta := by
  have h := Qatlib.Concepts.LocalMachine.LocalTransport.spectralFrobenius_le_entry_bound (A-B) eta heta hentry
  have hroot : Real.sqrt (((D*D : ℕ) : ℝ))=(D : ℝ) := by
    rw [Nat.cast_mul,← pow_two,Real.sqrt_sq (Nat.cast_nonneg D)]
  simp only [Fintype.card_fin] at h
  rw [hroot] at h
  exact (spectral_operator_norm_le_frobenius (A-B)).trans h

theorem finiteHermitianPart_input_error (M H : Matrix (Fin D) (Fin D) ℂ)
    (hH : H.IsHermitian) (eta : ℝ) (heta : 0 ≤ eta)
    (hentry : ∀ i j, ‖M i j-H i j‖ ≤ eta) :
    ‖finiteHermitianPart M-H‖ ≤ (D : ℝ)*eta := by
  have hn := finiteEntry_operator_error M H eta heta hentry
  have he : finiteHermitianPart M-H=(1/2 : ℂ) • ((M-H)+(M-H)ᴴ) := by
    rw [finiteHermitianPart, Matrix.conjTranspose_sub, hH.eq]
    module
  rw [he,norm_smul]
  norm_num only [norm_div, norm_one, Complex.norm_ofNat] at *
  have hs := norm_add_le (M-H) (M-H)ᴴ
  rw [Matrix.l2_opNorm_conjTranspose] at hs
  nlinarith

theorem finiteHermitianPart_evolution_error (M H : Matrix (Fin D) (Fin D) ℂ)
    (hH : H.IsHermitian) (q eta : ℝ) (heta : 0 ≤ eta)
    (hentry : ∀ i j, ‖M i j-H i j‖ ≤ eta) :
    ‖HamiltonianEvolution (finiteHermitianPart M) q-HamiltonianEvolution H q‖ ≤
      |q| * (D : ℝ)*eta := by
  have h := hermitian_evolution_noncommuting_stability_fintype
    (finiteHermitianPart M) H q (finiteHermitianPart_hermitian M) hH
  have he := finiteHermitianPart_input_error M H hH eta heta hentry
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left he (abs_nonneg q)])

/-- Degree N, hence N+1 terms, of the actual Banach-algebra exponential. -/
def finiteExpTaylor (Z : Matrix (Fin D) (Fin D) ℂ) (N : ℕ) :
    Matrix (Fin D) (Fin D) ℂ :=
  ∑ k ∈ Finset.range (N+1), ((k.factorial : ℂ)⁻¹) • Z^k

/-- A geometric tail suffices once scaling has made the generator norm <=1/2.
No matrix-output error is supplied as a premise. -/
theorem finiteExpTaylor_error [NeZero D] (Z : Matrix (Fin D) (Fin D) ℂ) (N : ℕ)
    (hZ : ‖Z‖ ≤ 1/2) :
    ‖finiteExpTaylor Z N-NormedSpace.exp Z‖ ≤ (1/2 : ℝ)^N := by
  have ht := (hasSum_nat_add_iff' (N+1)).mpr
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Z)
  have hg : HasSum (fun n : ℕ => (1/2 : ℝ)^(n+(N+1))) ((1/2 : ℝ)^N) := by
    have hh := HasSum.mul_left ((1/2 : ℝ)^(N+1))
      (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
    convert hh using 1
    · funext n
      rw [pow_add]
      ring
    · norm_num [pow_succ]
      ring
  have htail := ht.norm_le_of_bounded hg (fun n => ?_)
  · simpa only [finiteExpTaylor, norm_sub_rev] using! htail
  · rw [norm_smul,norm_inv,Complex.norm_natCast]
    have hf : (1 : ℝ) ≤ ((n+(N+1)).factorial : ℝ) := by
      exact_mod_cast (Nat.factorial_pos (n+(N+1)))
    have hi : (((n+(N+1)).factorial : ℝ))⁻¹ ≤ 1 := by
      have h := one_div_le_one_div_of_le (show (0 : ℝ)<1 by norm_num) hf
      simpa only [one_div,inv_one] using! h
    have hp := (norm_pow_le Z (n+(N+1))).trans
      (pow_le_pow_left₀ (norm_nonneg Z) hZ (n+(N+1)))
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans
      (by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1/2 by norm_num) (n+(N+1))])

/-- Multiplication of an approximate unitary square has only quadratic local
inflation; no norm bound on the approximate matrix is assumed for free. -/
theorem finite_square_error (X V : Matrix (Fin D) (Fin D) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    ‖X*X-V*V‖ ≤ 2*‖X-V‖+‖X-V‖^2 := by
  have hVn : ‖V‖ ≤ 1 := l2_norm_unitary_le_one hV
  have hXn : ‖X‖ ≤ ‖X-V‖+1 := by
    have h := norm_add_le (X-V) V
    simpa only [sub_add_cancel] using! h.trans (show ‖X-V‖+‖V‖ ≤ ‖X-V‖+1 by linarith)
  have he : X*X-V*V = X*(X-V)+(X-V)*V := by noncomm_ring
  rw [he]
  calc
    _ ≤ ‖X*(X-V)‖+‖(X-V)*V‖ := norm_add_le _ _
    _ ≤ ‖X‖*‖X-V‖+‖X-V‖*‖V‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ (‖X-V‖+1)*‖X-V‖+‖X-V‖*1 := by gcongr
    _ = _ := by ring

/-- The same common dyadic grid and componentwise floor used by the numerical
algorithm. Its finite integer data uses the existing quantized input type. -/
def finiteExpQuantized (M : Matrix (Fin D) (Fin D) ℂ) (bits : ℕ) :
    Qatlib.Concepts.LocalMachine.LocalTransport.QuantizedMatrixInput (Fin D) (Fin D) :=
  ⟨fun i j => (⌊(M i j).re*2^bits⌋,⌊(M i j).im*2^bits⌋),bits⟩

def finiteExpRound (M : Matrix (Fin D) (Fin D) ℂ) (bits : ℕ) :
    Matrix (Fin D) (Fin D) ℂ := (finiteExpQuantized M bits).matrix

private theorem finiteExp_floor_error (x : ℝ) (bits : ℕ) :
    |(⌊x*2^bits⌋ : ℝ)/2^bits-x| ≤ 1/2^bits := by
  have hd : (0 : ℝ)<2^bits := by positivity
  have hlo : (⌊x*2^bits⌋ : ℝ)/2^bits ≤ x :=
    (div_le_iff₀ hd).mpr (Int.floor_le (x*2^bits))
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hlo)]
  apply (le_div_iff₀ hd).mpr
  rw [sub_mul,div_mul_cancel₀ _ hd.ne']
  linarith [Int.lt_floor_add_one (x*2^bits)]

theorem finiteExpRound_entry (M : Matrix (Fin D) (Fin D) ℂ) (bits : ℕ) (i j : Fin D) :
    ‖finiteExpRound M bits i j-M i j‖ ≤ 2/(2 : ℝ)^bits := by
  have hre := finiteExp_floor_error (M i j).re bits
  have him := finiteExp_floor_error (M i j).im bits
  have he : finiteExpRound M bits i j =
      (((⌊(M i j).re*2^bits⌋ : ℝ)/2^bits : ℝ) : ℂ)+
        Complex.I*(((⌊(M i j).im*2^bits⌋ : ℝ)/2^bits : ℝ) : ℂ) := by
    change Qatlib.Concepts.LocalMachine.LocalTransport.dyadicValue ((finiteExpQuantized M bits).num i j) bits = _
    unfold Qatlib.Concepts.LocalMachine.LocalTransport.dyadicValue finiteExpQuantized
    push_cast
    ring
  have hn := Complex.norm_le_abs_re_add_abs_im (finiteExpRound M bits i j-M i j)
  rw [he] at hn ⊢
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.sub_im,Complex.add_im,Complex.mul_im,
    zero_mul,mul_zero,add_zero,sub_zero,one_mul,zero_add] at hn
  exact hn.trans ((add_le_add hre him).trans_eq (by ring))

theorem finiteExpRound_error (M : Matrix (Fin D) (Fin D) ℂ) (bits : ℕ) :
    ‖finiteExpRound M bits-M‖ ≤ 2*(D : ℝ)/(2 : ℝ)^bits := by
  have h := finiteEntry_operator_error (finiteExpRound M bits) M (2/(2 : ℝ)^bits)
    (by positivity) (finiteExpRound_entry M bits)
  convert h using 1
  ring

def finiteExpRoundedPowers (Z : Matrix (Fin D) (Fin D) ℂ) (degree bits : ℕ) :
    ℕ → Matrix (Fin D) (Fin D) ℂ
  | 0 => finiteExpRound (finiteExpTaylor Z degree) bits
  | j+1 => finiteExpRound
      (finiteExpRoundedPowers Z degree bits j*finiteExpRoundedPowers Z degree bits j) bits

def finiteExpWorkUnit (steps : ℕ) (e : ℝ) : ℝ := e/(16*(3 : ℝ)^steps)

def finiteExpAccumulatedBudget (j : ℕ) (u : ℝ) : ℝ := ((5*(3 : ℝ)^j-1)/2)*u

private theorem finiteExpAccumulatedBudget_step (j : ℕ) (u : ℝ) :
    finiteExpAccumulatedBudget (j+1) u=3*finiteExpAccumulatedBudget j u+u := by
  unfold finiteExpAccumulatedBudget
  rw [pow_succ]
  ring

private theorem finiteExpAccumulatedBudget_le (steps j : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hj : j ≤ steps) :
    finiteExpAccumulatedBudget j (finiteExpWorkUnit steps e) ≤ 5*e/32 := by
  have hp : (3 : ℝ)^j ≤ (3 : ℝ)^steps := pow_le_pow_right₀ (by norm_num) hj
  have hu : 0 ≤ finiteExpWorkUnit steps e := by unfold finiteExpWorkUnit; positivity
  calc
    _ ≤ (5*(3 : ℝ)^steps/2)*finiteExpWorkUnit steps e := by
      unfold finiteExpAccumulatedBudget
      exact mul_le_mul_of_nonneg_right (by linarith) hu
    _ = _ := by unfold finiteExpWorkUnit; field_simp; ring

/-- The actual floor-rounded Taylor/squaring algorithm has an explicit error
bound. Its only numeric premises are generator norm, cutoff and grid budgets. -/
theorem finiteExpRoundedPowers_accumulated_error [NeZero D]
    (Z : Matrix (Fin D) (Fin D) ℂ) (degree bits steps : ℕ) (e : ℝ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hZ : Zᴴ = -Z) (hnorm : ‖Z‖ ≤ 1/2)
    (hdegree : (1/2 : ℝ)^degree ≤ finiteExpWorkUnit steps e)
    (hgrid : 2*(D : ℝ)/(2 : ℝ)^bits ≤ finiteExpWorkUnit steps e) :
    ‖finiteExpRoundedPowers Z degree bits steps-(NormedSpace.exp Z)^(2^steps)‖ ≤
      finiteExpAccumulatedBudget steps (finiteExpWorkUnit steps e) := by
  let u := finiteExpWorkUnit steps e
  let X := finiteExpRoundedPowers Z degree bits
  let V := fun j : ℕ => (NormedSpace.exp Z)^(2^j)
  have hU : NormedSpace.exp Z ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    simpa only [one_smul] using! general_trotter_exp_unitary Z 1 hZ
  have hVU (j : ℕ) : V j ∈ Matrix.unitaryGroup (Fin D) ℂ := pow_mem hU _
  have hVstep (j : ℕ) : V (j+1)=V j*V j := by
    dsimp [V]
    rw [pow_succ, Nat.mul_two, pow_add]
  have hinit : ‖X 0-V 0‖ ≤ 2*u := by
    have ht := (finiteExpTaylor_error Z degree hnorm).trans hdegree
    have hr := (finiteExpRound_error (finiteExpTaylor Z degree) bits).trans hgrid
    simpa only [X,V,finiteExpRoundedPowers,pow_zero,pow_one] using!
      (norm_sub_le_norm_sub_add_norm_sub (finiteExpRound (finiteExpTaylor Z degree) bits)
        (finiteExpTaylor Z degree) (NormedSpace.exp Z)).trans (show _ ≤ 2*u by linarith)
  have hb : ∀ j, j ≤ steps → ‖X j-V j‖ ≤ finiteExpAccumulatedBudget j u := by
    intro j
    induction j with
    | zero =>
      intro _
      norm_num [finiteExpAccumulatedBudget]
      exact hinit
    | succ j ih =>
      intro hj
      have hjs : j ≤ steps := Nat.le_of_succ_le hj
      have hprev := ih hjs
      have hsmall : ‖X j-V j‖ ≤ 1 :=
        hprev.trans ((finiteExpAccumulatedBudget_le steps j e he0 hjs).trans (by linarith))
      have hsq := finite_square_error (X j) (V j) (hVU j)
      have hlinear : ‖X j*X j-V j*V j‖ ≤ 3*‖X j-V j‖ := by
        nlinarith [norm_nonneg (X j-V j)]
      have hr : ‖X (j+1)-X j*X j‖ ≤ u :=
        (finiteExpRound_error (X j*X j) bits).trans hgrid
      rw [hVstep]
      have ht := (norm_sub_le_norm_sub_add_norm_sub (X (j+1)) (X j*X j) (V j*V j)).trans
        (add_le_add hr hlinear)
      rw [finiteExpAccumulatedBudget_step]
      linarith
  exact hb steps le_rfl

theorem finiteExpRoundedPowers_error [NeZero D]
    (Z : Matrix (Fin D) (Fin D) ℂ) (degree bits steps : ℕ) (e : ℝ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hZ : Zᴴ = -Z) (hnorm : ‖Z‖ ≤ 1/2)
    (hdegree : (1/2 : ℝ)^degree ≤ finiteExpWorkUnit steps e)
    (hgrid : 2*(D : ℝ)/(2 : ℝ)^bits ≤ finiteExpWorkUnit steps e) :
    ‖finiteExpRoundedPowers Z degree bits steps-(NormedSpace.exp Z)^(2^steps)‖ ≤ 5*e/32 :=
  (finiteExpRoundedPowers_accumulated_error Z degree bits steps e he0 he1 hZ hnorm
    hdegree hgrid).trans (finiteExpAccumulatedBudget_le steps steps e he0 le_rfl)

def finiteExpScaledGenerator (A : Matrix (Fin D) (Fin D) ℂ) (q : ℝ) (steps : ℕ) :
    Matrix (Fin D) (Fin D) ℂ :=
  (-Complex.I*((q/(2 : ℝ)^steps : ℝ) : ℂ)) • A

theorem finiteExpScaledGenerator_skew (A : Matrix (Fin D) (Fin D) ℂ)
    (hA : A.IsHermitian) (q : ℝ) (steps : ℕ) :
    (finiteExpScaledGenerator A q steps)ᴴ = -finiteExpScaledGenerator A q steps := by
  simp [finiteExpScaledGenerator,Matrix.conjTranspose_smul,hA.eq,neg_smul]

theorem finiteExpScaledGenerator_norm (A : Matrix (Fin D) (Fin D) ℂ) (q : ℝ) (steps : ℕ) :
    ‖finiteExpScaledGenerator A q steps‖ = |q| * ‖A‖/(2 : ℝ)^steps := by
  simp [finiteExpScaledGenerator,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  ring

theorem finiteExpScaledGenerator_safe (A : Matrix (Fin D) (Fin D) ℂ) (q : ℝ) (steps : ℕ)
    (hscale : 2*|q| * ‖A‖ ≤ (2 : ℝ)^steps) :
    ‖finiteExpScaledGenerator A q steps‖ ≤ 1/2 := by
  rw [finiteExpScaledGenerator_norm]
  apply (div_le_iff₀ (by positivity : (0 : ℝ)<2^steps)).mpr
  linarith

/-- The scalar scaling check can be paid by the finite input's entrywise
real/imaginary magnitude bound, instead of a matrix-norm oracle. -/
theorem finiteExpScaledGenerator_safe_of_entries
    (A : Matrix (Fin D) (Fin D) ℂ) (q bound : ℝ) (steps : ℕ) (hbound : 0 ≤ bound)
    (hentry : ∀ i j, |(A i j).re|+|(A i j).im| ≤ bound)
    (hscale : 2*|q| * (D : ℝ)*bound ≤ (2 : ℝ)^steps) :
    ‖finiteExpScaledGenerator A q steps‖ ≤ 1/2 := by
  have he : ‖A‖ ≤ (D : ℝ)*bound := by
    have h := finiteEntry_operator_error A 0 bound hbound (fun i j => by
      simpa only [Matrix.zero_apply,sub_zero] using!
        (Complex.norm_le_abs_re_add_abs_im (A i j)).trans (hentry i j))
    simpa only [sub_zero] using! h
  apply finiteExpScaledGenerator_safe A q steps
  have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*|q| by positivity)
  nlinarith

/-- The comparison target after the actual number of squarings is the original
Hamiltonian exponential, including its trace phase and signed time. -/
theorem finiteExpScaledGenerator_target (A : Matrix (Fin D) (Fin D) ℂ) (q : ℝ) (steps : ℕ) :
    (NormedSpace.exp (finiteExpScaledGenerator A q steps))^(2^steps)=HamiltonianEvolution A q := by
  letI : NormedAlgebra ℚ (Matrix (Fin D) (Fin D) ℂ) := .restrictScalars ℚ ℝ _
  rw [← NormedSpace.exp_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ,finiteExpScaledGenerator,smul_smul]
  congr 1
  push_cast
  field_simp

def finiteExpApprox (M : Matrix (Fin D) (Fin D) ℂ) (q : ℝ) (degree bits steps : ℕ) :
    Matrix (Fin D) (Fin D) ℂ :=
  finiteExpRoundedPowers (finiteExpScaledGenerator (finiteHermitianPart M) q steps) degree bits steps

/-- Original raw Hamiltonian entry access, exact symmetrization, actual finite
Taylor terms and actual dyadic floor rounds certify the full matrix target.
No premise gives the final exponential approximation error. -/
theorem finiteExpApprox_original_error [NeZero D]
    (M H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian)
    (q etaH etaE : ℝ) (degree bits steps : ℕ) (hetaH : 0 ≤ etaH) (hetaE : 0 < etaE)
    (hentry : ∀ i j, ‖M i j-H i j‖ ≤ etaH)
    (haccess : |q| * (D : ℝ)*etaH ≤ etaE/2)
    (hscale : 2*|q| * ‖finiteHermitianPart M‖ ≤ (2 : ℝ)^steps)
    (hdegree : (1/2 : ℝ)^degree ≤ finiteExpWorkUnit steps (min etaE 1))
    (hgrid : 2*(D : ℝ)/(2 : ℝ)^bits ≤ finiteExpWorkUnit steps (min etaE 1)) :
    ‖finiteExpApprox M q degree bits steps-HamiltonianEvolution H q‖ ≤ 21*etaE/32 := by
  have he0 : 0 ≤ min etaE 1 := le_min hetaE.le zero_le_one
  have he1 : min etaE 1 ≤ 1 := min_le_right _ _
  have hn := finiteExpRoundedPowers_error
    (finiteExpScaledGenerator (finiteHermitianPart M) q steps) degree bits steps (min etaE 1)
    he0 he1 (finiteExpScaledGenerator_skew _ (finiteHermitianPart_hermitian M) q steps)
    (finiteExpScaledGenerator_safe _ q steps hscale) hdegree hgrid
  rw [finiteExpScaledGenerator_target] at hn
  have hi := (finiteHermitianPart_evolution_error M H hH q etaH hetaH hentry).trans haccess
  have ht := (norm_sub_le_norm_sub_add_norm_sub (finiteExpApprox M q degree bits steps)
    (HamiltonianEvolution (finiteHermitianPart M) q) (HamiltonianEvolution H q)).trans
      (add_le_add hn hi)
  have he : min etaE 1 ≤ etaE := min_le_left _ _
  nlinarith

private theorem finiteExp_operator_entry (A : Matrix (Fin D) (Fin D) ℂ) (i j : Fin D) :
    ‖A i j‖ ≤ ‖A‖ := by
  have hk : ‖toEuclidean_fromVec (Ket j)‖ = 1 := by
    have hs : ‖toEuclidean_fromVec (Ket j)‖^2=1 := by
      rw [norm_toEuclidean_sq_eq_re_inner,(normalized_iff_inner_self _).mp (normalized_ket j)]
      rfl
    nlinarith [norm_nonneg (toEuclidean_fromVec (Ket j))]
  have hn := l2_norm_mulVec_fromVec_le A (Ket j)
  rw [hk,mul_one] at hn
  have hi := PiLp.norm_apply_le (toEuclidean_fromVec (A*ᵥKet j)) i
  have he : (A*ᵥQatlib.Foundations.PureStateMath.Ket j) i=A i j := by
    simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket,mul_ite]
  change ‖(A*ᵥKet j) i‖ ≤ ‖toEuclidean_fromVec (A*ᵥKet j)‖ at hi
  rw [he] at hi
  exact hi.trans hn

theorem finiteExpApprox_original_entries [NeZero D]
    (M H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian)
    (q etaH etaE : ℝ) (degree bits steps : ℕ) (hetaH : 0 ≤ etaH) (hetaE : 0 < etaE)
    (hentry : ∀ i j, ‖M i j-H i j‖ ≤ etaH)
    (haccess : |q| * (D : ℝ)*etaH ≤ etaE/2)
    (hscale : 2*|q| * ‖finiteHermitianPart M‖ ≤ (2 : ℝ)^steps)
    (hdegree : (1/2 : ℝ)^degree ≤ finiteExpWorkUnit steps (min etaE 1))
    (hgrid : 2*(D : ℝ)/(2 : ℝ)^bits ≤ finiteExpWorkUnit steps (min etaE 1)) :
    ∀ i j, ‖finiteExpApprox M q degree bits steps i j-HamiltonianEvolution H q i j‖ ≤ etaE := by
  have h := finiteExpApprox_original_error M H hH q etaH etaE degree bits steps
    hetaH hetaE hentry haccess hscale hdegree hgrid
  intro i j
  exact (finiteExp_operator_entry (finiteExpApprox M q degree bits steps-HamiltonianEvolution H q) i j).trans
    (h.trans (by linarith))

#print axioms finiteHermitianPart
#print axioms finiteHermitianPart_hermitian
#print axioms finiteHermitianPart_input_error
#print axioms finiteHermitianPart_evolution_error
#print axioms finiteExpTaylor
#print axioms finiteExpTaylor_error
#print axioms finite_square_error
#print axioms finiteExpQuantized
#print axioms finiteExpRound
#print axioms finiteExpRound_entry
#print axioms finiteExpRound_error
#print axioms finiteExpRoundedPowers
#print axioms finiteExpWorkUnit
#print axioms finiteExpAccumulatedBudget
#print axioms finiteExpRoundedPowers_accumulated_error
#print axioms finiteExpRoundedPowers_error
#print axioms finiteExpScaledGenerator
#print axioms finiteExpScaledGenerator_skew
#print axioms finiteExpScaledGenerator_norm
#print axioms finiteExpScaledGenerator_safe
#print axioms finiteExpScaledGenerator_safe_of_entries
#print axioms finiteExpScaledGenerator_target
#print axioms finiteExpApprox
#print axioms finiteExpApprox_original_error
#print axioms finiteExpApprox_original_entries
end TrotterLongRangeResearch
