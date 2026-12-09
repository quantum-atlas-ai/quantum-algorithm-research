module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgPositiveGap
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.KmsFamilyHilbert
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli

@[expose] public section

/-!
# Reconstruction of the full Gaussian frequency gradient

In dimensionless frequency the centers are βν/2.  The CKG source Gram matrix
is the positive Gaussian average of these translates.  Their Lebesgue masses
are identical, even for repeated centers.  A relative bound on the actual
Bochner integral outside a fixed window gives coercivity. No spectral width
enters the coefficient. Establishing the relative tail bound uniformly over
a local Hamiltonian class is an analytic input, not a conclusion here.
-/

open MeasureTheory Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def frequencyBump (x w : ℝ) : ℝ := Real.exp (-1 * (w-x)^2)
noncomputable def frequencyWeight (w : ℝ) : ℝ := Real.exp (-2*w^2)

private theorem frequencyBump_integrable (x : ℝ) : Integrable (frequencyBump x) := by
  exact (integrable_exp_neg_mul_sq (by norm_num : 0 < (1:ℝ))).comp_sub_right x

theorem integral_frequencyBump (x : ℝ) : ∫ w, frequencyBump x w = Real.sqrt Real.pi := by
  simpa [frequencyBump] using Qatlib.Concepts.GibbsSource.CkgBounds.integral_shifted_gaussian (μ := x) (a := 1)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def frequencyFrame (x : ι → ℝ) (B : ι → E) (w : ℝ) : E :=
  ∑ i, frequencyBump (x i) w • B i

theorem frequencyFrame_integrable (x : ι → ℝ) (B : ι → E) :
    Integrable (frequencyFrame x B) :=
  integrable_finsetSum _ (fun i _ => (frequencyBump_integrable _).smul_const (B i))

theorem frequencyFrame_continuous (x : ι → ℝ) (B : ι → E) :
    Continuous (frequencyFrame x B) := by
  unfold frequencyFrame frequencyBump
  fun_prop

variable [CompleteSpace E]

/-- Exact collective Fourier reconstruction: cancellation between centers is preserved. -/
theorem integral_frequencyFrame (x : ι → ℝ) (B : ι → E) :
    ∫ w, frequencyFrame x B w = Real.sqrt Real.pi • ∑ i, B i := by
  simp only [frequencyFrame, integral_finsetSum _ (fun i _ =>
    (frequencyBump_integrable (x i)).smul_const (B i)), integral_smul_const,
    integral_frequencyBump, Finset.smul_sum]

private theorem frequencyWeight_bump_pair (x y w : ℝ) :
    frequencyWeight w * frequencyBump x w * frequencyBump y w =
      Real.exp (-(3*x^2-2*x*y+3*y^2)/4) * Real.exp (-4*(w-(x+y)/4)^2) := by
  unfold frequencyWeight frequencyBump
  simp only [← Real.exp_add]
  congr 1
  ring

private theorem frequencyWeight_bump_pair_integrable (x y : ℝ) :
    Integrable (fun w => frequencyWeight w * frequencyBump x w * frequencyBump y w) := by
  simp_rw [frequencyWeight_bump_pair]
  exact ((integrable_exp_neg_mul_sq (by norm_num : 0 < (4:ℝ))).comp_sub_right _).const_mul _

/-- Exact normalization for the repository's source weight (not the twisted α weight). -/
theorem integral_frequencyWeight_bumps (β ν μ : ℝ) :
    ∫ w, frequencyWeight w * frequencyBump (β*ν/2) w * frequencyBump (β*μ/2) w =
      (Real.sqrt (Real.pi/4) / Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β ν μ := by
  simp_rw [frequencyWeight_bump_pair]
  rw [integral_const_mul, Qatlib.Concepts.GibbsSource.CkgBounds.integral_shifted_gaussian (a := 4)]
  unfold Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight
  rw [show -(3*(β*ν/2)^2-2*(β*ν/2)*(β*μ/2)+3*(β*μ/2)^2)/4 =
    -(β^2/16)*((ν-μ)^2+2*ν^2+2*μ^2) by ring]
  field_simp [Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.ne']

section Gram
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem frequencyFrame_gram_expand (x : ι → ℝ) (B : ι → F) (w : ℝ) :
    frequencyWeight w * ‖frequencyFrame x B w‖^2 =
      ∑ i, ∑ j, (frequencyWeight w * frequencyBump (x i) w * frequencyBump (x j) w) *
        inner ℝ (B i) (B j) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [frequencyFrame, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (B j) (B i)]
  ring

theorem integrable_frequencyFrame_energy (x : ι → ℝ) (B : ι → F) :
    Integrable (fun w => frequencyWeight w * ‖frequencyFrame x B w‖^2) := by
  simp_rw [frequencyFrame_gram_expand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (frequencyWeight_bump_pair_integrable _ _).mul_const _

theorem integral_frequencyFrame_energy (β : ℝ) (ν : ι → ℝ) (B : ι → F) :
    ∫ w, frequencyWeight w * ‖frequencyFrame (fun i => β*ν i/2) B w‖^2 =
      (Real.sqrt (Real.pi/4) / Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) *
        ∑ i, ∑ j, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (ν i) (ν j) * inner ℝ (B i) (B j) := by
  simp_rw [frequencyFrame_gram_expand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (frequencyWeight_bump_pair_integrable _ _).mul_const _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (frequencyWeight_bump_pair_integrable _ _).mul_const _),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_mul_const, integral_frequencyWeight_bumps]
  ring
end Gram

omit [CompleteSpace E] in
/-- Integral Cauchy--Schwarz on an actual Lebesgue frequency interval, proved by
integrating the nonnegative scalar variance around the mean norm. -/
private theorem frequency_window_cauchy (f : ℝ → E) (hf : Continuous f) {R : ℝ} (hR : 0 < R) :
    ‖∫ w in Set.Icc (-R) R, f w‖^2 ≤
      (2*R) * ∫ w in Set.Icc (-R) R, ‖f w‖^2 := by
  let S := Set.Icc (-R) R
  let M := ∫ w in S, ‖f w‖
  let a := M / (2*R)
  have hlen : volume.real S = 2*R := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have h1 : IntegrableOn (fun w => ‖f w‖) S := hf.norm.continuousOn.integrableOn_Icc
  have h2 : IntegrableOn (fun w => ‖f w‖^2) S :=
    (hf.norm.pow 2).continuousOn.integrableOn_Icc
  have hc : IntegrableOn (fun _ : ℝ => a^2) S :=
    continuous_const.continuousOn.integrableOn_Icc
  have hv := integral_nonneg (f := fun w : ℝ => (‖f w‖-a)^2) (μ := volume.restrict S) (fun w : ℝ => sq_nonneg (‖f w‖-a))
  simp_rw [show ∀ u : ℝ, (u-a)^2 = u^2 - (2*a)*u + a^2 by intro u; ring] at hv
  have hu : IntegrableOn (fun w => ‖f w‖^2 - (2*a)*‖f w‖) S := h2.sub (h1.const_mul (2*a))
  rw [integral_add hu hc, integral_sub h2 (h1.const_mul (2*a)),
    integral_const_mul, setIntegral_const, smul_eq_mul, hlen] at hv
  have hma : (2*R)*a = M := by dsimp [a]; field_simp
  have ht : ‖∫ w in S, f w‖ ≤ M := norm_integral_le_integral_norm _
  have hs : ‖∫ w in S, f w‖^2 ≤ M^2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  change 0 ≤ _ - (2*a)*M + 2*R*a^2 at hv
  calc
    _ ≤ M^2 := hs
    _ ≤ _ := by
      nlinarith [mul_nonneg (show 0 ≤ 2*R by linarith) hv, congrArg (fun t : ℝ => t^2) hma,
        congrArg (fun t : ℝ => t*M) hma]

/-- One integrable frequency envelope determines a common window before any
chain, observable or Bohr family is chosen. -/
theorem exists_frequencyWindow_of_integrableEnvelope {q : ℝ → ℝ} (hq : Integrable q) :
    ∃ R : ℝ, 0 < R ∧ (∫ w in (Set.Icc (-R) R)ᶜ, q w) ≤ Real.sqrt Real.pi / 2 := by
  let S : ℝ → Set ℝ := fun R => (Set.Icc (-R) R)ᶜ
  have ha : Antitone S := fun i j hij => Set.compl_subset_compl.mpr
    (Set.Icc_subset_Icc (neg_le_neg hij) hij)
  have he : (⋂ R, S R) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have h := (Set.mem_iInter.mp hw) |w|
    exact h ⟨neg_abs_le w, le_abs_self w⟩
  have ht := tendsto_setIntegral_of_antitone (fun R => measurableSet_Icc.compl) ha
    (show ∃ R, IntegrableOn q (S R) from ⟨0, hq.integrableOn⟩)
  rw [he, setIntegral_empty] at ht
  have hh := ht.eventually_lt_const (show 0 < Real.sqrt Real.pi / 2 by positivity)
  obtain ⟨R, h1, h2⟩ := (hh.and (Filter.eventually_gt_atTop (0:ℝ))).exists
  exact ⟨R, h2, h1.le⟩

omit [CompleteSpace E] in
/-- Passing from a pointwise relative estimate to the actual collective vector
tail loses no volume or number-of-proposals factor. -/
theorem frequencyFrame_tail_of_envelope (x : ι → ℝ) (B : ι → E) {q : ℝ → ℝ}
    (hq : Integrable q) {R : ℝ}
    (hsmall : (∫ w in (Set.Icc (-R) R)ᶜ, q w) ≤ Real.sqrt Real.pi / 2)
    (hrel : ∀ w ∈ (Set.Icc (-R) R)ᶜ,
      ‖frequencyFrame x B w‖ ≤ q w * ‖∑ i, B i‖) :
    ‖∫ w in (Set.Icc (-R) R)ᶜ, frequencyFrame x B w‖ ≤ Real.sqrt Real.pi / 2 * ‖∑ i, B i‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_mono_on (frequencyFrame_integrable x B).norm.integrableOn
    (hq.mul_const _).integrableOn measurableSet_Icc.compl hrel).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)

section Window
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A half-mass bound on the collective vector tail gives a lower bound on
the positive Gaussian frame energy, with no dependence on the number of centers. -/
theorem gaussian_frequencyWindow_coercivity (x : ι → ℝ) (B : ι → F) {R : ℝ}
    (hR : 0 < R)
    (htail : ‖∫ w in (Set.Icc (-R) R)ᶜ, frequencyFrame x B w‖ ≤
      Real.sqrt Real.pi / 2 * ‖∑ i, B i‖) :
    (Real.pi * frequencyWeight R / (8*R)) * ‖∑ i, B i‖^2 ≤
      ∫ w, frequencyWeight w * ‖frequencyFrame x B w‖^2 := by
  let S := Set.Icc (-R) R
  let Fw := frequencyFrame x B
  have hi := frequencyFrame_integrable x B
  have he := integrable_frequencyFrame_energy x B
  have hrec := integral_add_compl (s := S) measurableSet_Icc hi
  rw [integral_frequencyFrame] at hrec
  have hn := norm_add_le (∫ w in S, Fw w) (∫ w in Sᶜ, Fw w)
  change _ + _ = _ at hrec
  change (∫ w in S, Fw w) + (∫ w in Sᶜ, Fw w) = _ at hrec
  rw [hrec, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
  change ‖∫ w in Sᶜ, Fw w‖ ≤ _ at htail
  have habs : Real.sqrt Real.pi / 2 * ‖∑ i, B i‖ ≤ ‖∫ w in S, Fw w‖ := by linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ Real.sqrt Real.pi / 2 * ‖∑ i, B i‖ by positivity) habs 2
  have hcs := frequency_window_cauchy Fw (frequencyFrame_continuous x B) hR
  change ‖∫ w in S, Fw w‖^2 ≤ (2*R)*∫ w in S, ‖Fw w‖^2 at hcs
  have hl : IntegrableOn (fun w => ‖Fw w‖^2) S :=
    ((frequencyFrame_continuous x B).norm.pow 2).continuousOn.integrableOn_Icc
  have hw0 : 0 ≤ frequencyWeight R := (Real.exp_pos _).le
  have hwin : frequencyWeight R * (∫ w in S, ‖Fw w‖^2) ≤
      ∫ w, frequencyWeight w * ‖Fw w‖^2 := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (hl.const_mul _) he.integrableOn measurableSet_Icc ?_).trans
      (setIntegral_le_integral he (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
    intro w hw
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    change -R ≤ w ∧ w ≤ R at hw
    nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (show 0 ≤ R+w by linarith [hw.1])]
  have hlower : Real.pi * ‖∑ i, B i‖^2 ≤ 8*R*(∫ w in S, ‖Fw w‖^2) := by
    rw [mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le] at hsq
    linarith
  have hz := mul_le_mul_of_nonneg_left hlower hw0
  have hq := mul_le_mul_of_nonneg_left hwin (show 0 ≤ 8*R by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [show (Real.pi * frequencyWeight R) * ‖∑ i, B i‖^2 ≤
    (∫ w, frequencyWeight w * ‖Fw w‖^2) * (8*R) by
      calc
        _ = frequencyWeight R * (Real.pi * ‖∑ i, B i‖^2) := by ring
        _ ≤ _ := hz
        _ = (8*R)*(frequencyWeight R * ∫ w in S, ‖Fw w‖^2) := by ring
        _ ≤ _ := hq
        _ = _ := by ring]
end Window

section Physical
variable {D : ℕ} {P : Type*} [Fintype P]

/-- Flattening uses the direct Hilbert sum over every proposal and matrix entry. -/
noncomputable def frequencyHSVector (A : P → Operator D) :
    EuclideanSpace ℂ (P × (Fin D × Fin D)) := WithLp.toLp 2 (fun i => A i.1 i.2.1 i.2.2)

private theorem frequencyHSVector_inner (A B : P → Operator D) :
    inner ℝ (frequencyHSVector A) (frequencyHSVector B) =
    ∑ p, (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (A p) (B p)).re := by
  simp only [PiLp.inner_apply, frequencyHSVector,
    Fintype.sum_prod_type, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_eq_re_inner ℂ]
  simp [RCLike.inner_apply, mul_comm]

omit [Fintype P] in
/-- On a sandwiched input this is exactly the full KMS commutator vector,
so physical locality estimates can be used without a dimension comparison. -/
theorem frequencyHSVector_thermal_factors {ρ : Operator D} (hρ : ρ.PosDef)
    (A : P → Operator D) (Y : Operator D) :
    frequencyHSVector (fun p => parentFactor ρ (A p) (thermalSandwich ρ Y)) =
      kmsCommutatorVector ρ A Y := by
  ext ⟨p,j,k⟩
  simp [frequencyHSVector, parentFactor_thermalSandwich hρ, kmsCommutatorVector, kmsFamilyVector]

noncomputable def physicalBohrGradient (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) (i : Fin D × Fin D) :
    EuclideanSpace ℂ (P × (Fin D × Fin D)) :=
  frequencyHSVector (fun p => parentFactor (hermGibbs H hH β) (hermPhysicalBohrFamily H hH (A p) i) X)

omit [Fintype P] in
theorem sum_physicalBohrGradient (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : P → Operator D) (X : Operator D) :
    ∑ i, physicalBohrGradient H hH β A X i =
      frequencyHSVector (fun p => parentFactor (hermGibbs H hH β) (A p) X) := by
  classical
  ext ⟨p,j,k⟩
  change (WithLp.ofLp (∑ i, physicalBohrGradient H hH β A X i)) (p,j,k) = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hh := congrArg (fun T : Operator D => T j k)
    (Qatlib.Concepts.GibbsSource.FormAlgebra.parentFactor_sum (hermGibbs H hH β) (hermPhysicalBohrFamily H hH (A p)) X)
  rw [sum_hermPhysicalBohrFamily] at hh
  simpa [Matrix.sum_apply, physicalBohrGradient, frequencyHSVector] using! hh.symm

/-- Lebesgue Gaussian frame formula for the actual complete plain parent, including
its factor 1/2.  Both sides use the complete complex HS observable space. -/
theorem integral_physicalBohrGradient_energy (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (X : Operator D) :
    ∫ w, frequencyWeight w * ‖frequencyFrame
      (fun i => β * hermPhysicalBohrFrequencies H hH i / 2) (physicalBohrGradient H hH β A X) w‖^2 =
      (2 * Real.sqrt (Real.pi/4) / Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) * physicalCkgPlainEnergy H hH β A X := by
  classical
  rw [integral_frequencyFrame_energy]
  simp only [physicalBohrGradient, frequencyHSVector_inner, Finset.mul_sum,
    physicalCkgPlainEnergy, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm, Qatlib.Concepts.GibbsSource.CkgBounds.wplainForm_re]
  -- Reorder the two Bohr indices and the independent proposal sum.
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Dimensionless window constant, including the physical parent normalization. -/
noncomputable def ckgFrequencyWindowRate (R : ℝ) : ℝ :=
  (Real.pi * frequencyWeight R / (8*R)) / (2*Real.sqrt (Real.pi/4)/Qatlib.Concepts.GibbsSource.CkgBounds.ckgC)

theorem ckgFrequencyWindowRate_pos {R : ℝ} (hR : 0 < R) : 0 < ckgFrequencyWindowRate R := by
  unfold ckgFrequencyWindowRate frequencyWeight
  have hc := Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos
  positivity

/-- The sole cutoff assumption is on a Bochner integral of the actual family
of matrix-unit Bohr factors, not on an unknown plain form or on spectral gaps. -/
theorem physicalCkgPlainEnergy_ge_frequencyWindow (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : P → Operator D) (X : Operator D) {R : ℝ} (hR : 0 < R)
    (htail : ‖∫ w in (Set.Icc (-R) R)ᶜ, frequencyFrame
        (fun i => β * hermPhysicalBohrFrequencies H hH i / 2) (physicalBohrGradient H hH β A X) w‖ ≤
      Real.sqrt Real.pi / 2 * ‖frequencyHSVector (fun p => parentFactor (hermGibbs H hH β) (A p) X)‖) :
    ckgFrequencyWindowRate R *
      ‖frequencyHSVector (fun p => parentFactor (hermGibbs H hH β) (A p) X)‖^2 ≤
      physicalCkgPlainEnergy H hH β A X := by
  have h := gaussian_frequencyWindow_coercivity
    (fun i => β * hermPhysicalBohrFrequencies H hH i / 2) (physicalBohrGradient H hH β A X)
    hR (by rwa [sum_physicalBohrGradient])
  rw [integral_physicalBohrGradient_energy, sum_physicalBohrGradient] at h
  have hpos : 0 < 2 * Real.sqrt (Real.pi / 4) / Qatlib.Concepts.GibbsSource.CkgBounds.ckgC :=
    div_pos (by positivity) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos
  rw [ckgFrequencyWindowRate, div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm (physicalCkgPlainEnergy H hH β A X)]
  exact h

/-- A bare-gradient Poincaré input and the actual relative Gaussian tail
give a lower bound on the *least positive eigenvalue* of the unprojected
normalized local-Pauli plain CKG parent. -/
theorem physicalLocalPauliCkgPlainPositiveGap_ge_frequencyWindow {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) (r : ℝ)
    (hbare : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (fun X => ‖frequencyHSVector (fun p =>
      parentFactor (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) X)‖^2)
      (CFC.sqrt (hermGibbs H hH β)) r)
    (htail : ∀ X, ‖∫ w in (Set.Icc (-R) R)ᶜ, frequencyFrame
        (fun i => β * hermPhysicalBohrFrequencies H hH i / 2)
        (physicalBohrGradient H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) w‖ ≤
      Real.sqrt Real.pi / 2 * ‖frequencyHSVector (fun p =>
        parentFactor (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) X)‖) :
    ckgFrequencyWindowRate R * r ≤ physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  apply physicalLocalPauliCkgPlainPositiveGap_ge_formGap hn H hH hβ
  intro X
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hbare X) (ckgFrequencyWindowRate_pos hR).le).trans
    (physicalCkgPlainEnergy_ge_frequencyWindow H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X hR (htail X))

/-- The width and comparison factor are chosen from one L¹ envelope *before*
the physical chain length, Hamiltonian, inverse temperature and bare rate.
For normalized proposals, a bare rate κ/n therefore gives a plain rate cκ/n.
The theorem does not itself prove the required locality estimate. -/
theorem exists_uniform_plainPositiveGap_factor_of_envelope {q : ℝ → ℝ} (hq : Integrable q) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ}, 0 < n →
      ∀ (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
        {β : ℝ}, 0 < β → ∀ (r : ℝ),
      Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (fun X => ‖frequencyHSVector (fun p =>
        parentFactor (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) X)‖^2)
        (CFC.sqrt (hermGibbs H hH β)) r →
      (∀ X w, ‖frequencyFrame (fun i => β * hermPhysicalBohrFrequencies H hH i / 2)
          (physicalBohrGradient H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) w‖ ≤
        q w * ‖frequencyHSVector (fun p =>
          parentFactor (hermGibbs H hH β) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) X)‖) →
      c*r ≤ physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  obtain ⟨R, hR, hsmall⟩ := exists_frequencyWindow_of_integrableEnvelope hq
  refine ⟨ckgFrequencyWindowRate R, ckgFrequencyWindowRate_pos hR, ?_⟩
  intro n hn H hH β hβ r hbare hrel
  apply physicalLocalPauliCkgPlainPositiveGap_ge_frequencyWindow hn H hH hβ hR r hbare
  intro X
  rw [← sum_physicalBohrGradient H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X]
  apply frequencyFrame_tail_of_envelope _ _ hq hsmall
  intro w _
  rw [sum_physicalBohrGradient]
  exact hrel X w

/-- A signed continuous frequency window bounded by one on the integration
interval. The recovered vector includes all original sources and matrix
entries. The physical energy on the right is the original plain parent. -/
theorem physicalCkgPlainEnergy_controls_weightedWindow
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D)
    (X : Operator D) {R : ℝ} (hR : 0 < R) (b : ℝ → ℝ) (hb : Continuous b)
    (hb1 : ∀ t ∈ Set.Icc (-R) R, |b t| ≤ 1) :
    frequencyWeight R * ‖∫ t in Set.Icc (-R) R, b t • frequencyFrame
      (fun i => β * hermPhysicalBohrFrequencies H hH i / 2)
      (physicalBohrGradient H hH β A X) t‖^2 ≤
      (2*R) * (2 * Real.sqrt (Real.pi/4) / Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) * physicalCkgPlainEnergy H hH β A X := by
  let F := frequencyFrame (fun i => β * hermPhysicalBohrFrequencies H hH i / 2)
    (physicalBohrGradient H hH β A X)
  let S := Set.Icc (-R) R
  have hF : Continuous F := frequencyFrame_continuous _ _
  have hG : Continuous (fun t => b t • F t) := hb.smul hF
  have hW : 0 ≤ frequencyWeight R := (Real.exp_pos _).le
  have hE : Integrable (fun t => frequencyWeight t * ‖F t‖^2) :=
    integrable_frequencyFrame_energy _ _
  have hpoint (t : ℝ) (ht : t ∈ S) :
      frequencyWeight R * ‖b t • F t‖^2 ≤ frequencyWeight t * ‖F t‖^2 := by
    have hm := mul_le_mul_of_nonneg_right (hb1 t ht) (norm_nonneg (F t))
    have hnorm : ‖b t • F t‖ ≤ ‖F t‖ := by simpa [norm_smul, Real.norm_eq_abs] using hm
    have hwt : frequencyWeight R ≤ frequencyWeight t := by
      apply Real.exp_le_exp.mpr
      change -R ≤ t ∧ t ≤ R at ht
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ R+t by linarith [ht.1])]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hW).trans
      (mul_le_mul_of_nonneg_right hwt (sq_nonneg _))
  have hi : IntegrableOn (fun t => ‖b t • F t‖^2) S := (hG.norm.pow 2).continuousOn.integrableOn_Icc
  have hwin := (setIntegral_mono_on (hi.const_mul (frequencyWeight R)) hE.integrableOn
    measurableSet_Icc hpoint).trans (setIntegral_le_integral hE (ae_of_all _ fun t =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  rw [integral_const_mul] at hwin
  have hx := frequency_window_cauchy _ hG hR
  change ‖∫ t in S, b t • F t‖^2 ≤ (2*R) * ∫ t in S, ‖b t • F t‖^2 at hx
  have hfinal := mul_le_mul_of_nonneg_left hwin (show 0 ≤ 2*R by linarith)
  have heq := integral_physicalBohrGradient_energy H hH β A X
  change (∫ t, frequencyWeight t * ‖F t‖^2) = _ at heq
  rw [heq] at hfinal
  change frequencyWeight R * ‖∫ t in S, b t • F t‖^2 ≤ _
  calc
    _ ≤ frequencyWeight R * ((2*R) * ∫ t in S, ‖b t • F t‖^2) := mul_le_mul_of_nonneg_left hx hW
    _ = (2*R) * (frequencyWeight R * ∫ t in S, ‖b t • F t‖^2) := by ring
    _ ≤ _ := hfinal.trans_eq (by ring)

/-- A lower bound for the recovered physical gradient controls the actual
smallest positive eigenvalue via the window. The coefficient includes the
interval length, Gaussian density and original CKG mass. -/
theorem physicalLocalPauliCkgPlainPositiveGap_ge_weightedWindow {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β R : ℝ}
    (hβ : 0 < β) (hR : 0 < R) (b : ℝ → ℝ) (hb : Continuous b)
    (hb1 : ∀ t ∈ Set.Icc (-R) R, |b t| ≤ 1) (r : ℝ)
    (hrec : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (fun X => ‖∫ t in Set.Icc (-R) R, b t • frequencyFrame
      (fun i => β * hermPhysicalBohrFrequencies H hH i / 2)
      (physicalBohrGradient H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) t‖^2)
      (CFC.sqrt (hermGibbs H hH β)) r) :
    (frequencyWeight R / ((2*R) * (2 * Real.sqrt (Real.pi/4) / Qatlib.Concepts.GibbsSource.CkgBounds.ckgC))) * r ≤
      physicalLocalPauliCkgPlainPositiveGap n H hH β := by
  apply physicalLocalPauliCkgPlainPositiveGap_ge_formGap hn H hH hβ
  intro X
  have hA := physicalCkgPlainEnergy_controls_weightedWindow H hH β
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X hR b hb hb1
  have hB := mul_le_mul_of_nonneg_left (hrec X) (show 0 ≤ frequencyWeight R from (Real.exp_pos _).le)
  have h := hB.trans hA
  have hd : 0 < (2*R) * (2 * Real.sqrt (Real.pi/4) / Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) := by positivity [Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hd]
  linarith only [h]

end Physical
end QuantumAlgorithmResearch.GibbsParentHamiltonian
