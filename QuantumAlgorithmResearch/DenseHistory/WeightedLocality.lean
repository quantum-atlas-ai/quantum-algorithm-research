import QuantumAlgorithmResearch.DenseHistory.CommutatorDynamics
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.TrotterFormula.LieStrang

/-! A finite, static commutation certificate implies dynamical commutator locality.
Coefficient signs are charged through absolute values. The outer finite Pi norm
is only an auxiliary maximum over labels; every physical matrix uses L2Operator. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Matrix Set
open scoped Matrix.Norms.L2Operator Interval BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

variable (L : Type*) (I : Type) [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]

/-- Only actual matrix terms, coefficients and static commuting relations are supplied. -/
structure CommutationFamily where
  term : L → Matrix I I ℂ
  coefficient : L → ℝ
  neighbors : L → Finset L
  hermitian : ∀ i, (term i).IsHermitian
  norm_le_one : ∀ i, ‖term i‖ ≤ 1
  commutes_off : ∀ i j, j ∉ neighbors i → Commute (term i) (term j)

variable {L I}

namespace CommutationFamily

variable (f : CommutationFamily L I)

def hamiltonian : Matrix I I ℂ := ∑ j, f.coefficient j • f.term j

def nearHamiltonian (i : L) : Matrix I I ℂ := ∑ j ∈ f.neighbors i, f.coefficient j • f.term j

def outsideHamiltonian (i : L) : Matrix I I ℂ := f.hamiltonian-f.nearHamiltonian i

omit [DecidableEq L] in
theorem hamiltonian_hermitian : f.hamiltonian.IsHermitian := by
  unfold hamiltonian Matrix.IsHermitian
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    star_trivial, Matrix.IsHermitian.eq (f.hermitian _)]

omit [Fintype L] [DecidableEq L] in
theorem nearHamiltonian_hermitian (i : L) : (f.nearHamiltonian i).IsHermitian := by
  unfold nearHamiltonian Matrix.IsHermitian
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    star_trivial, Matrix.IsHermitian.eq (f.hermitian _)]

omit [DecidableEq L] in
theorem outsideHamiltonian_hermitian (i : L) : (f.outsideHamiltonian i).IsHermitian :=
  f.hamiltonian_hermitian.sub (f.nearHamiltonian_hermitian i)

theorem outsideHamiltonian_commutes (i : L) : Commute (f.outsideHamiltonian i) (f.term i) := by
  have heq : f.outsideHamiltonian i = ∑ j ∈ (Finset.univ \ f.neighbors i), f.coefficient j • f.term j := by
    unfold outsideHamiltonian hamiltonian nearHamiltonian
    exact (Finset.sum_sdiff_eq_sub (Finset.subset_univ (f.neighbors i))).symm
  rw [heq]
  exact Commute.sum_left _ _ _ (fun j hj =>
    (f.commutes_off i j (Finset.mem_sdiff.mp hj).2).symm.smul_left (f.coefficient j))

def dynamics : Dynamics (Matrix I I ℂ) := hamiltonianDynamics f.hamiltonian f.hamiltonian_hermitian

def outsideDynamics (i : L) : Dynamics (Matrix I I ℂ) :=
  hamiltonianDynamics (f.outsideHamiltonian i) (f.outsideHamiltonian_hermitian i)

omit [DecidableEq L] in
theorem dynamics_commutator (A B : Matrix I I ℂ) (t : ℝ) :
    f.dynamics.flow t (pfComm A B) = pfComm (f.dynamics.flow t A) (f.dynamics.flow t B) :=
  hamiltonian_flow_commutator _ _ A B t

theorem outsideDynamics_commutator (i : L) (A B : Matrix I I ℂ) (t : ℝ) :
    (f.outsideDynamics i).flow t (pfComm A B) =
      pfComm ((f.outsideDynamics i).flow t A) ((f.outsideDynamics i).flow t B) :=
  hamiltonian_flow_commutator _ _ A B t

theorem outsideDynamics_fixed (i : L) (t : ℝ) :
    (f.outsideDynamics i).flow t (f.term i) = f.term i :=
  hamiltonian_flow_fixed _ _ _ (f.outsideHamiltonian_commutes i) t

/-- Each commutator is transported to its own interaction picture. -/
def frame (B : Matrix I I ℂ) (t : ℝ) (i : L) : Matrix I I ℂ :=
  pfComm (f.term i) ((f.outsideDynamics i).flow t (f.dynamics.flow (-t) B))

def frameDerivative (B : Matrix I I ℂ) (t : ℝ) (i : L) : Matrix I I ℂ :=
  pfComm (f.term i) ((f.outsideDynamics i).flow t
    (pfComm (Complex.I • f.outsideHamiltonian i-Complex.I • f.hamiltonian)
      (f.dynamics.flow (-t) B)))

theorem frame_hasDerivAt (B : Matrix I I ℂ) (t : ℝ) (i : L) :
    HasDerivAt (fun s => f.frame B s i) (f.frameDerivative B t i) t := by
  have h := relative_conjugation_hasDerivAt (Complex.I • f.hamiltonian)
    (Complex.I • f.outsideHamiltonian i) B t
  exact (h.const_mul (f.term i)).sub (h.mul_const (f.term i))

theorem frame_zero (B : Matrix I I ℂ) (i : L) : f.frame B 0 i = pfComm (f.term i) B := by
  simp [frame]

/-- Equality uses both time directions, not only forward contraction. -/
theorem frame_norm (B : Matrix I I ℂ) (t : ℝ) (i : L) :
    ‖f.frame B t i‖ = ‖pfComm (f.dynamics.flow t (f.term i)) B‖ := by
  have hid : f.frame B t i = (f.outsideDynamics i).flow t (f.dynamics.flow (-t)
      (pfComm (f.dynamics.flow t (f.term i)) B)) := by
    rw [f.dynamics_commutator, ← f.dynamics.flow_add, neg_add_cancel, f.dynamics.flow_zero,
      f.outsideDynamics_commutator, f.outsideDynamics_fixed]
    rfl
  rw [hid, Dynamics.flow_norm, Dynamics.flow_norm]

theorem frameDerivative_norm (B : Matrix I I ℂ) (t : ℝ) (i : L) :
    ‖f.frameDerivative B t i‖ ≤
      2*∑ j ∈ f.neighbors i, |f.coefficient j| *‖f.frame B t j‖ := by
  have heq : Complex.I • f.outsideHamiltonian i-Complex.I • f.hamiltonian =
      (-Complex.I) • f.nearHamiltonian i := by
    unfold outsideHamiltonian
    module
  have hcomm (C : Matrix I I ℂ) :
      ‖pfComm ((-Complex.I) • f.nearHamiltonian i) C‖ = ‖pfComm (f.nearHamiltonian i) C‖ := by
    have h : pfComm ((-Complex.I) • f.nearHamiltonian i) C =
        (-Complex.I) • pfComm (f.nearHamiltonian i) C := by
      simp only [pfComm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [h, norm_smul]
    simp
  have hrot : ‖pfComm (f.nearHamiltonian i) (f.dynamics.flow (-t) B)‖ =
      ‖pfComm (f.dynamics.flow t (f.nearHamiltonian i)) B‖ := by
    have h := f.dynamics.flow_norm t (pfComm (f.nearHamiltonian i) (f.dynamics.flow (-t) B))
    rw [f.dynamics_commutator, ← f.dynamics.flow_add, add_neg_cancel, f.dynamics.flow_zero] at h
    exact h.symm
  have hsum : pfComm (f.dynamics.flow t (f.nearHamiltonian i)) B =
      ∑ j ∈ f.neighbors i, f.coefficient j • pfComm (f.dynamics.flow t (f.term j)) B := by
    simp only [nearHamiltonian, map_sum, map_smul, pfComm, Finset.sum_mul, Finset.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, Finset.sum_sub_distrib]
  calc
    _ ≤ 2*‖f.term i‖*‖(f.outsideDynamics i).flow t
      (pfComm (Complex.I • f.outsideHamiltonian i-Complex.I • f.hamiltonian)
        (f.dynamics.flow (-t) B))‖ := commutator_norm _ _
    _ ≤ 2*1*‖pfComm (Complex.I • f.outsideHamiltonian i-Complex.I • f.hamiltonian)
        (f.dynamics.flow (-t) B)‖ := by
      gcongr
      · exact f.norm_le_one i
      · exact (f.outsideDynamics i).norm_le _ _
    _ = 2*‖pfComm (f.dynamics.flow t (f.nearHamiltonian i)) B‖ := by rw [heq, hcomm, hrot]; ring
    _ ≤ 2*∑ j ∈ f.neighbors i, ‖f.coefficient j • pfComm (f.dynamics.flow t (f.term j)) B‖ := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ = _ := by simp only [norm_smul, Real.norm_eq_abs, frame_norm]

/-- The auxiliary maximum uses strictly positive static weights. -/
def weightedFrame (w : L → ℝ) (B : Matrix I I ℂ) (t : ℝ) : L → Matrix I I ℂ :=
  fun i => w i • f.frame B t i

def weightedFrameDerivative (w : L → ℝ) (B : Matrix I I ℂ) (t : ℝ) : L → Matrix I I ℂ :=
  fun i => w i • f.frameDerivative B t i

theorem weightedFrame_hasDerivAt (w : L → ℝ) (B : Matrix I I ℂ) (t : ℝ) :
    HasDerivAt (f.weightedFrame w B) (f.weightedFrameDerivative w B t) t := by
  exact hasDerivAt_pi.mpr (fun i => (f.frame_hasDerivAt B t i).const_smul (w i))

theorem frame_le_weighted (w : L → ℝ) (hw : ∀ i, 0 < w i)
    (B : Matrix I I ℂ) (t : ℝ) (i : L) :
    ‖f.frame B t i‖ ≤ ‖f.weightedFrame w B t‖ / w i := by
  apply (le_div_iff₀ (hw i)).mpr
  have h := norm_le_pi_norm (f.weightedFrame w B t) i
  simpa only [weightedFrame, norm_smul, Real.norm_eq_abs, abs_of_pos (hw i), mul_comm] using h

theorem weightedFrameDerivative_norm (w : L → ℝ) (hw : ∀ i, 0 < w i)
    (B : Matrix I I ℂ) (v : ℝ) (hv : 0 ≤ v)
    (hrow : ∀ i, 2*∑ j ∈ f.neighbors i, |f.coefficient j| * (w i / w j) ≤ v)
    (t : ℝ) :
    ‖f.weightedFrameDerivative w B t‖ ≤ v * ‖f.weightedFrame w B t‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hv (norm_nonneg _))).mpr
  intro i
  change ‖w i • f.frameDerivative B t i‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw i)]
  calc
    _ ≤ w i * (2*∑ j ∈ f.neighbors i, |f.coefficient j| * ‖f.frame B t j‖) :=
      mul_le_mul_of_nonneg_left (f.frameDerivative_norm B t i) (hw i).le
    _ ≤ w i * (2*∑ j ∈ f.neighbors i,
        |f.coefficient j| * (‖f.weightedFrame w B t‖ / w j)) := by
      apply mul_le_mul_of_nonneg_left _ (hw i).le
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (f.frame_le_weighted w hw B t j) (abs_nonneg _)
    _ = (2*∑ j ∈ f.neighbors i, |f.coefficient j| * (w i / w j)) *
        ‖f.weightedFrame w B t‖ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg _)

/-- Static commutation, a weighted row bound and initial boundary commutators
imply the actual dynamical bound for every signed time. -/
theorem commutator_bound (w : L → ℝ) (hw : ∀ i, 0 < w i)
    (B : Matrix I I ℂ) (c v : ℝ) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hrow : ∀ i, 2*∑ j ∈ f.neighbors i, |f.coefficient j| * (w i / w j) ≤ v)
    (hinit : ∀ i, w i * ‖pfComm (f.term i) B‖ ≤ c) (t : ℝ) (i : L) :
    ‖pfComm (f.dynamics.flow t (f.term i)) B‖ ≤ (c / w i) * Real.exp (v*|t|) := by
  have h0 : ‖f.weightedFrame w B 0‖ ≤ c := by
    apply (pi_norm_le_iff_of_nonneg hc).mpr
    intro j
    simpa only [weightedFrame, norm_smul, Real.norm_eq_abs, abs_of_pos (hw j),
      frame_zero] using hinit j
  have hg := norm_growth_abs (f.weightedFrame w B) (f.weightedFrameDerivative w B) c v
    (f.weightedFrame_hasDerivAt w B) h0 (f.weightedFrameDerivative_norm w hw B v hv hrow) t
  calc
    _ = ‖f.frame B t i‖ := (f.frame_norm B t i).symm
    _ ≤ ‖f.weightedFrame w B t‖ / w i := f.frame_le_weighted w hw B t i
    _ ≤ (c*Real.exp (v*|t|)) / w i := div_le_div_of_nonneg_right hg (hw i).le
    _ = _ := by ring

end CommutationFamily

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
