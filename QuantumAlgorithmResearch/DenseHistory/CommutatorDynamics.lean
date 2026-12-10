import QuantumAlgorithmResearch.DenseHistory.FilteredHamiltonian
import Mathlib.Analysis.ODE.Gronwall
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.LieStrang

/-! Actual interaction-picture derivatives and commutator propagation.
All physical matrices use the Euclidean operator norm. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory Matrix Set
open scoped Matrix.Norms.L2Operator Interval BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

namespace Dynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Contraction in both time directions makes the supplied group exactly isometric. -/
theorem flow_norm (a : Dynamics E) (t : ℝ) (x : E) : ‖a.flow t x‖ = ‖x‖ := by
  apply le_antisymm (a.norm_le t x)
  have h := a.norm_le (-t) (a.flow t x)
  rw [← a.flow_add, neg_add_cancel, a.flow_zero] at h
  exact h

end Dynamics

private theorem norm_growth_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ → E) (c v : ℝ) (hd : ∀ t, HasDerivAt f (f' t) t)
    (h0 : ‖f 0‖ ≤ c) (hb : ∀ t, ‖f' t‖ ≤ v*‖f t‖) (t : ℝ) (ht : 0 ≤ t) :
    ‖f t‖ ≤ c*Real.exp (v*t) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun s => (hd s).continuousAt)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (a := (0 : ℝ)) (b := t)
    (δ := c) (K := v) (ε := 0) hc.continuousOn (fun s _ => (hd s).hasDerivWithinAt)
    h0 (fun s _ => by simpa only [add_zero] using hb s) t ⟨ht, le_refl t⟩
  simpa only [gronwallBound_ε0, sub_zero] using h

/-- Signed-time norm growth, without assuming the trajectory norm is an even function. -/
theorem norm_growth_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f f' : ℝ → E) (c v : ℝ) (hd : ∀ t, HasDerivAt f (f' t) t)
    (h0 : ‖f 0‖ ≤ c) (hb : ∀ t, ‖f' t‖ ≤ v*‖f t‖) (t : ℝ) :
    ‖f t‖ ≤ c*Real.exp (v*|t|) := by
  rcases le_total 0 t with ht | ht
  · simpa only [abs_of_nonneg ht] using norm_growth_nonneg f f' c v hd h0 hb t ht
  · have hg (s : ℝ) : HasDerivAt (fun u => f (-u)) (-(f' (-s))) s := by
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hd (-s)).scomp s (hasDerivAt_id s).neg
    have h := norm_growth_nonneg (fun u => f (-u)) (fun u => -(f' (-u))) c v hg
      (by simpa only [neg_zero] using h0) (fun s => by simpa only [norm_neg] using hb (-s))
      (-t) (neg_nonneg.mpr ht)
    simpa only [neg_neg, abs_of_nonpos ht] using h

variable {I : Type} [Fintype I] [DecidableEq I]

theorem commutator_norm (A B : Matrix I I ℂ) : ‖pfComm A B‖ ≤ 2*‖A‖*‖B‖ := by
  calc
    _ ≤ ‖A*B‖+‖B*A‖ := norm_sub_le _ _
    _ ≤ ‖A‖*‖B‖+‖B‖*‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

private theorem exp_inverse (X : Matrix I I ℂ) (t : ℝ) :
    NormedSpace.exp (t • X)*NormedSpace.exp ((-t) • X) = 1 := by
  calc
    _ = NormedSpace.exp (t • X+(-t) • X) :=
      (Matrix.exp_add_of_commute (t • X) ((-t) • X)
        ((Commute.refl X).smul_left t |>.smul_right (-t))).symm
    _ = 1 := by rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

theorem conjugation_mul (X A B : Matrix I I ℂ) (t : ℝ) :
    pfConjExp X (A*B) t = pfConjExp X A t*pfConjExp X B t := by
  have hi := exp_inverse X (-t)
  simp only [neg_neg] at hi
  unfold pfConjExp
  calc
    _ = NormedSpace.exp (t • X)*A*
      (NormedSpace.exp ((-t) • X)*NormedSpace.exp (t • X))*B*NormedSpace.exp ((-t) • X) := by
      rw [hi]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by noncomm_ring

theorem conjugation_commutator (X A B : Matrix I I ℂ) (t : ℝ) :
    pfConjExp X (pfComm A B) t = pfComm (pfConjExp X A t) (pfConjExp X B t) := by
  change pfConjExpLinear X t (A*B-B*A) = _
  rw [map_sub]
  change pfConjExp X (A*B) t-pfConjExp X (B*A) t = _
  rw [conjugation_mul, conjugation_mul]
  rfl

theorem conjugation_fixed (X A : Matrix I I ℂ) (hXA : Commute X A) (t : ℝ) :
    pfConjExp X A t = A := by
  have h := (hXA.smul_left t).exp_left
  rw [pfConjExp, h.eq, Matrix.mul_assoc, exp_inverse, Matrix.mul_one]

theorem conjugation_generator_commutator (X A : Matrix I I ℂ) (t : ℝ) :
    pfConjExp X (pfComm X A) t = pfComm X (pfConjExp X A t) := by
  rw [conjugation_commutator, conjugation_fixed X X (Commute.refl X)]

set_option backward.isDefEq.respectTransparency false in
/-- Product rule for a genuinely time-dependent middle matrix. -/
theorem conjugation_hasDerivAt (X : Matrix I I ℂ) (B : ℝ → Matrix I I ℂ)
    (B' : Matrix I I ℂ) (t : ℝ) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => pfConjExp X (B s) s)
      (pfConjExp X (pfComm X (B t)+B') t) t := by
  have hn : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • X))
      (-(X*NormedSpace.exp ((-t) • X))) t := by
    convert (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (-t)).scomp t (hasDerivAt_id t).neg using 1
    · funext u
      simp [Function.comp_def]
    · simp
  convert ((hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).mul hB).mul hn using 1
  · funext u
    simp [pfConjExp, Pi.mul_apply]
  · change pfConjExp X (pfComm X (B t) + B') t =
    (NormedSpace.exp (t • X) * X * B t + NormedSpace.exp (t • X) * B') *
        NormedSpace.exp ((-t) • X) +
      (NormedSpace.exp (t • X) * B t) *
        (-(X * NormedSpace.exp ((-t) • X)))
    simp [pfConjExp, pfComm] <;> noncomm_ring

/-- The relative orbit, with the exact signed interaction-picture source. -/
theorem relative_conjugation_hasDerivAt (X Y B : Matrix I I ℂ) (t : ℝ) :
    HasDerivAt (fun s => pfConjExp Y (pfConjExp X B (-s)) s)
      (pfConjExp Y (pfComm (Y-X) (pfConjExp X B (-t))) t) t := by
  have hi := (pfConjExp_hasDerivAt X B (-t)).scomp t (hasDerivAt_id t).neg
  simp only [neg_smul, one_smul, conjugation_generator_commutator] at hi
  convert conjugation_hasDerivAt Y (fun s => pfConjExp X B (-s)) _ t hi using 1
  congr 1
  unfold pfComm
  noncomm_ring

theorem hamiltonian_flow_commutator (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (A B : Matrix I I ℂ) (t : ℝ) :
    (hamiltonianDynamics H hH).flow t (pfComm A B) =
      pfComm ((hamiltonianDynamics H hH).flow t A) ((hamiltonianDynamics H hH).flow t B) :=
  conjugation_commutator (Complex.I • H) A B t

theorem hamiltonian_flow_fixed (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (A : Matrix I I ℂ) (hHA : Commute H A) (t : ℝ) :
    (hamiltonianDynamics H hH).flow t A = A :=
  conjugation_fixed (Complex.I • H) A (hHA.smul_left Complex.I) t

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
