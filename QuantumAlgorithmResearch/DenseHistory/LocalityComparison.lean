import QuantumAlgorithmResearch.DenseHistory.WeightedLocality
import QuantumAlgorithmResearch.DenseHistory.BohrGapFilter
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.TrotterFormula.GeneralOrder

/-! Full/cut comparison from actual boundary commutators, and its clock consumer. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

noncomputable section
open MeasureTheory Matrix Set
open scoped Matrix.Norms.L2Operator Interval BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution

variable {I : Type} [Fintype I] [DecidableEq I]

set_option backward.isDefEq.respectTransparency true in
/-- Duhamel comparison along a unit interval, valid for either sign of physical time. -/
theorem hamiltonian_comparison (H K O : Matrix I I ℂ)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (t C : ℝ)
    (hbound : ∀ u, |u| ≤ |t| →
      ‖pfComm ((hamiltonianDynamics K hK).flow u O) (H-K)‖ ≤ C) :
    ‖(hamiltonianDynamics H hH).flow t O-(hamiltonianDynamics K hK).flow t O‖ ≤ |t| *C := by
  let A : Matrix I I ℂ →L[ℝ] Matrix I I ℂ :=
    conjugationCLM (Complex.I • H) (imaginary_hermitian_skew H hH) t
  let F : ℝ → Matrix I I ℂ := fun s => A
    (pfConjExp (Complex.I • H)
      (pfConjExp (Complex.I • K) O (s*t)) (-(s*t)))
  let F' : ℝ → Matrix I I ℂ := fun s => A
    ((-t) • pfConjExp (Complex.I • H)
      (pfComm (Complex.I • H-Complex.I • K)
        (pfConjExp (Complex.I • K) O (s*t))) (-(s*t)))
  have hd (s : ℝ) : HasDerivAt F (F' s) s := by
    have hr : HasDerivAt
        (fun u => pfConjExp (Complex.I • H)
          (pfConjExp (Complex.I • K) O (u*t)) (-(u*t)))
        ((-t) • pfConjExp (Complex.I • H)
          (pfComm (Complex.I • H-Complex.I • K)
            (pfConjExp (Complex.I • K) O (s*t))) (-(s*t))) s := by
      simpa only [Function.comp_def, Pi.neg_apply, id_eq, neg_neg, one_mul] using
        (relative_conjugation_hasDerivAt (Complex.I • K) (Complex.I • H) O (-(s*t))).scomp s
          ((hasDerivAt_id s).mul_const t).neg
    have hh := A.hasFDerivAt.comp_hasDerivAt s hr
    simpa only [F, F', Function.comp_def, ContinuousLinearMap.map_smul] using hh
  have hn (A : Matrix I I ℂ) :
      ‖pfComm (Complex.I • H-Complex.I • K) A‖ = ‖pfComm A (H-K)‖ := by
    have he : pfComm (Complex.I • H-Complex.I • K) A =
        (-Complex.I) • pfComm A (H-K) := by
      simp only [pfComm, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, smul_sub, neg_smul]
      abel
    rw [he, norm_smul]
    simp
  have hb (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) : ‖F' s‖ ≤ |t| *C := by
    have hst : |s*t| ≤ |t| := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hs.2.le
    change ‖pfConjExp (Complex.I • H)
      ((-t) • pfConjExp (Complex.I • H)
        (pfComm (Complex.I • H-Complex.I • K)
          (pfConjExp (Complex.I • K) O (s*t))) (-(s*t))) t‖ ≤ |t| * C
    calc
      _ ≤ ‖(-t) • pfConjExp (Complex.I • H)
          (pfComm (Complex.I • H-Complex.I • K)
            (pfConjExp (Complex.I • K) O (s*t))) (-(s*t))‖ :=
        pfConjExp_norm_skew _ _ _ (imaginary_hermitian_skew H hH)
      _ = |t| * ‖pfComm (Complex.I • H-Complex.I • K)
          (pfConjExp (Complex.I • K) O (s*t))‖ := by
        have hnorm : ‖pfConjExp (Complex.I • H)
            (pfComm (Complex.I • H-Complex.I • K)
              (pfConjExp (Complex.I • K) O (s*t))) (-(s*t))‖ =
            ‖pfComm (Complex.I • H-Complex.I • K)
              (pfConjExp (Complex.I • K) O (s*t))‖ := by
          have hh := (hamiltonianDynamics H hH).flow_norm (-(s*t))
            (pfComm (Complex.I • H-Complex.I • K)
              (pfConjExp (Complex.I • K) O (s*t)))
          exact hh
        rw [norm_smul, Real.norm_eq_abs, abs_neg, hnorm]
      _ = |t| * ‖pfComm
          (pfConjExp (Complex.I • K) O (s*t)) (H-K)‖ := by rw [hn]
      _ ≤ |t| * C := mul_le_mul_of_nonneg_left (hbound (s*t) hst) (abs_nonneg t)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (hd s).hasDerivWithinAt) hb
  have h0 : F 0 = (hamiltonianDynamics H hH).flow t O := by
    simp [F, A, conjugationCLM, hamiltonianDynamics, pfConjExp, pfConjExpLinear]
  have h1 : F 1 = (hamiltonianDynamics K hK).flow t O := by
    have hc := (hamiltonianDynamics H hH).flow_add t (-t)
      ((hamiltonianDynamics K hK).flow t O)
    rw [add_neg_cancel, (hamiltonianDynamics H hH).flow_zero] at hc
    simpa [F, A, conjugationCLM, hamiltonianDynamics, pfConjExp,
      pfConjExpLinear] using hc.symm
  rw [h0, h1, norm_sub_rev] at h
  exact h

namespace CommutationFamily

variable {L : Type*} [Fintype L] [DecidableEq L] (f : CommutationFamily L I)

/-- A genuine full/cut evolution estimate. All premises concern static matrices,
positive weights, weighted rows, or the initial discarded boundary. -/
theorem locality_bound (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (w : L → ℝ) (hw : ∀ i, 0 < w i) (c v : ℝ) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hrow : ∀ i, 2*∑ j ∈ f.neighbors i, |f.coefficient j| * (w i / w j) ≤ v)
    (hinit : ∀ i, w i * ‖pfComm (f.term i) (H-f.hamiltonian)‖ ≤ c)
    (t : ℝ) (i : L) :
    ‖(hamiltonianDynamics H hH).flow t (f.term i)-f.dynamics.flow t (f.term i)‖ ≤
      |t| *(c/w i)*Real.exp (v*|t|) := by
  have hb (u : ℝ) (hu : |u| ≤ |t|) :
      ‖pfComm (f.dynamics.flow u (f.term i)) (H-f.hamiltonian)‖ ≤
        (c/w i)*Real.exp (v*|t|) := by
    apply (f.commutator_bound w hw (H-f.hamiltonian) c v hc hv hrow hinit u i).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hv))
      (div_nonneg hc (hw i).le)
  have h := hamiltonian_comparison H f.hamiltonian (f.term i) hH f.hamiltonian_hermitian t
    ((c/w i)*Real.exp (v*|t|)) hb
  simpa only [mul_assoc, CommutationFamily.dynamics] using h

/-- The clock now consumes only a static locality certificate. The gap is still
that of the original full system, and the local encoding norm remains explicit. -/
theorem bohrGap_clock_budget (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (w : L → ℝ) (hw : ∀ i, 0 < w i) (c v : ℝ) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hrow : ∀ i, 2*∑ j ∈ f.neighbors i, |f.coefficient j| * (w i / w j) ≤ v)
    (hinit : ∀ i, w i * ‖pfComm (f.term i) (H-f.hamiltonian)‖ ≤ c)
    (i : L) (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (N m d : ℕ) (hN : 0 < N) (hm : 1 ≤ m) (hd : Odd d) (Δ g T α : ℝ)
    (hΔ : 0 < Δ) (hg : Clock.sincNormalizer m ≤ g) (hT : 0 ≤ T)
    (hα : ‖f.hamiltonian‖ ≤ α) (hgap : ObservableBohrGap H hH (f.term i) Δ) :
    let S := (4*m : ℝ)/Δ
    |(∫ t in 0..T, (Matrix.trace ((hamiltonianDynamics H hH).flow t (f.term i)*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock f.dynamics N m d g T S (f.term i)*ρ)).re| ≤
        (9*T/(4 : ℝ)^m)*‖f.term i‖ +
          (T+2*S)*((T+S)*(c/w i)*Real.exp (v*(T+S))) +
          ((g-Clock.sincNormalizer m)+g*((m+1+2*α*S)/N+(2*m : ℕ)*
            ((2 : ℝ)^(2*d+2)/(Nat.factorial (2*d+3) : ℝ))))*(T+2*S)*‖f.term i‖ := by
  let S : ℝ := (4*m : ℝ)/Δ
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hwi := (hw i).le
  have hζ : 0 ≤ (T+S)*(c/w i)*Real.exp (v*(T+S)) := by positivity
  apply hamiltonian_bohrGap_polynomial_clock_budget H f.hamiltonian hH
    f.hamiltonian_hermitian (f.term i) ρ hρ ht N m d hN hm hd Δ g T α
    ((T+S)*(c/w i)*Real.exp (v*(T+S))) hΔ hg hT hα hζ hgap
  intro t ht'
  apply (f.locality_bound H hH w hw c v hc hv hrow hinit t i).trans
  gcongr

end CommutationFamily
end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution
