module

public import QuantumAlgorithmResearch.QlsParallelDepth.EndpointSparse

/-!

The endpoint measurement is a computational-basis event. Its mass is
stable under the same trace-distance contract as the solution output.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator Classical ComplexOrder

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.EndpointReadout

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The diagonal indicator measuring the composed-permutation address
in the lower tail of the Hermitian hard instance. -/
noncomputable def event {T : ℕ} (q : ℕ) (endpoint : I) :
    Matrix ((Fin T × I) ⊕ (Fin T × I)) ((Fin T × I) ⊕ (Fin T × I)) ℂ :=
  diagonal (Sum.elim (fun _ => 0) (fun i => if q ≤ i.1.val ∧ i.2 = endpoint then 1 else 0))

/-- The Born probability of the same output event. -/
noncomputable def mass {T : ℕ} (q : ℕ) (endpoint : I)
    (ρ : Matrix ((Fin T × I) ⊕ (Fin T × I)) ((Fin T × I) ⊕ (Fin T × I)) ℂ) : ℝ :=
  ((event q endpoint * ρ).trace).re

/-- The event effect has operator norm at most one, independent of
the clock and address dimensions. -/
theorem event_norm {T : ℕ} (q : ℕ) (endpoint : I) :
    ‖(event q endpoint : Matrix ((Fin T × I) ⊕ (Fin T × I)) _ ℂ)‖ ≤ 1 := by
  rw [event, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 ?_
  rintro (i | i)
  · simp
  · change (‖if q ≤ i.1.val ∧ i.2 = endpoint then (1 : ℂ) else 0‖ : ℝ) ≤ 1
    split <;> simp

/-- Every measured tail endpoint contributes its diagonal probability
and no other coordinate is read. -/
theorem mass_diagonal {T : ℕ} (q : ℕ) (endpoint : I)
    (ρ : Matrix ((Fin T × I) ⊕ (Fin T × I)) ((Fin T × I) ⊕ (Fin T × I)) ℂ) :
    mass q endpoint ρ =
      ∑ j : Fin T, if q ≤ j.val then (ρ (.inr (j, endpoint)) (.inr (j, endpoint))).re else 0 := by
  simp only [mass, event, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  rw [Fintype.sum_eq_single endpoint]
  · by_cases hj : q ≤ j.val <;> simp [hj]
  · intro b hb
    simp [hb]

/-- Any trace-distance-accurate output gives the terminal endpoint with
nearly the ideal probability. -/
theorem event_stability {T : ℕ} (q : ℕ) (endpoint : I)
    (ρ σ : Matrix ((Fin T × I) ⊕ (Fin T × I)) ((Fin T × I) ⊕ (Fin T × I)) ℂ)
    (ε : ℝ) (hε : (ρ - σ).traceNorm / 2 ≤ ε) :
    |mass q endpoint ρ - mass q endpoint σ| ≤ 2 * ε := by
  let E := (event q endpoint : Matrix ((Fin T × I) ⊕ (Fin T × I)) _ ℂ)
  rw [mass, mass, ← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
  calc
    _ ≤ ‖(E * (ρ - σ)).trace‖ := Complex.abs_re_le_norm _
    _ ≤ (E * (ρ - σ)).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖E‖ * (ρ - σ).traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ (ρ - σ).traceNorm :=
      mul_le_of_le_one_left (Matrix.traceNorm_nonneg _) (event_norm q endpoint)
    _ ≤ _ := by linarith

/-- The ideal density weights the unnormalized lower-sector history
vector by the inverse of its total squared norm. -/
noncomputable def idealDensity {T : ℕ} (π : ℕ → Equiv.Perm I) (a : I) (ρ : ℝ) :
    Matrix ((Fin T × I) ⊕ (Fin T × I)) ((Fin T × I) ⊕ (Fin T × I)) ℂ :=
  let x := EndpointHistory.pathVector (T := T) π a ρ
  (Complex.ofReal (∑ i, ‖x i‖ ^ 2)⁻¹) • Postselection.solutionProjector (Sum.elim 0 x)

/-- The diagonal endpoint measurement of the ideal density gives the
same geometric ratio derived directly from the history state. -/
theorem ideal_event {q K : ℕ} (hT : 0 < q + K)
    (π : Fin q → Equiv.Perm I) (a : I) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    mass q (EndpointHistory.trajectory (EndpointHistory.extend π) a q)
      (idealDensity (T := q + K) (EndpointHistory.extend π) a ρ) =
        (ρ ^ 2) ^ q * (1 - (ρ ^ 2) ^ K) / (1 - (ρ ^ 2) ^ (q + K)) := by
  let x := EndpointHistory.pathVector (T := q + K) (EndpointHistory.extend π) a ρ
  let terminal := EndpointHistory.trajectory (EndpointHistory.extend π) a q
  let normSq := ∑ i, ‖x i‖ ^ 2
  rw [mass_diagonal]
  calc
    _ = ∑ j : Fin (q + K), if q ≤ j.val then ‖x (j, terminal)‖ ^ 2 / normSq else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : q ≤ j.val
      · simp only [hj, ite_true, idealDensity, Postselection.solutionProjector, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Sum.elim_inr, Pi.star_apply, smul_eq_mul, Complex.re_ofReal_mul]
        change normSq⁻¹ * (x (j, terminal) * (starRingEnd ℂ) (x (j, terminal))).re = _
        rw [Complex.mul_conj, Complex.sq_norm, Complex.ofReal_re, div_eq_mul_inv, mul_comm]
      · simp [hj]
    _ = (∑ j : Fin (q + K), if q ≤ j.val then ‖x (j, terminal)‖ ^ 2 else 0) / normSq := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      split <;> simp
    _ = _ := EndpointHistory.endpoint_probability hT π a ρ hρ hρ1

/-- The ideal density is exactly the normalized inverse-solution projector
for the hard matrix, with no freely chosen solution vector. -/
theorem density_is_solution {T : ℕ} (hT : 0 < T) (π : ℕ → Equiv.Perm I) (a : I) (ρ : ℝ)
    (A : (((Fin T × I) ⊕ (Fin T × I)) → ℂ) ≃ₗ[ℂ] (((Fin T × I) ⊕ (Fin T × I)) → ℂ))
    (hA : ∀ v, EndpointHistory.hardMatrix T π ρ *ᵥ v = A v) :
    idealDensity (T := T) π a ρ =
      Postselection.solutionProjector (WindowOnWalk.solution A (Sum.inl ((⟨0, hT⟩ : Fin T), a))) := by
  let e : (Fin T × I) ⊕ (Fin T × I) := .inl ((⟨0, hT⟩ : Fin T), a)
  let x := EndpointHistory.pathVector (T := T) π a ρ
  let v : (Fin T × I) ⊕ (Fin T × I) → ℂ := Sum.elim 0 x
  let n := ∑ i, ‖x i‖ ^ 2
  have hv : (2 : ℂ) • v = Sum.elim (0 : Fin T × I → ℂ) ((2 : ℂ) • x) := by
    funext i
    cases i <;> simp [v]
  have hinv : A.symm (Pi.single e 1) = (2 : ℂ) • v := by
    apply A.injective
    rw [LinearEquiv.apply_symm_apply, ← hA, hv]
    exact (EndpointHistory.hardMatrix_solution hT π a ρ).symm
  have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hvn : (∑ i, ‖v i‖ ^ 2) = n := by simp [v, n, Fintype.sum_sum_type]
  have hn' : (∑ i, ‖((2 : ℂ) • v) i‖ ^ 2) = 4 * n := by
    simp only [Pi.smul_apply, norm_smul, mul_pow, Complex.norm_ofNat, ← Finset.mul_sum, hvn]
    norm_num
  have hs : (Real.sqrt (4 * n))⁻¹ * 2 = (Real.sqrt n)⁻¹ := by
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), h4,
      mul_inv, mul_comm (2 : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), mul_one]
  have hsol : WindowOnWalk.solution A e = (Complex.ofReal ((Real.sqrt n)⁻¹)) • v := by
    unfold WindowOnWalk.solution
    rw [hinv]
    dsimp only
    rw [hn', smul_smul]
    have hc : Complex.ofReal ((Real.sqrt (4 * n))⁻¹) * 2 = Complex.ofReal ((Real.sqrt n)⁻¹) := by
      exact_mod_cast hs
    rw [hc]
  have hc : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = n⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hn]
  change (Complex.ofReal n⁻¹) • Postselection.solutionProjector v = _
  rw [hsol]
  ext i j
  simp only [Postselection.solutionProjector, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, Pi.star_apply, Pi.smul_apply, star_mul]
  change Complex.ofReal n⁻¹ * (v i * star (v j)) =
    (Complex.ofReal ((Real.sqrt n)⁻¹) * v i) *
      (star (v j) * (starRingEnd ℂ) (Complex.ofReal ((Real.sqrt n)⁻¹)))
  rw [Complex.conj_ofReal, ← hc, Complex.ofReal_mul]
  ring

/-- The endpoint decoding after any successful approximate solve has
large mass on the concrete hard family. -/
theorem approximate_endpoint {q K : ℕ} (hT : 0 < q + K)
    (π : Fin q → Equiv.Perm I) (a : I) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (out : Matrix ((Fin (q + K) × I) ⊕ (Fin (q + K) × I)) ((Fin (q + K) × I) ⊕ (Fin (q + K) × I)) ℂ)
    (ε : ℝ) (hε : (out - idealDensity (EndpointHistory.extend π) a ρ).traceNorm / 2 ≤ ε) :
    let terminal := EndpointHistory.trajectory (EndpointHistory.extend π) a q
    (ρ ^ 2) ^ q * (1 - (ρ ^ 2) ^ K) / (1 - (ρ ^ 2) ^ (q + K)) - 2 * ε ≤ mass q terminal out := by
  have h := event_stability q (EndpointHistory.trajectory (EndpointHistory.extend π) a q)
    out _ ε hε
  rw [ideal_event hT π a ρ hρ hρ1] at h
  exact (sub_le_iff_le_add).2 (by linarith [neg_le_of_abs_le h])

end QuantumAlgorithmResearch.QlsParallelDepth.EndpointReadout
