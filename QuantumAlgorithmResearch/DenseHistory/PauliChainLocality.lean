import QuantumAlgorithmResearch.DenseHistory.PauliChainGeometry
open Qatlib.Concepts.TrotterFormula.LieStrang

/-! Uniform locality and explicit local normalization for arbitrary open Pauli chains.
No weighted-row or initial-boundary certificate is accepted as an input. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Matrix Set
open scoped BigOperators Interval Matrix.Norms.L2Operator Classical ComplexOrder

namespace QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.PauliChain

private theorem sum_fiber_le {A : Type*} [Fintype A] (g : A → ℕ)
    (hg : Function.Injective g) (k : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    (∑ i, if g i = k then C else 0) ≤ C := by
  by_cases he : ∃ i, g i = k
  · obtain ⟨i, hi⟩ := he
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      exact if_neg (by intro hj; exact hji (hg (hj.trans hi.symm)))
    · simp
  · have hz : ∀ i, g i ≠ k := fun i hi => he ⟨i, hi⟩
    simpa only [if_neg (hz _), Finset.sum_const_zero] using hC

private theorem sum_two_fibers_le {A : Type*} [Fintype A] (g₁ g₂ : A → ℕ)
    (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂) (k₁ k₂ : ℕ)
    (f : A → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i, g₁ i = k₁ ∨ g₂ i = k₂ → f i ≤ C) :
    (∑ i, if g₁ i = k₁ ∨ g₂ i = k₂ then f i else 0) ≤ 2*C := by
  calc
    _ ≤ ∑ i, ((if g₁ i = k₁ then C else 0)+(if g₂ i = k₂ then C else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h₁ : g₁ i = k₁ <;> by_cases h₂ : g₂ i = k₂
      · simp only [h₁, h₂, true_or, ite_true]
        exact (hf i (Or.inl h₁)).trans (le_add_of_nonneg_right hC)
      · simpa only [h₁, h₂, true_or, ite_true, ite_false, add_zero] using hf i (Or.inl h₁)
      · simpa only [h₁, h₂, or_true, ite_true, ite_false, zero_add] using hf i (Or.inr h₂)
      · simp [h₁, h₂]
    _ = (∑ i, if g₁ i = k₁ then C else 0)+(∑ i, if g₂ i = k₂ then C else 0) :=
      Finset.sum_add_distrib
    _ ≤ C+C := add_le_add (sum_fiber_le g₁ hg₁ k₁ C hC) (sum_fiber_le g₂ hg₂ k₂ C hC)
    _ = _ := by ring

private theorem sum_one_fiber_le {A : Type*} [Fintype A] (g : A → ℕ)
    (hg : Function.Injective g) (k : ℕ) (f : A → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i, g i = k → f i ≤ C) :
    (∑ i, if g i = k then f i else 0) ≤ C := by
  apply le_trans _ (sum_fiber_le g hg k C hC)
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi
  · exact hf i hi
  · exact le_refl _

private theorem geometric_ratio (R a b : ℕ) (hab : b ≤ a+1) :
    (2:ℝ)^(R-1-a)/(2:ℝ)^(R-1-b) ≤ 2 := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(R-1-b))).mpr
  calc
    _ ≤ (2:ℝ)^((R-1-b)+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [pow_succ]; ring

private theorem coefficient_ratio (R a b : ℕ) (x Jmax : ℝ)
    (hJmax : 0 ≤ Jmax) (hx : |x| ≤ Jmax) (hab : b ≤ a+1) :
    |x| * ((2:ℝ)^(R-1-a)/(2:ℝ)^(R-1-b)) ≤ 2*Jmax := by
  calc
    _ ≤ Jmax*2 := mul_le_mul hx (geometric_ratio R a b hab) (by positivity) hJmax
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- The exact possible noncommuting pairs give at most two charged neighbors. -/
theorem row_bound (n R : ℕ) (h J : ℕ → ℝ) (Jmax : ℝ) (hJmax : 0 ≤ Jmax)
    (hh : ∀ j, j < R → |h j| ≤ Jmax) (hJ : ∀ j, j < R-1 → |J j| ≤ Jmax)
    (i : Label R) :
    2*∑ j ∈ (family n R h J).neighbors i,
      |(family n R h J).coefficient j| * (weight R i/weight R j) ≤ 8*Jmax := by
  have hC : 0 ≤ 2*Jmax := by positivity
  have hinj (m : ℕ) : Function.Injective (fun j : Fin m => j.val+1) := by
    intro a b hab
    change a.val+1 = b.val+1 at hab
    apply Fin.ext
    omega
  rcases i with _ | (i | i)
  · simp only [family, neighbors, Finset.sum_filter, Fintype.sum_option,
      Fintype.sum_sum_type, adjacent, coefficient, weight, ite_false,
      abs_zero, zero_mul, zero_add]
    have h₁ := sum_one_fiber_le (fun j : Fin R => j.val) Fin.val_injective 0
      (fun j => |h j.val| * ((2:ℝ)^(R-1)/(2:ℝ)^(R-1-j.val))) (2*Jmax) hC (by
        intro j hj
        simpa only [Nat.sub_zero] using coefficient_ratio R 0 j.val (h j.val) Jmax hJmax
          (hh j.val j.isLt) (by omega))
    have h₂ := sum_one_fiber_le (fun j : Fin (R-1) => j.val) Fin.val_injective 0
      (fun j => |J j.val| * ((2:ℝ)^(R-1)/(2:ℝ)^(R-1-j.val))) (2*Jmax) hC (by
        intro j hj
        simpa only [Nat.sub_zero] using coefficient_ratio R 0 j.val (J j.val) Jmax hJmax
          (hJ j.val j.isLt) (by omega))
    linarith
  · simp only [family, neighbors, Finset.sum_filter, Fintype.sum_option,
      Fintype.sum_sum_type, adjacent, coefficient, weight, ite_false, Finset.sum_const_zero,
      abs_zero, zero_mul, ite_self, zero_add]
    have hs := sum_two_fibers_le (fun j : Fin (R-1) => j.val) (fun j => j.val+1)
      Fin.val_injective (hinj _) i.val i.val
      (fun j => |J j.val| * ((2:ℝ)^(R-1-i.val)/(2:ℝ)^(R-1-j.val)))
      (2*Jmax) hC (by
        intro j hj
        exact coefficient_ratio R i.val j.val (J j.val) Jmax hJmax (hJ j.val j.isLt) (by omega))
    simp only [eq_comm (a := i.val)]
    linarith
  · simp only [family, neighbors, Finset.sum_filter, Fintype.sum_option,
      Fintype.sum_sum_type, adjacent, coefficient, weight, ite_false, Finset.sum_const_zero,
      abs_zero, zero_mul, ite_self, zero_add, add_zero]
    have hs := sum_two_fibers_le (fun j : Fin R => j.val) (fun j => j.val)
      Fin.val_injective Fin.val_injective i.val (i.val+1)
      (fun j => |h j.val| * ((2:ℝ)^(R-1-i.val)/(2:ℝ)^(R-1-j.val)))
      (2*Jmax) hC (by
        intro j hj
        exact coefficient_ratio R i.val j.val (h j.val) Jmax hJmax (hh j.val j.isLt) (by omega))
    linarith

/-- The sum of absolute retained coefficients, not a free constant oracle scale. -/
def normalization (R : ℕ) (h J : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range R, |h j|)+∑ j ∈ Finset.range (R-1), |J j|

theorem cut_norm_le (n R : ℕ) (h J : ℕ → ℝ) : ‖cut n R h J‖ ≤ normalization R h J := by
  calc
    _ ≤ ‖∑ j ∈ Finset.range R, h j • single n .X j‖+
        ‖∑ j ∈ Finset.range (R-1), J j • bond n j‖ := norm_add_le _ _
    _ ≤ (∑ j ∈ Finset.range R, ‖h j • single n .X j‖)+
        ∑ j ∈ Finset.range (R-1), ‖J j • bond n j‖ := add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ = _ := by simp only [normalization, norm_smul, Real.norm_eq_abs, single_norm, bond_norm, mul_one]

theorem normalization_le (R : ℕ) (hR : 1 ≤ R) (h J : ℕ → ℝ) (Jmax : ℝ)
    (hh : ∀ j, j < R → |h j| ≤ Jmax) (hJ : ∀ j, j < R-1 → |J j| ≤ Jmax) :
    normalization R h J ≤ (2*(R:ℝ)-1)*Jmax := by
  have hf : (∑ j ∈ Finset.range R, |h j|) ≤ R*Jmax := by
    calc
      _ ≤ ∑ j ∈ Finset.range R, Jmax := Finset.sum_le_sum (fun j hj => hh j (Finset.mem_range.mp hj))
      _ = _ := by simp
  have hb : (∑ j ∈ Finset.range (R-1), |J j|) ≤ (R-1:ℕ)*Jmax := by
    calc
      _ ≤ ∑ j ∈ Finset.range (R-1), Jmax := Finset.sum_le_sum (fun j hj => hJ j (Finset.mem_range.mp hj))
      _ = _ := by simp
  unfold normalization
  calc
    _ ≤ R*Jmax+(R-1:ℕ)*Jmax := add_le_add hf hb
    _ = _ := by rw [Nat.cast_sub hR]; norm_num; ring

theorem family_dynamics (n R : ℕ) (h J : ℕ → ℝ) :
    (family n R h J).dynamics = hamiltonianDynamics (cut n R h J) (cut_hermitian n R h J) := by
  unfold CommutationFamily.dynamics
  congr 1
  exact family_hamiltonian n R h J

set_option backward.isDefEq.respectTransparency false in
/-- An actual arbitrary-length, signed-coefficient chain supplies its own static certificate. -/
theorem locality_bound (n R : ℕ) (h J : ℕ → ℝ) (hR : 2 ≤ R) (hRn : R < n)
    (Jmax : ℝ) (hJmax : 0 ≤ Jmax)
    (hh : ∀ j, j < n → |h j| ≤ Jmax) (hJ : ∀ j, j+1 < n → |J j| ≤ Jmax) (t : ℝ) :
    ‖(hamiltonianDynamics (full n h J) (full_hermitian n h J)).flow t (single n .Y 0)-
      (hamiltonianDynamics (cut n R h J) (cut_hermitian n R h J)).flow t (single n .Y 0)‖ ≤
      2*Jmax*|t| * Real.exp (8*Jmax*|t|)/(2:ℝ)^(R-1) := by
  have hr := row_bound n R h J Jmax hJmax (fun j hj => hh j (by omega))
    (fun j hj => hJ j (by omega))
  have hi (i : Label R) : weight R i *
      ‖pfComm ((family n R h J).term i) (full n h J-(family n R h J).hamiltonian)‖ ≤ 2*Jmax := by
    rw [family_hamiltonian]
    exact initial_bound n R h J hR hRn Jmax hJmax (hJ (R-1) (by omega)) i
  have hloc := (family n R h J).locality_bound (full n h J) (full_hermitian n h J)
    (weight R) (weight_pos R) (2*Jmax) (8*Jmax) (by positivity) (by positivity) hr hi t none
  change ‖(hamiltonianDynamics (full n h J) (full_hermitian n h J)).flow t (single n .Y 0)-
      (family n R h J).dynamics.flow t (single n .Y 0)‖ ≤
      |t| * (2*Jmax/(2:ℝ)^(R-1))*Real.exp (8*Jmax*|t|) at hloc
  rw [family_dynamics n R h J] at hloc
  calc
    _ ≤ |t| * (2*Jmax/(2:ℝ)^(R-1))*Real.exp (8*Jmax*|t|) := hloc
    _ = _ := by ring

/-- The full-register fallback is exact, including empty and one-site systems. -/
theorem full_cut_exact (n : ℕ) (h J : ℕ → ℝ) (t : ℝ) (O : Spin n) :
    ‖(hamiltonianDynamics (full n h J) (full_hermitian n h J)).flow t O-
      (hamiltonianDynamics (cut n n h J) (cut_hermitian n n h J)).flow t O‖ = 0 := by
  simp only [full, sub_self, norm_zero]

/-- Original density integral to the concrete finite clock. Geometry and normalization
are proved from the input coefficients; the spectral promise remains on the full system. -/
theorem bohrGap_clock_budget (n R : ℕ) (h J : ℕ → ℝ) (hR : 2 ≤ R) (hRn : R ≤ n)
    (Jmax : ℝ) (hJmax : 0 ≤ Jmax)
    (hh : ∀ j, j < n → |h j| ≤ Jmax) (hJ : ∀ j, j+1 < n → |J j| ≤ Jmax)
    (ρ : Spin n) (hρ : ρ.PosSemidef) (ht : Matrix.trace ρ = 1)
    (N m d : ℕ) (hN : 0 < N) (hm : 1 ≤ m) (hd : Odd d) (Δ g T : ℝ)
    (hΔ : 0 < Δ) (hg : Clock.sincNormalizer m ≤ g) (hT : 0 ≤ T)
    (hgap : ObservableBohrGap (full n h J) (full_hermitian n h J) (single n .Y 0) Δ) :
    let S := (4*m:ℝ)/Δ
    let ζ := if R = n then 0 else 2*Jmax*(T+S)*Real.exp (8*Jmax*(T+S))/(2:ℝ)^(R-1)
    |(∫ t in 0..T, (Matrix.trace
      ((hamiltonianDynamics (full n h J) (full_hermitian n h J)).flow t (single n .Y 0)*ρ)).re)-
      (Matrix.trace (Clock.polynomialClock
        (hamiltonianDynamics (cut n R h J) (cut_hermitian n R h J))
        N m d g T S (single n .Y 0)*ρ)).re| ≤
      9*T/(4:ℝ)^m+(T+2*S)*ζ+
        ((g-Clock.sincNormalizer m)+g*((m+1+2*normalization R h J*S)/N+(2*m:ℕ)*
          ((2:ℝ)^(2*d+2)/(Nat.factorial (2*d+3):ℝ))))*(T+2*S) := by
  let S : ℝ := (4*m:ℝ)/Δ
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let ζ : ℝ := if R = n then 0 else 2*Jmax*(T+S)*Real.exp (8*Jmax*(T+S))/(2:ℝ)^(R-1)
  have hζ : 0 ≤ ζ := by dsimp [ζ]; split_ifs <;> positivity
  have hl (t : ℝ) (ht' : |t| ≤ T+S) :
      ‖(hamiltonianDynamics (full n h J) (full_hermitian n h J)).flow t (single n .Y 0)-
        (hamiltonianDynamics (cut n R h J) (cut_hermitian n R h J)).flow t (single n .Y 0)‖ ≤ ζ := by
    by_cases he : R = n
    · subst R
      simp only [ζ, if_pos rfl, full_cut_exact, le_refl]
    · dsimp [ζ]
      rw [if_neg he]
      apply (locality_bound n R h J hR (lt_of_le_of_ne hRn he) Jmax hJmax hh hJ t).trans
      gcongr
  have hb := hamiltonian_bohrGap_polynomial_clock_budget (full n h J) (cut n R h J)
    (full_hermitian n h J) (cut_hermitian n R h J) (single n .Y 0) ρ hρ ht
    N m d hN hm hd Δ g T (normalization R h J) ζ hΔ hg hT (cut_norm_le n R h J) hζ hgap hl
  simpa only [single_norm, mul_one] using hb

end QuantumAlgorithmResearch.DenseHistory.FilteredEvolution.PauliChain
