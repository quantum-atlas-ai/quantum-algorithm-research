module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.KoopmanPopulationThreshold
public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.MGG.Correlation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The concrete lazy signed-transport family uses the sixteen Margulis slots.
The Fourier–Young estimate, including its license, is in the local MGG directory.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device

open scoped BigOperators
open MGGFourier

/-- The public vertex set, represented by pairs of modular indices. -/
abbrev MGGVertex (n : ℕ) := Fin n × Fin n

/-- The sixteen labelled slots retain multiplicity and self-loops in the raw transport. -/
abbrev MGGSlot := Bool × Bool × Fin 4

/-- One of the four positive shears, evaluated on the modular vertex itself. -/
def forwardShear {n : ℕ} (s : Fin 4) (v : MGGVertex n) : MGGVertex n :=
  if s.val < 2 then
    (⟨(v.1.val + 2*v.2.val + s.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt v.1.isLt)⟩,v.2)
  else
    (v.1,⟨(v.2.val + 2*v.1.val + (s.val-2)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt v.2.isLt)⟩)

/-- A modular shear is injective even when there are loops or repeated edges. -/
theorem forwardShear_injective {n : ℕ} (s : Fin 4) : Function.Injective (@forwardShear n s) := by
  intro u v huv
  unfold forwardShear at huv
  split at huv
  · have h₂ := congrArg (fun p : MGGVertex n => p.2) huv
    change u.2 = v.2 at h₂
    have hmod : Nat.ModEq n (u.1.val + (2*u.2.val + s.val))
        (v.1.val + (2*u.2.val + s.val)) := by
      change (u.1.val + (2*u.2.val + s.val)) % n = (v.1.val + (2*u.2.val+s.val)) % n
      have h₁ := congrArg (fun p : MGGVertex n => p.1.val) huv
      simpa [← h₂, Nat.add_assoc] using h₁
    have h₁ := Nat.ModEq.add_right_cancel' (2*u.2.val+s.val) hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt u.1.isLt, Nat.mod_eq_of_lt v.1.isLt] at h₁
    exact Prod.ext (Fin.ext h₁) h₂
  · have h₁ := congrArg (fun p : MGGVertex n => p.1) huv
    change u.1 = v.1 at h₁
    have hmod : Nat.ModEq n (u.2.val + (2*u.1.val + (s.val-2)))
        (v.2.val + (2*u.1.val + (s.val-2))) := by
      change (u.2.val + (2*u.1.val + (s.val-2))) % n =
        (v.2.val + (2*u.1.val + (s.val-2))) % n
      have h₂ := congrArg (fun p : MGGVertex n => p.2.val) huv
      simpa [← h₁, Nat.add_assoc] using h₂
    have h₂ := Nat.ModEq.add_right_cancel' (2*u.1.val+(s.val-2)) hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt u.2.isLt, Nat.mod_eq_of_lt v.2.isLt] at h₂
    exact Prod.ext h₁ (Fin.ext h₂)

noncomputable section

/-- A device slot uses a reversible permutation and its inverse. -/
def forwardPerm {n : ℕ} (s : Fin 4) : Equiv.Perm (MGGVertex n) :=
  Equiv.ofBijective (forwardShear s) (Finite.injective_iff_bijective.mp (forwardShear_injective s))

/-- Eight identity slots, four forward slots, and their four inverses. -/
def lazySlot (n : ℕ) (s : MGGSlot) : Equiv.Perm (MGGVertex n) :=
  if s.1 then Equiv.refl _ else if s.2.1 then (forwardPerm s.2.2).symm else forwardPerm s.2.2

/-- The actual graph transport retains the arbitrary assignment input and the hidden
    defect, using the concrete lazy slot in the original signed snapshot device. -/
def margulisTransport (n L : ℕ) (defect : MGGVertex n → MGGSlot × Fin L → Bool) :
    Equiv.Perm (Seed (MGGVertex n) (MGGSlot × Fin L)) :=
  transport (fun a => lazySlot n a.1) defect

/-- The Fourier correlation equals the spatial correlation over the four positive slots. -/
theorem slot_correlation {n : ℕ} (hn : 0 < n) (f : MGGVertex n → ℝ) :
    (∑ s : Fin 4, ∑ v, f v * f (forwardShear s v)) =
      corrHorizontal n hn (fun x y => f (x,y)) +
      corrVertical n hn (fun x y => f (x,y)) := by
  rw [Fin.sum_univ_four]
  simp only [Fintype.sum_prod_type]
  unfold corrHorizontal corrVertical
  simp_rw [mul_add, Finset.sum_add_distrib]
  norm_num [forwardShear, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mul_comm]
  all_goals ring

/-- Expanding the actual forward edge squares gives eight diagonal terms per
    vertex and twice the spatial correlation. -/
theorem forward_real_energy {n : ℕ} (hn : 0 < n) (f : MGGVertex n → ℝ) :
    (∑ s : Fin 4, ∑ v, (f (forwardShear s v)-f v)^2) =
      8*(∑ v, f v^2) - 2*(corrHorizontal n hn (fun x y => f (x,y)) +
        corrVertical n hn (fun x y => f (x,y))) := by
  have h (s : Fin 4) : (∑ v, (f (forwardShear s v)-f v)^2) =
      2*(∑ v, f v^2) - 2*(∑ v, f v*f (forwardShear s v)) := by
    have hsq : (∑ v, f (forwardShear s v)^2) = ∑ v, f v^2 :=
      Equiv.sum_comp (forwardPerm s) (fun v => f v^2)
    calc
      _ = (∑ v, (f (forwardShear s v)^2+f v^2-2*(f v*f (forwardShear s v)))) :=
        Finset.sum_congr rfl fun v _ => by ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsq, ← Finset.mul_sum]
        ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum (Finset.univ : Finset (Fin 4))
    (fun s => ∑ v, f v*f (forwardShear s v)) 2, slot_correlation hn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The Fourier–Young bound supplies an explicit gap for the real forward-edge
    list. It is uniform over all mean-zero vectors on every admissible grid. -/
theorem forward_gap_real {n : ℕ} (hn : 3 ≤ n) (f : MGGVertex n → ℝ)
    (hzero : ∑ v, f v = 0) :
    (4/5 : ℝ)*(∑ v, f v^2) ≤ ∑ s : Fin 4, ∑ v, (f (forwardShear s v)-f v)^2 := by
  have h₀ := hzero
  rw [Fintype.sum_prod_type] at h₀
  have h := correlation_bound n hn (fun x y => f (x,y)) h₀
  have hh := (le_abs_self _).trans h
  have hmass : 0 ≤ ∑ v, f v^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : Real.sqrt 2 ≤ 36/25 := by
    have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg (Real.sqrt 2 - 36/25), Real.sqrt_nonneg 2]
  have hb := mul_le_mul_of_nonneg_right hs hmass
  have he : (∑ v, f v^2) = ∑ x : Fin n, ∑ y : Fin n, f (x,y)^2 :=
    Fintype.sum_prod_type (fun v => f v^2)
  rw [← he] at hh
  rw [forward_real_energy (by omega)]
  linarith only [hh,hb]

/-- The same uniform inequality holds for complex populations by applying the
    real estimate to both simultaneously centered coordinates. -/
theorem forward_gap_complex {n : ℕ} (hn : 3 ≤ n) (f : MGGVertex n → ℂ)
    (hzero : ∑ v, f v = 0) :
    (4/5 : ℝ)*(∑ v, Complex.normSq (f v)) ≤
      ∑ s : Fin 4, ∑ v, Complex.normSq (f (forwardShear s v)-f v) := by
  have hRe := congrArg Complex.re hzero
  have hIm := congrArg Complex.im hzero
  simp only [Complex.re_sum, Complex.zero_re] at hRe
  simp only [Complex.im_sum, Complex.zero_im] at hIm
  have hr := add_le_add (forward_gap_real hn (fun v => (f v).re) hRe)
    (forward_gap_real hn (fun v => (f v).im) hIm)
  simpa only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Finset.sum_add_distrib, mul_add, pow_two] using hr

/-- The actual sum over the sixteen lazy slots is twice the forward list:
    inverse slots have equal energy and holding slots contribute zero. -/
theorem lazy_slot_energy {n : ℕ} (f : MGGVertex n → ℂ) :
    (∑ s : MGGSlot, ∑ v, Complex.normSq (f (lazySlot n s v)-f v)) =
      2*∑ s : Fin 4, ∑ v, Complex.normSq (f (forwardShear s v)-f v) := by
  have hi (s : Fin 4) :
      (∑ v, Complex.normSq (f ((forwardPerm s).symm v)-f v)) =
      ∑ v, Complex.normSq (f (forwardShear s v)-f v) := by
    calc
      _ = ∑ v, Complex.normSq (f ((forwardPerm s).symm (forwardPerm s v))-f (forwardPerm s v)) :=
        (Equiv.sum_comp (forwardPerm s) _).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Equiv.symm_apply_apply, ← Complex.normSq_neg, neg_sub]
        rfl
  have hf (s : Fin 4) : (∑ v, Complex.normSq (f (forwardPerm s v)-f v)) =
      ∑ v, Complex.normSq (f (forwardShear s v)-f v) := rfl
  calc
    _ = (∑ _s : Bool × Fin 4, (0 : ℝ)) + ∑ s : Bool × Fin 4,
        ∑ v, Complex.normSq (f (lazySlot n (false,s) v)-f v) := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [lazySlot]
    _ = _ := by
      simp only [Finset.sum_const_zero, zero_add]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [lazySlot, hi, hf, ← two_mul]

/-- The retained half of the normalized lazy snapshot population has spectral
    gap at least one twentieth on its actual complex mean-zero dictionary. -/
theorem margulis_keep_gap {n : ℕ} (hn : 3 ≤ n) (f : MGGVertex n → ℂ)
    (hzero : ∑ v, f v = 0) :
    (1/20 : ℝ)*coeffNorm f ≤
      (∑ s : MGGSlot, ∑ v, Complex.normSq (f (lazySlot n s v)-f v))/32 := by
  rw [lazy_slot_energy]
  unfold coeffNorm
  linarith only [forward_gap_complex hn f hzero]

/-- The constant coefficient of a vector in the uniform population. -/
def mean {V : Type*} [Fintype V] (f : V → ℂ) : ℂ :=
  (∑ v, f v) / (Fintype.card V : ℂ)

/-- Subtracting the common coefficient gives a vector orthogonal to constants. -/
def centered {V : Type*} [Fintype V] (f : V → ℂ) (v : V) : ℂ :=
  f v-mean f

/-- The centered vector has exactly zero population sum. -/
theorem centered_sum {V : Type*} [Fintype V] [Nonempty V] (f : V → ℂ) :
    (∑ v, centered f v) = 0 := by
  have hz : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold centered mean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- A constant displacement cancels on every actual retained transport edge. -/
theorem lazy_energy_centered {n : ℕ} (f : MGGVertex n → ℂ) :
    (∑ s : MGGSlot, ∑ v, Complex.normSq (centered f (lazySlot n s v)-centered f v)) =
      ∑ s : MGGSlot, ∑ v, Complex.normSq (f (lazySlot n s v)-f v) := by
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun v _ => ?_
  unfold centered
  congr 1
  ring

/-- On the actual signed device, the retained branch is exactly the
    lazy-graph energy at the chosen frequency with its original population weight. -/
theorem keep_population_formula_at {n L : ℕ} (α z : ℂ) (defect : MGGVertex n → MGGSlot × Fin L → Bool)
    (f : MGGVertex n → ℂ)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    (∑ v : MGGVertex n, ∑ a : MGGSlot × Fin L, ∑ σ : Bool,
      Complex.normSq (residual α z (fun d => lazySlot n d.1) defect f (v,a,false,σ))) =
      (∑ s : MGGSlot, ∑ v, Complex.normSq (f (lazySlot n s v)-z*f v))/32 := by
  have h (v : MGGVertex n) (a : MGGSlot × Fin L) (σ : Bool) :
      Complex.normSq (residual α z (fun d => lazySlot n d.1) defect f (v,a,false,σ)) =
        Complex.normSq α * Complex.normSq (f (lazySlot n a.1 v)-z*f v) := by
    have he : residual α z (fun d => lazySlot n d.1) defect f (v,a,false,σ) =
        (α*sign σ)*(f (lazySlot n a.1 v)-z*f v) := by
      unfold residual embedding transport
      simp only [Equiv.coe_fn_mk, Bool.false_and, Bool.xor_false]
      ring
    have hs : Complex.normSq (sign σ) = 1 := by cases σ <;> simp [sign]
    rw [he, map_mul, map_mul, hs, mul_one]
  simp_rw [h, Fintype.sum_bool]
  have hn : (64 : ℝ)*(L : ℝ)*Complex.normSq α = 1 := by
    norm_num [MGGSlot, Fintype.card_prod, Nat.cast_mul] at hα
    linarith only [hα]
  conv_lhs => arg 2; ext v; rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hh : (L : ℝ) * (Complex.normSq α + Complex.normSq α) = 1/32 := by
    linarith only [hn]
  simp_rw [← add_mul, ← mul_assoc, hh, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

/-- At unit frequency the measure agrees with the labeled graph Dirichlet form. -/
theorem keep_population_formula {n L : ℕ} (α : ℂ) (defect : MGGVertex n → MGGSlot × Fin L → Bool)
    (f : MGGVertex n → ℂ)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    (∑ v : MGGVertex n, ∑ a : MGGSlot × Fin L, ∑ σ : Bool,
      Complex.normSq (residual α 1 (fun d => lazySlot n d.1) defect f (v,a,false,σ))) =
      (∑ s : MGGSlot, ∑ v, Complex.normSq (f (lazySlot n s v)-f v))/32 := by
  simpa only [one_mul] using keep_population_formula_at α 1 defect f hα

/-- Dropping the exposed half of the original population can only lower its energy. -/
theorem retained_population_le {n L : ℕ} (α z : ℂ)
    (defect : MGGVertex n → MGGSlot × Fin L → Bool) (f : MGGVertex n → ℂ)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    (∑ s : MGGSlot, ∑ v, Complex.normSq (f (lazySlot n s v)-z*f v))/32 ≤
      energy α z (fun d => lazySlot n d.1) defect f := by
  rw [← keep_population_formula_at α z defect f hα]
  let e := fun s : Seed (MGGVertex n) (MGGSlot × Fin L) =>
    Complex.normSq (residual α z (fun d => lazySlot n d.1) defect f s)
  change (∑ v, ∑ a, ∑ σ, e (v,a,false,σ)) ≤ ∑ s, e s
  rw [Fintype.sum_prod_type e]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Fintype.sum_prod_type (fun t : (MGGSlot × Fin L) × (Bool × Bool) => e (v,t))]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Fintype.sum_prod_type (fun bb : Bool × Bool => e (v,a,bb))]
  simp only [Fintype.sum_bool]
  have h₀ : 0 ≤ e (v,a,true,false) := Complex.normSq_nonneg _
  have h₁ : 0 ≤ e (v,a,true,true) := Complex.normSq_nonneg _
  linarith

/-- The unit-frequency lower bound uses the actual centered coefficients and the
    original defect-bearing population. -/
theorem margulis_population_keep_one {n L : ℕ} (hn : 3 ≤ n) (α : ℂ)
    (defect : MGGVertex n → MGGSlot × Fin L → Bool) (f : MGGVertex n → ℂ)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    (1/20 : ℝ)*coeffNorm (centered f) ≤ energy α 1 (fun d => lazySlot n d.1) defect f := by
  have hN : Nonempty (MGGVertex n) := ⟨⟨⟨0, by omega⟩,⟨0, by omega⟩⟩⟩
  have hk := margulis_keep_gap hn (centered f) (@centered_sum _ _ hN f)
  rw [lazy_energy_centered] at hk
  exact hk.trans (by simpa only [one_mul] using retained_population_le α 1 defect f hα)

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device
