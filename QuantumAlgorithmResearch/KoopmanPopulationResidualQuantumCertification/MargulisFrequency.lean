module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.MargulisDetector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The non-real frequency contribution of the retained Margulis branch is
computed on the same labelled graph and the same snapshot measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device

open scoped BigOperators
open Real PhaseEstimation

noncomputable section

/-- Expanding both orientations cancels the imaginary part of the cross term. -/
theorem paired_complex_square (a b z : ℂ) :
    Complex.normSq (a-z*b)+Complex.normSq (b-z*a) =
      Complex.normSq (1-z)*(Complex.normSq a + Complex.normSq b) +
        2*z.re*Complex.normSq (a-b) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.one_re, Complex.one_im]
  ring

/-- The actual retained graph energy at the specified frequency. -/
def retainedGraph {n : ℕ} (z : ℂ) (f : MGGVertex n → ℂ) : ℝ :=
  ∑ s : MGGSlot, ∑ v, Complex.normSq (f (lazySlot n s v)-z*f v)

/-- The eight holding slots and four forward/inverse pairs give the exact
    decomposition at every complex frequency. -/
theorem retainedGraph_frequency {n : ℕ} (z : ℂ) (f : MGGVertex n → ℂ) :
    retainedGraph z f =
      16*Complex.normSq (1-z)*coeffNorm f + z.re*retainedGraph 1 f := by
  let F := fun (s : Fin 4) (w : ℂ) =>
    ∑ v, Complex.normSq (f (forwardShear s v)-w*f v)
  let C := Complex.normSq (1-z)*coeffNorm f
  have hr (s : Fin 4) :
      (∑ v, Complex.normSq (f ((forwardPerm s).symm v)-z*f v)) =
        ∑ v, Complex.normSq (f v-z*f (forwardShear s v)) := by
    calc
       _ = ∑ v, Complex.normSq (f ((forwardPerm s).symm (forwardPerm s v))-z*f (forwardPerm s v)) :=
         (Equiv.sum_comp (forwardPerm s) _).symm
       _ = _ := by simp only [Equiv.symm_apply_apply]; rfl
  have hp (s : Fin 4) :
      F s z + (∑ v, Complex.normSq (f v-z*f (forwardShear s v))) =
        2*C + 2*z.re*F s 1 := by
    unfold F C coeffNorm
    simp only [one_mul]
    rw [← Finset.sum_add_distrib]
    simp_rw [paired_complex_square, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have he : (∑ v, Complex.normSq (f (forwardShear s v))) = ∑ v, Complex.normSq (f v) :=
      Equiv.sum_comp (forwardPerm s) (fun v => Complex.normSq (f v))
    rw [he]
    ring
  have hidentity : (∑ v, Complex.normSq (f v-z*f v)) = C := by
    unfold C coeffNorm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Complex.normSq_mul, sub_mul, one_mul]
  have hexpand : retainedGraph z f = 8*C + ∑ s : Fin 4, (2*C + 2*z.re*F s 1) := by
    unfold retainedGraph
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hhold (s : Bool × Fin 4) :
        (∑ v, Complex.normSq (f (lazySlot n (true,s) v)-z*f v)) = C := by
      simpa [lazySlot] using hidentity
    have hplus (s : Fin 4) :
        (∑ v, Complex.normSq (f (lazySlot n (false,false,s) v)-z*f v)) = F s z := rfl
    have hminus (s : Fin 4) :
        (∑ v, Complex.normSq (f (lazySlot n (false,true,s) v)-z*f v)) =
          ∑ v, Complex.normSq (f v-z*f (forwardShear s v)) := hr s
    simp_rw [hhold]
    rw [Fintype.sum_prod_type (fun s : Bool × Fin 4 =>
      ∑ v, Complex.normSq (f (lazySlot n (false,s) v)-z*f v)), Fintype.sum_bool]
    simp_rw [hplus, hminus]
    rw [add_comm (∑ s : Fin 4, ∑ v, Complex.normSq (f v-z*f (forwardShear s v))) _,
      ← Finset.sum_add_distrib]
    simp [hp, Fintype.card_prod]
  rw [hexpand]
  have hunit : retainedGraph 1 f = 2*∑ s : Fin 4, F s 1 := by
    simpa [retainedGraph, F] using lazy_slot_energy f
  rw [hunit, Finset.sum_add_distrib, ← Finset.mul_sum (Finset.univ : Finset (Fin 4))
    (fun s => F s 1) (2*z.re)]
  simp [C]
  ring

/-- The complex-frequency lower bound uses the actual centered vector,
    with no unknown Rayleigh parameter in the keep term. -/
theorem retainedGraph_bound {n : ℕ} (hn : 3 ≤ n) (z : ℂ) (hx : 0 ≤ z.re)
    (f : MGGVertex n → ℂ) :
    Complex.normSq (1-z)*coeffNorm f/2 +
      z.re*coeffNorm (centered f)/20 ≤ retainedGraph z f/32 := by
  have hN : Nonempty (MGGVertex n) := ⟨⟨⟨0, by omega⟩,⟨0, by omega⟩⟩⟩
  have h := margulis_keep_gap hn (centered f) (@centered_sum _ _ hN f)
  rw [lazy_energy_centered] at h
  have hscaled := mul_le_mul_of_nonneg_left h hx
  rw [retainedGraph_frequency]
  simp only [one_mul, retainedGraph]
  linarith only [hscaled]

/-- Original complex snapshot energies inherit the retained graph bound after
    exact population normalization, uniformly over all defect predicates. -/
theorem margulis_population_keep_frequency {n L : ℕ} (hn : 3 ≤ n) (α z : ℂ)
    (hx : 0 ≤ z.re) (defect : MGGVertex n → MGGSlot × Fin L → Bool) (f : MGGVertex n → ℂ)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    Complex.normSq (1-z)*coeffNorm f/2 + z.re*coeffNorm (centered f)/20 ≤
      energy α z (fun d => lazySlot n d.1) defect f :=
  (retainedGraph_bound hn z hx f).trans (retained_population_le α z defect f hα)

/-- The retained lazy Laplacian is at most the identity at unit frequency. -/
theorem retainedGraph_unit_upper {n : ℕ} (f : MGGVertex n → ℂ) :
    retainedGraph 1 f ≤ 32*coeffNorm f := by
  unfold retainedGraph
  simp only [one_mul]
  rw [lazy_slot_energy]
  have h (s : Fin 4) : (∑ v, Complex.normSq (f (forwardShear s v)-f v)) ≤
      4*coeffNorm f := by
    unfold coeffNorm
    have he : (∑ v, Complex.normSq (f (forwardShear s v))) = ∑ v, Complex.normSq (f v) :=
      Equiv.sum_comp (forwardPerm s) (fun v => Complex.normSq (f v))
    calc
      _ ≤ ∑ v, 2*(Complex.normSq (f (forwardShear s v))+Complex.normSq (f v)) := by
        refine Finset.sum_le_sum fun v _ => ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        nlinarith only [sq_nonneg ((f (forwardShear s v)).re+(f v).re),
          sq_nonneg ((f (forwardShear s v)).im+(f v).im)]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, he]; ring
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun s _ => h s)
  simp [Finset.sum_const, nsmul_eq_mul] at hh
  linarith only [hh]

/-- The public frequency guard is evaluated before any device call. -/
def rejectsPublicly (z : ℂ) (τ : ℝ) : Prop :=
  z.re < 1/2 ∨ 2*τ^2 < Complex.normSq (1-z)

/-- The public guard excludes every low-residual witness at the given frequency.
    The promised detector can immediately return the high branch on this input. -/
theorem outside_near_no_low {n L : ℕ} (hn : 3 ≤ n) (α z : ℂ) (τ : ℝ)
    (ht : 0 < τ) (hτ : τ ≤ 1/16) (defect : MGGVertex n → MGGSlot × Fin L → Bool)
    (f : MGGVertex n → ℂ) (hf : coeffNorm f = 1)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1)
    (guard : rejectsPublicly z τ) :
    τ^2 < energy α z (fun d => lazySlot n d.1) defect f := by
  have hτ2 : τ^2 ≤ (1/256 : ℝ) := by
    have h := pow_le_pow_left₀ ht.le hτ 2
    norm_num at h
    linarith
  by_cases hz : 0 ≤ z.re
  · have h := margulis_population_keep_frequency hn α z hz defect f hα
    rw [hf, mul_one] at h
    have hnonneg : 0 ≤ coeffNorm (centered f) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hbase : Complex.normSq (1-z)/2 ≤
        energy α z (fun d => lazySlot n d.1) defect f := by
      linarith only [h, div_nonneg (mul_nonneg hz hnonneg) (show (0 : ℝ) ≤ 20 by norm_num)]
    rcases guard with hsmall | hdist
    · have hf' : (1/4 : ℝ) ≤ Complex.normSq (1-z) := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
          Complex.one_im]
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2)
          (by linarith : (1/2 : ℝ) ≤ 1-z.re) 2
        nlinarith only [hsq, sq_nonneg z.im]
      linarith only [hbase, hf', hτ2]
    · linarith only [hbase,hdist]
  · have h := retained_population_le α z defect f hα
    change retainedGraph z f/32 ≤ _ at h
    rw [retainedGraph_frequency, hf, mul_one] at h
    have hu := retainedGraph_unit_upper f
    rw [hf, mul_one] at hu
    have hh := mul_le_mul_of_nonpos_left hu (le_of_not_ge hz)
    have hnorm : (1/2 : ℝ) ≤ Complex.normSq (1-z)/2+z.re := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      nlinarith only [sq_nonneg z.re,sq_nonneg z.im]
    linarith only [h,hh,hnorm,hτ2]

/-- The finite Fourier detector and its public gate budget apply throughout the
    near-frequency regime, with the actual Margulis contribution to the low
    right-singular-direction weight. -/
theorem margulis_frequency_detector {n L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 3 ≤ n) (defect : MGGVertex n → MGGSlot × Fin L → Bool)
    (flip : MGGVertex n → MGGVertex n) (hflip : Function.Involutive flip)
    (α : ℂ) (x y τ : ℝ) (hx : 1/2 ≤ x) (ht : 0 < τ) (htop : τ ≤ 1/16)
    (basis : (MGGVertex n → ℂ) ≃ₗ[ℂ] (I → ℂ)) (mass σ : I → ℝ) (observed : ℝ)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1)
    (hiso : ∀ c, coeffNorm (basis c) = coeffNorm c)
    (hdiag : ∀ c, whitenedSnapshotEnergy α ((x : ℂ)+(y : ℂ)*Complex.I) (fun a : MGGSlot × Fin L => lazySlot n a.1) defect flip c =
      ∑ i, σ i^2 * Complex.normSq (basis c i))
    (hm : ∀ i, 0 ≤ mass i ∧ mass i ≤ 1) (hsum : ∑ i, mass i = 1)
    (hmass : ∀ i, 1-mass i = coeffNorm (centered (basis.symm (coordinate i))))
    (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 4)
    (hobs :
      let M := 2^(phaseBits τ ht)
      |observed - lowProbability mass (fun i =>
        acceptance τ (publicEstimate M)
          (fun r => probability M (singularTurn (σ i)-(r.val : ℝ)/M)))| ≤ 1/12) :
    let e := whitenedSnapshotEnergy α ((x : ℂ)+(y : ℂ)*Complex.I) (fun a : MGGSlot × Fin L => lazySlot n a.1) defect flip
    let b := phaseBits τ ht
    ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → 2/3 ≤ observed) ∧
    ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → 2/3 ≤ 1-observed) ∧
    (program b).count .deviceForward + 1 = 2^b ∧
    (program b).count .deviceInverse + 1 = 2^b ∧
    τ*(2 : ℝ)^b < 2*(34*(32*π)) := by
  let b := phaseBits τ ht
  let M := 2^b
  let slot := fun a : MGGSlot × Fin L => lazySlot n a.1
  let p := fun (i : I) (r : Fin M) => probability M (singularTurn (σ i)-(r.val : ℝ)/M)
  have hM : 0 < M := by dsimp [M]; positivity
  have hsize : 34*(32*π) ≤ τ*(M : ℝ) := by
    simpa [M,b] using phaseBits_lower τ ht
  let z : ℂ := (x : ℂ)+(y : ℂ)*Complex.I
  have hRe : z.re = x := by simp [z, Complex.mul_re]
  have hkeep (i : I) : Complex.normSq (1-z)/2+x*(1-mass i)/20 ≤
      whitenedSnapshotEnergy α z slot defect flip (basis.symm (coordinate i)) := by
    rw [whitenedSnapshotEnergy_eq α z slot defect flip hflip, hmass]
    have hc : coeffNorm (basis.symm (coordinate i)) = 1 := by
      rw [← hiso, LinearEquiv.apply_symm_apply]
      simp [coeffNorm, coordinate, apply_ite Complex.normSq]
    have h := margulis_population_keep_frequency hn α z (by rw [hRe]; linarith) defect
      (basis.symm (coordinate i)) hα
    rw [hRe, hc, mul_one] at h
    exact h
  have htail (i : I) : (∑ r ∈ Finset.univ.filter (fun r : Fin M =>
        ¬ |publicEstimate M r-phase (σ i)| ≤ τ/16), p i r) ≤ 1/32 := by
    have hturn : 2*π*singularTurn (σ i) = phase (σ i) := by
      unfold singularTurn
      field_simp [pi_ne_zero]
    rw [← hturn]
    exact grid_phase_tail hM _ τ (singularTurn_range (hσ i).1).1
      (singularTurn_range (hσ i).1).2 ht hsize
  have hd := snapshot_population_threshold slot defect flip hflip α x y (Complex.normSq (1-z)) τ b 1
    basis mass σ (fun _ => publicEstimate M) p observed hα ht htop hx (Complex.normSq_nonneg _) hiso
    hdiag hm hsum hkeep hσ (fun _ _ => sq_nonneg _)
    (fun i => probability_total hM (singularTurn (σ i))) htail hobs
  exact ⟨hd.1,hd.2.1,(program_calls b).1,(program_calls b).2,phaseBits_upper τ ht htop⟩
end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device
