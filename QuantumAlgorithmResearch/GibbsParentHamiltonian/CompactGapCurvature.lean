module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Compact variational transfer of a quadratic gap correction. The constraint
residual allows the feasible subspace (for example, a Gibbs orthocomplement) to move. -/

open Set Filter
open scoped Topology
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian.CompactGapCurvature

variable {X : Type*} [TopologicalSpace X]

private theorem tendsto_of_abs_error {a b e : ℕ → ℝ} {d : ℝ}
    (hb : Tendsto b atTop (𝓝 d)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, |a n - b n| ≤ e n) : Tendsto a atTop (𝓝 d) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n => b n - e n) (h := fun n => b n + e n)
  · simpa using hb.sub he
  · simpa using hb.add he
  · intro n; linarith [(abs_le.mp (h n)).1]
  · intro n; linarith [(abs_le.mp (h n)).2]

/-- If approximate energies take convergent values at a sequence of feasible
unit vectors, each convergent subsequence has the limiting energy and constraint.
In particular, actual minimizers whose gaps converge lie on this slow level. -/
theorem slow_level_of_cluster {K : Set X} {F C : X → ℝ} {G : ℕ → X → ℝ}
    {x : ℕ → X} {δ : ℝ} {e : ℕ → ℝ}
    (hx : ∀ n, x n ∈ K) (hF : ContinuousOn F K) (hC : ContinuousOn C K)
    (hG : ∀ n, ∀ y ∈ K, |G n y - F y| ≤ e n) (he : Tendsto e atTop (𝓝 0))
    (hδ : Tendsto (fun n => G n (x n)) atTop (𝓝 δ))
    (hcx : Tendsto (fun n => C (x n)) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {y : X} (hy : y ∈ K)
    (ht : Tendsto (x ∘ φ) atTop (𝓝 y)) : F y = δ ∧ C y = 0 := by
  have hfseq : Tendsto (fun n => F (x n)) atTop (𝓝 δ) :=
    tendsto_of_abs_error hδ he (fun n => by rw [abs_sub_comm]; exact hG n _ (hx n))
  have hwithin : Tendsto (x ∘ φ) atTop (𝓝[K] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => hx (φ n)⟩
  exact ⟨tendsto_nhds_unique ((hF y hy).tendsto.comp hwithin) (hfseq.comp hφ.tendsto_atTop),
    tendsto_nhds_unique ((hC y hy).tendsto.comp hwithin) (hcx.comp hφ.tendsto_atTop)⟩

omit [TopologicalSpace X] in
/-- On a fixed feasible set a uniform error bound controls the minimum itself;
one need not assume convergence of these eigenvalues separately. -/
theorem min_value_tendsto_of_uniform {K : Set X} {F : X → ℝ} {G : ℕ → X → ℝ}
    {x : ℕ → X} {y : X} {e : ℕ → ℝ} (hy : y ∈ K)
    (hmin : ∀ z ∈ K, F y ≤ F z) (hx : ∀ n, x n ∈ K)
    (hGmin : ∀ n, ∀ z ∈ K, G n (x n) ≤ G n z)
    (hG : ∀ n, ∀ z ∈ K, |G n z - F z| ≤ e n) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => G n (x n)) atTop (𝓝 (F y)) := by
  apply tendsto_of_abs_error (b := fun _ => F y) tendsto_const_nhds he
  intro n
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp (hG n _ (hx n))).1, hmin _ (hx n)]
  · linarith [(abs_le.mp (hG n y hy)).2, hGmin n y hy]

variable [FirstCountableTopology X]

/-- Second-order gap transfer on a compact unit sphere. `d n` is any lower
bound for the comparison form at the chosen minimizer of G, in particular
the actual minimum of D on the same feasible set. The assumed expansion is
a uniform estimate on forms, not an estimate on their eigenvalues. -/
theorem eventual_gap_lower {K : Set X} (hK : IsCompact K) {F C J : X → ℝ}
    {G D : ℕ → X → ℝ} {x : ℕ → X} {δ c : ℝ} {e r β d : ℕ → ℝ}
    (hx : ∀ n, x n ∈ K) (hF : ContinuousOn F K) (hC : ContinuousOn C K)
    (hJ : ContinuousOn J K) (hG : ∀ n, ∀ y ∈ K, |G n y - F y| ≤ e n)
    (he : Tendsto e atTop (𝓝 0)) (hδ : Tendsto (fun n => G n (x n)) atTop (𝓝 δ))
    (hcx : Tendsto (fun n => C (x n)) atTop (𝓝 0))
    (hslow : ∀ y ∈ K, F y = δ → C y = 0 → c ≤ J y)
    (hD : ∀ n, d n ≤ D n (x n))
    (hexp : ∀ n, ∀ y ∈ K, |G n y - D n y - β n ^ 2 * J y| ≤ β n ^ 2 * r n)
    (hr : Tendsto r atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (c-ε) * β n ^ 2 ≤ G n (x n) - d n := by
  have hj : ∀ᶠ n in atTop, c - ε/2 ≤ J (x n) := by
    by_contra hn
    have hbad : ∃ᶠ n in atTop, J (x n) < c-ε/2 := by
      simpa only [Filter.Frequently, not_lt] using hn
    obtain ⟨φ, hφ, hbadφ⟩ := extraction_of_frequently_atTop hbad
    obtain ⟨y, hy, ψ, hψ, hconv⟩ := hK.tendsto_subseq (fun n => hx (φ n))
    have hθ : StrictMono (φ ∘ ψ) := hφ.comp hψ
    obtain ⟨hyF,hyC⟩ := slow_level_of_cluster hx hF hC hG he hδ hcx hθ hy hconv
    have hwithin : Tendsto (x ∘ (φ ∘ ψ)) atTop (𝓝[K] y) :=
      tendsto_nhdsWithin_iff.mpr ⟨hconv, Eventually.of_forall fun n => hx (φ (ψ n))⟩
    have hup : J y ≤ c-ε/2 := le_of_tendsto_of_tendsto'
      ((hJ y hy).tendsto.comp hwithin) tendsto_const_nhds (fun n => (hbadφ (ψ n)).le)
    linarith [hslow y hy hyF hyC]
  have hr' : ∀ᶠ n in atTop, r n < ε/2 := hr.eventually_lt_const (half_pos hε)
  filter_upwards [hj, hr'] with n hn hn'
  have hcoef : c-ε ≤ J (x n)-r n := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg (β n))
  linarith only [hmul, (abs_le.mp (hexp n _ (hx n))).1, hD n,
    show (J (x n)-r n)*β n^2 = β n^2*J (x n)-β n^2*r n by ring]


/-- On a fixed compact feasible space, the actual gap minima are infima of
the two continuous Rayleigh functions. Compactness supplies the minimizers.
No eigenvalue convergence or localization hypothesis is needed. -/
theorem fixed_minima_quadratic_lower {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {F J : X → ℝ} {G D : ℕ → X → ℝ} {c : ℝ} {e r β : ℕ → ℝ}
    (hF : ContinuousOn F K) (hJ : ContinuousOn J K)
    (hcG : ∀ n, ContinuousOn (G n) K) (hcD : ∀ n, ContinuousOn (D n) K)
    (hG : ∀ n, ∀ u ∈ K, |G n u - F u| ≤ e n) (he : Tendsto e atTop (𝓝 0))
    (hslow : ∀ u ∈ K, F u = sInf (F '' K) → c ≤ J u)
    (hexp : ∀ n, ∀ u ∈ K, |G n u - D n u - β n ^ 2 * J u| ≤ β n ^ 2 * r n)
    (hr : Tendsto r atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (c-ε) * β n ^ 2 ≤ sInf (G n '' K) - sInf (D n '' K) := by
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne hF
  choose x hx hxmin using fun n => hK.exists_isMinOn hne (hcG n)
  have inf_eq {f : X → ℝ} {a : X} (ha : a ∈ K) (hm : IsMinOn f K a) :
      sInf (f '' K) = f a := by
    apply IsLeast.csInf_eq
    refine ⟨mem_image_of_mem f ha, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (isMinOn_iff.mp hm) u hu
  have hδ := min_value_tendsto_of_uniform hy (isMinOn_iff.mp hmin) hx
    (fun n => isMinOn_iff.mp (hxmin n)) hG he
  have hD (n) : sInf (D n '' K) ≤ D n (x n) := csInf_le
    (hK.image_of_continuousOn (hcD n)).bddBelow (mem_image_of_mem _ (hx n))
  have h := eventual_gap_lower (C := fun _ => 0) hK hx hF continuousOn_const hJ hG he
    hδ tendsto_const_nhds (fun u hu hf _ => hslow u hu (hf.trans (inf_eq hy hmin).symm))
    hD hexp hr hε
  simpa only [fun n => inf_eq (hx n) (hxmin n)] using h


/-- The moving feasible set of unit vectors orthogonal to one Gibbs direction. -/
def unitOrthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (w : H) : Set H := Metric.sphere (0 : H) 1 ∩ {u | inner ℂ w u = 0}

/-- A finite-dimensional Hilbert-space version with the actual minima on moving
orthogonal complements. Convergence of the directions makes their limiting
orthogonality automatic, even though no convergence of the minimizing vectors
themselves is assumed. -/
theorem moving_orthogonal_minima_quadratic_lower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {F J : H → ℝ} {G D : ℕ → H → ℝ} {W : ℕ → H} {w : H}
    {δ c : ℝ} {e r β : ℕ → ℝ}
    (hw : Tendsto W atTop (𝓝 w)) (hne : ∀ n, (unitOrthogonal (W n)).Nonempty)
    (hF : Continuous F) (hJ : Continuous J) (hcG : ∀ n, Continuous (G n))
    (hcD : ∀ n, Continuous (D n))
    (hG : ∀ n, ∀ u : H, ‖u‖ = 1 → |G n u - F u| ≤ e n) (he : Tendsto e atTop (𝓝 0))
    (hδ : Tendsto (fun n => sInf (G n '' unitOrthogonal (W n))) atTop (𝓝 δ))
    (hslow : ∀ u : H, ‖u‖ = 1 → F u = δ → inner ℂ w u = 0 → c ≤ J u)
    (hexp : ∀ n, ∀ u : H, ‖u‖ = 1 → |G n u - D n u - β n ^ 2 * J u| ≤ β n ^ 2 * r n)
    (hr : Tendsto r atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (c-ε) * β n ^ 2 ≤
      sInf (G n '' unitOrthogonal (W n)) - sInf (D n '' unitOrthogonal (W n)) := by
  letI := FiniteDimensional.proper ℂ H
  have hK := isCompact_sphere (0:H) (1:ℝ)
  have hW (n) : IsCompact (unitOrthogonal (W n)) := hK.inter_right
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  choose x hx hm using fun n => (hW n).exists_isMinOn (hne n) (hcG n).continuousOn
  have hun {u : H} (hu : u ∈ Metric.sphere (0:H) 1) : ‖u‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hu
  have hunit (n) : ‖x n‖ = 1 := hun (hx n).1
  have hvalue (n) : sInf (G n '' unitOrthogonal (W n)) = G n (x n) := by
    apply IsLeast.csInf_eq
    refine ⟨mem_image_of_mem _ (hx n), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (isMinOn_iff.mp (hm n)) v hv
  have hδ' : Tendsto (fun n => G n (x n)) atTop (𝓝 δ) := by simpa only [hvalue] using hδ
  have hcx : Tendsto (fun n => ‖inner ℂ w (x n)‖) atTop (𝓝 0) := by
    have hd : Tendsto (fun n => ‖W n - w‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hw
    apply squeeze_zero (fun _ => norm_nonneg _) _ hd
    intro n
    have hz : inner ℂ (W n) (x n) = 0 := (hx n).2
    have h := norm_inner_le_norm (𝕜 := ℂ) (w-W n) (x n)
    simpa only [inner_sub_left, hz, sub_zero, hunit, mul_one, norm_sub_rev w (W n)] using h
  have hD (n) : sInf (D n '' unitOrthogonal (W n)) ≤ D n (x n) :=
    csInf_le ((hW n).image_of_continuousOn (hcD n).continuousOn).bddBelow
      (mem_image_of_mem _ (hx n))
  have h := eventual_gap_lower (C := fun u => ‖inner ℂ w u‖) hK (fun n => (hx n).1)
    hF.continuousOn (continuous_const.inner continuous_id).norm.continuousOn hJ.continuousOn
    (fun n u hu => hG n u (hun hu)) he hδ' hcx
    (fun u hu hf hc => hslow u (hun hu) hf (norm_eq_zero.mp hc)) hD
    (fun n u hu => hexp n u (hun hu)) hr hε
  simpa only [hvalue] using h

#print axioms moving_orthogonal_minima_quadratic_lower

#print axioms fixed_minima_quadratic_lower
end QuantumAlgorithmResearch.GibbsParentHamiltonian.CompactGapCurvature
