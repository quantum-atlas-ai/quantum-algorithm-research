import QuantumAlgorithmResearch.CouplingWarmStart.NativeCoherentPreparation
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.Basic
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MbqcFlow.FlowDecision

/-! The actual finite classical law, fixed native coherent preparation and
subsequent native calls share one error account. Integer scheduling is proved
against these same executions, never against an assumed warm loading oracle. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

private theorem coherent_conjugate_density {N : ℕ} (U A : Operator N)
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (hA : IsDensityOperator A) :
    IsDensityOperator (U * A * Uᴴ) := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  refine ⟨hA.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hA.2]

private theorem coherent_distance {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (U : Operator N) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (p π : Fin N → ℝ) :
    Matrix.traceNorm (hcEmbed G e (U * Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal p * Uᴴ) -
      hcEmbed G e (U * stationaryDiagonal π * Uᴴ))/2 = Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV p π := by
  rw [← hcEmbed_sub, hcEmbed_traceNorm]
  have he : U * Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal p * Uᴴ - U * stationaryDiagonal π * Uᴴ =
      U * (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal p - Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal π) * Uᴴ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    rfl
  rw [he]
  have hi := (Matrix.mem_unitaryGroup_iff_isometry U).mp hU |>.1
  rw [Matrix.traceNorm_isometry_right (u:=U) (by
    ext i j
    have he := congrFun (congrFun hi i) j
    by_cases hij : i=j <;> simpa [Matrix.one_apply, hij] using he)]
  rw [Matrix.traceNorm_isometry_left (u:=U) (by
    ext i j
    have he := congrFun (congrFun hi i) j
    by_cases hij : i=j <;> simpa [Matrix.one_apply, hij] using he), Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal_halfTrace]

/-- The real prepared finite law followed by actual measured native calls.
Classical and quantum survival envelopes are derived from the same graph.
There is no loading, warmness, per-call-error or reference-mixing input. -/
theorem hcNativeCoherent_finite_error {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a, a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (Δ u v h r m : ℕ) (hdeg : ∀ a, G.degree a ≤ Δ)
    (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (hh : 3 ≤ h) :
    let rate := (1-(Δ : ℝ)*hcFugacityProbability ((u : ℝ)/v))/(n : ℝ)
    let K : ℝ := hcCoherentWarmFactor u v vs.toFinset.card
    Matrix.traceNorm
      ((hcFullRun (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h (by omega)) m).map
        (hcNativeCoherentPreparedDensity G Ls hmem hn u (u+v) h r vs) -
          outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤
      (n : ℝ)*Real.exp (-rate*(r : ℝ)) +
        Real.sqrt (K*((n : ℝ)*Real.exp (-rate*(m : ℝ)))) +
        (2*(r : ℝ)+3*(m : ℝ))/(2^h : ℝ) := by
  let lam := (u : ℝ)/v
  have hlam : 0 < lam := div_pos (by exact_mod_cast hu) (by exact_mod_cast hv)
  let π := hcGibbsCode G e lam
  let p := hcFugacityProbability lam
  have hp : 0 ≤ p := (hcFugacityProbability_pos lam hlam).le
  have hp1 : p ≤ 1 := (hcFugacityProbability_lt_one lam hlam).le
  let x := e.symm (hcEmpty G)
  let μ := classicalRun (fun _ => hcFiniteMarginal G e hn u (u+v) h) (classicalPointMass x) r
  let μ0 := classicalRun (fun _ => hcMarginal G e p) (classicalPointMass x) r
  let U := hcNativeCoherentMatrix G e vs
  have hU := hcNativeCoherentMatrix_unitary G e (hcNativeCoherentWorkSize Ls vs)
    Ls hmem hnd vs (hcNativeCoherentWorkSize_sufficient Ls vs)
  let σ := hcEmbed G e (U * stationaryDiagonal π * Uᴴ)
  let ρ := hcNativeCoherentPreparedDensity G Ls hmem hn u (u+v) h r vs
  have hρeq : ρ = hcEmbed G e (U * Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal μ * Uᴴ) :=
    hcNativeCoherentPreparedDensity_eq G e Ls hmem hnd vs hn u (u+v) h r
  have hμ := classicalRun_probability _
    (fun _ => hcFiniteMarginal_stochastic G e hn u (u+v) h (by omega) (by omega)) _
    (classicalPointMass_probability x).1 (classicalPointMass_probability x).2 r
  have hρs := coherent_conjugate_density U (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal μ) hU
    (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal_density μ hμ.1 hμ.2)
  have hρ : ρ.PosSemidef ∧ Matrix.trace ρ=1 := by
    rw [hρeq]
    exact ⟨hρs.1.mul_mul_conjTranspose_same (hcCodeJ G e), (hcEmbed_trace G e _).trans hρs.2⟩
  have hσ : σ.PosSemidef :=
    ((stationaryDiagonal_density π (fun i => (hcGibbsCode_pos G e lam hlam i).le)
      (hcGibbsCode_sum G e lam hlam)).1.mul_mul_conjTranspose_same U).mul_mul_conjTranspose_same
      (hcCodeJ G e)
  let rate := (1-(Δ : ℝ)*p)/(n : ℝ)
  let sr := (n : ℝ)*Real.exp (-rate*(r : ℝ))
  let sm := (n : ℝ)*Real.exp (-rate*(m : ℝ))
  have hclass := classical_preheat_pointMass_tv_le_survival π
    (fun i => (hcGibbsCode_pos G e lam hlam i).le) (hcGibbsCode_sum G e lam hlam)
    (hcMarginal G e p) (hcCoupling G e p) (hcCoupling_stochastic G e p hp hp1 hn)
    (grandKernel_first_marginal _ _) (grandKernel_second_marginal _ _)
    (hcMarginal_stationary G e lam hlam hn) r x sr
    (fun y => hc_survival_exp G e Δ hdeg p hp hp1 hn r x y)
  rw [← classicalRun_constant_eq_power] at hclass
  have hfinite : Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV μ μ0 ≤ (r : ℝ)*(2/(2^h : ℝ)) := by
    have he := hcFinitePreparedDensity_error G e hn u (u+v) h r (by omega) (by omega)
    rw [hcFinitePreparedDensity, hcEmbed_halfTrace, Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal_halfTrace] at he
    simpa only [μ, μ0, x, p, lam, hcFugacityProbability_nat_ratio u v hu hv] using he
  have htv : Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV μ π ≤ sr+(r : ℝ)*(2/(2^h : ℝ)) := by
    have ht := classicalTV_triangle μ μ0 π
    linarith
  have hload : Matrix.traceNorm (ρ-σ)/2 ≤ sr+(r : ℝ)*(2/(2^h : ℝ)) := by
    rw [hρeq, coherent_distance G e U hU μ π]
    exact htv
  let K : ℝ := hcCoherentWarmFactor u v vs.toFinset.card
  have href : Matrix.traceNorm
      ((hcFullRun (fun _ => hcPhysicalChannel G lam hlam hn) m).map σ -
        outerProduct (hcRegisterQsample G lam))/2 ≤ Real.sqrt (K*sm) := by
    dsimp only [σ]
    rw [← hcEmbed_qsample G e lam, hcPhysicalRun_source, hcEmbed_halfTrace]
    exact hcNativeCoherent_trace_bound G e (hcNativeCoherentWorkSize Ls vs) Ls hmem hnd vs
      (hcNativeCoherentWorkSize_sufficient Ls vs) u v hu hv hn m sm (by positivity)
      (hc_survival_exp G e Δ hdeg p hp hp1 hn m)
  have he := hcFullRun_loaded_error (hcPhysicalChannel G lam hlam hn)
    (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h (by omega))
    (3/(2^h : ℝ)) (sr+(r : ℝ)*(2/(2^h : ℝ))) (Real.sqrt (K*sm)) m
    ρ σ (outerProduct (hcRegisterQsample G lam)) hρ.1 hρ.2 hσ hload
    (by
      intro j hj X hX htX
      rw [hcNativeFiniteQuantumChannel_eq]
      exact hcSelectedFactory_error G hn u v h hu hv hh X hX htX) href
  dsimp only
  change Matrix.traceNorm (_-_)/2 ≤ _ at he
  convert he using 1
  dsimp only [sr, sm, rate, K, p, lam]
  ring

/-- Exact integer tail bits for the original rational coherent schedule. -/
def hcCoherentIntegerTailBits (n u v epsNum epsDen s : ℕ) : ℕ :=
  max 1 (controllerCeilLog2Ratio (16*n*(max u v)^s*epsDen^2) ((min u v)^s*epsNum^2))

def hcCoherentIntegerStages (n Δ u v epsNum epsDen s : ℕ) : ℕ :=
  hcIntegerBlock n Δ u v * hcCoherentIntegerTailBits n u v epsNum epsDen s

/-- Precision pays the actual new number of calls at the original epsilon. -/
def hcCoherentIntegerPrecision (n Δ u v epsNum epsDen s : ℕ) : ℕ :=
  max 3 (controllerCeilLog2Ratio
    (32*hcCoherentIntegerStages n Δ u v epsNum epsDen s*epsDen) epsNum)

private theorem coherent_ratio (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    max ((u : ℝ)/v) (((u : ℝ)/v)⁻¹) = ((max u v : ℕ) : ℝ)/((min u v : ℕ) : ℝ) := by
  have huR : (0 : ℝ)<u := by exact_mod_cast hu
  have hvR : (0 : ℝ)<v := by exact_mod_cast hv
  rw [inv_div]
  by_cases h : u≤v
  · rw [Nat.max_eq_right h, Nat.min_eq_left h]
    apply max_eq_right
    rw [div_le_div_iff₀ hvR huR]
    have hR : (u : ℝ)≤v := by exact_mod_cast h
    nlinarith
  · have h' : v≤u := le_of_not_ge h
    rw [Nat.max_eq_left h', Nat.min_eq_right h']
    apply max_eq_left
    rw [div_le_div_iff₀ huR hvR]
    have hR : (v : ℝ)≤u := by exact_mod_cast h'
    nlinarith

private theorem coherent_factor_ge_one (u v s : ℕ) (hu : 0<u) (hv : 0<v) :
    1 ≤ (hcCoherentWarmFactor u v s : ℝ) := by
  rw [hcCoherentWarmFactor_cast, coherent_ratio u v hu hv]
  have hB : (0 : ℝ)<((min u v : ℕ) : ℝ) := by exact_mod_cast (lt_min hu hv)
  apply one_le_pow₀
  exact (one_le_div hB).mpr (by exact_mod_cast ((min_le_left u v).trans (le_max_left u v)))

/-- The same actual source tail at the integer coherent stage length. -/
theorem hcCoherentIntegerStages_tail (n Δ u v epsNum epsDen s : ℕ)
    (hn : 0<n) (hu : 0<u) (hv : 0<v) (hslack : Δ*u<u+v)
    (hnum : 0<epsNum) (hden : 0<epsDen) :
    (n : ℝ)*Real.exp
      (-((1-(Δ : ℝ)*hcFugacityProbability ((u : ℝ)/v))/(n : ℝ))*
        (hcCoherentIntegerStages n Δ u v epsNum epsDen s : ℝ)) ≤
      (((epsNum : ℝ)/epsDen)^2)/(16*(hcCoherentWarmFactor u v s : ℝ)) := by
  let a := (min u v)^s*epsNum^2
  let b := 4*(max u v)^s*epsDen^2
  have hB : 0 < min u v := lt_min hu hv
  have hA : 0 < max u v := lt_of_lt_of_le hu (le_max_left u v)
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have hold := hcIntegerStages_tail n Δ u v a b hn hu hv hslack ha hb
  rw [neg_mul] at hold
  have hstage : hcIntegerStages n Δ u v a b ≤ hcCoherentIntegerStages n Δ u v epsNum epsDen s := by
    unfold hcIntegerStages hcCoherentIntegerStages hcCoherentIntegerTailBits
    have he : 4*n*b=16*n*(max u v)^s*epsDen^2 := by dsimp [b]; ring
    rw [he]
    exact Nat.mul_le_mul_left _ (le_max_right 1 _)
  have hstageR : (hcIntegerStages n Δ u v a b : ℝ) ≤
      (hcCoherentIntegerStages n Δ u v epsNum epsDen s : ℝ) := by exact_mod_cast hstage
  have hrate : 0 ≤ (1-(Δ : ℝ)*hcFugacityProbability ((u : ℝ)/v))/(n : ℝ) := by
    rw [hcIntegerSlack_rate n Δ u v hu hv hslack]
    positivity
  have hexp := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hstageR hrate))
  have htail := (mul_le_mul_of_nonneg_left hexp (by positivity : (0:ℝ)≤n)).trans hold
  calc
    _ ≤ ((a : ℝ)/b)/4 := by simpa only [neg_mul] using htail
    _ = _ := by
      rw [hcCoherentWarmFactor_cast, coherent_ratio u v hu hv, div_pow]
      dsimp [a,b]
      push_cast
      have hAR : ((max u v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hA)
      have hBR : ((min u v : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hB)
      have hdR : (epsDen : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hden)
      push_cast at hAR hBR
      field_simp [hAR, hBR, hdR]
      have hcancel : (min (u : ℝ) (v : ℝ))^s *
          ((min (u : ℝ) (v : ℝ))⁻¹)^s = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hBR, one_pow]
      calc
        _ = ((min (u : ℝ) (v : ℝ))^s * ((min (u : ℝ) (v : ℝ))⁻¹)^s) *
            (max (u : ℝ) (v : ℝ))^s * 16 := by ring
        _ = _ := by rw [hcancel]; ring

theorem hcCoherentIntegerPrecision_error (n Δ u v epsNum epsDen s : ℕ)
    (hnum : 0<epsNum) (hden : 0<epsDen) :
    3 ≤ hcCoherentIntegerPrecision n Δ u v epsNum epsDen s ∧
      (hcCoherentIntegerStages n Δ u v epsNum epsDen s : ℝ)*
        (2/(2^hcCoherentIntegerPrecision n Δ u v epsNum epsDen s : ℝ)) ≤
          ((epsNum : ℝ)/epsDen)/16 := by
  constructor
  · exact le_max_left _ _
  · have hb : 32*hcCoherentIntegerStages n Δ u v epsNum epsDen s*epsDen ≤
        epsNum*2^hcCoherentIntegerPrecision n Δ u v epsNum epsDen s :=
      (controllerCeilLog2Ratio_le_iff _ _ _ hnum).mp (le_max_right _ _)
    have hbR : 32*(hcCoherentIntegerStages n Δ u v epsNum epsDen s : ℝ)*epsDen ≤
        (epsNum : ℝ)*2^hcCoherentIntegerPrecision n Δ u v epsNum epsDen s := by exact_mod_cast hb
    have hdR : (0:ℝ)<epsDen := by exact_mod_cast hden
    rw [div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- The computable coherent controller, with its own actual finite preparation
and native calls, achieves the original rational schedule's 15 epsilon / 32.
The only input conditions are the graph/list contract and rational domain. -/
theorem hcNativeCoherentController_integer_budget {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G)
    (Ls : Fin n → List (Fin n)) (hmem : ∀ v a, a ∈ Ls v ↔ G.Adj v a)
    (hnd : ∀ v, (Ls v).Nodup) (vs : List (Fin n))
    (Δ u v epsNum epsDen : ℕ) (hdeg : ∀ a, G.degree a ≤ Δ)
    (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (hslack : Δ*u < u+v)
    (hnum : 0 < epsNum) (hden : 0 < epsDen) (hsmall : epsNum < epsDen) :
    let s := vs.toFinset.card
    let k := hcCoherentIntegerStages n Δ u v epsNum epsDen s
    let h := hcCoherentIntegerPrecision n Δ u v epsNum epsDen s
    Matrix.traceNorm
      ((hcFullRun (fun _ => hcNativeFiniteQuantumChannel G hn Ls hmem u v h (by
          have := (hcCoherentIntegerPrecision_error n Δ u v epsNum epsDen s hnum hden).1
          omega)) k).map
        (hcNativeCoherentPreparedDensity G Ls hmem hn u (u+v) h k vs) -
          outerProduct (hcRegisterQsample G ((u : ℝ)/v)))/2 ≤
      15*((epsNum : ℝ)/epsDen)/32 := by
  let s := vs.toFinset.card
  let k := hcCoherentIntegerStages n Δ u v epsNum epsDen s
  let h := hcCoherentIntegerPrecision n Δ u v epsNum epsDen s
  let eps := (epsNum : ℝ)/epsDen
  let K : ℝ := hcCoherentWarmFactor u v s
  let t := (n : ℝ)*Real.exp (-((1-(Δ : ℝ)*hcFugacityProbability ((u : ℝ)/v))/(n : ℝ))*(k : ℝ))
  have hp := hcCoherentIntegerPrecision_error n Δ u v epsNum epsDen s hnum hden
  have he := hcNativeCoherent_finite_error G e Ls hmem hnd vs Δ u v h k k hdeg hn hu hv hp.1
  have hK : 1 ≤ K := coherent_factor_ge_one u v s hu hv
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have heps : 0 < eps := div_pos (by exact_mod_cast hnum) (by exact_mod_cast hden)
  have heps1 : eps ≤ 1 := (div_le_one (by exact_mod_cast hden)).mpr (by exact_mod_cast hsmall.le)
  have ht := hcCoherentIntegerStages_tail n Δ u v epsNum epsDen s hn hu hv hslack hnum hden
  change t ≤ eps^2/(16*K) at ht
  have hKt : K*t ≤ eps^2/16 := by
    have ht' := (le_div_iff₀ (by positivity : (0:ℝ)<16*K)).mp ht
    nlinarith
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hts : t ≤ eps/16 := by nlinarith [mul_nonneg heps.le (sub_nonneg.mpr heps1)]
  have hsqrt : Real.sqrt (K*t) ≤ eps/4 := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hpay : (2*(k : ℝ)+3*(k : ℝ))/(2^h : ℝ) ≤ 5*eps/32 := by
    have hp' : (k : ℝ)*(2/(2^h : ℝ)) ≤ eps/16 := hp.2
    calc
      _ = (5/2)*((k : ℝ)*(2/(2^h : ℝ))) := by ring
      _ ≤ (5/2)*(eps/16) := mul_le_mul_of_nonneg_left hp' (by norm_num)
      _ = _ := by ring
  dsimp only
  change Matrix.traceNorm (_-_)/2 ≤ _ at he ⊢
  change Matrix.traceNorm (_-_)/2 ≤ t+Real.sqrt (K*t)+(2*(k : ℝ)+3*(k : ℝ))/(2^h : ℝ) at he
  linarith

end QuantumAlgorithmResearch.CouplingWarmStart
