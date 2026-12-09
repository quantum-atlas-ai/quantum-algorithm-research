module

import QuantumAlgorithmResearch.HamTExtension.Extension
import QuantumAlgorithmResearch.HamTExtension.Residual
import QuantumAlgorithmResearch.HamTExtension.GridGrowth
import QuantumAlgorithmResearch.HamTExtension.Oracle

open HamTExtension
open scoped BigOperators ContDiff Interval Topology Matrix.Norms.L2Operator

namespace S198Consumer

noncomputable section

/-- Independent contract for finite Seeley interpolation and its coefficient envelope. -/
theorem reflection_contract (R j m : ℕ) (hm : m ≤ R) :
    (∑ i ∈ Finset.range (R+1), finiteReflection R i * (-(2 : ℝ)^i)^m) = 1 ∧
    |finiteReflection R j| ≤ 512 * (1/2 : ℝ)^(j*(j+1)/2) ∧
    HasSum (fun i : ℕ => reflectionWeight i * (-(2 : ℝ)^i)^m) 1 :=
  ⟨finite_reflection_moment hm, finite_reflection_decay R j, reflection_moment m⟩

/-- The actual period-two extension retains all data values and matches both endpoint jets. -/
theorem extension_contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (H : ℝ → E) (h : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (periodicExtension H) ∧
    (∀ x : ℝ, periodicExtension H (x+2) = periodicExtension H x) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, periodicExtension H x = H x) ∧
    (∀ m : ℕ, iteratedDeriv m (periodicExtension H) 0 = iteratedDeriv m H 0 ∧
      iteratedDeriv m (periodicExtension H) 1 = iteratedDeriv m H 1 ∧
      iteratedDeriv m (bridge H) 2 = iteratedDeriv m H 0) :=
  ⟨periodic_extension_smooth h, periodic_extension_periodic H, periodic_extension_values H,
    fun m => ⟨periodic_extension_jet h m (by norm_num), periodic_extension_jet h m (by norm_num),
      bridge_left_jet h m⟩⟩

/-- The selected values define the extension even if all outside data are changed. -/
theorem extension_value_only_contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H G : ℝ → E) (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, H x = G x) :
    periodicExtension H = periodicExtension G :=
  periodic_extension_congr h

/-- The physical Fourier clock's first moment at an arbitrary real time. -/
theorem moment_contract {M N : ℕ} [NeZero N] (hM : 0 < M) (hMN : M < N) (s : ℝ) :
    ∑ j : ZMod N, (clockWeight M s j : ℂ) *
      Complex.exp ((↑(Real.pi * (2*(j.val : ℝ)/N-s)) : ℂ) * Complex.I) =
        ((M : ℂ)-1)/M := by
  have h := clock_first_moment hM hMN s
  simp only [clockPoint_eq_exp, clockPosition, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one] at h
  exact h

/-- A non-grid instance with (N=2M). -/
theorem moment_non_grid :
    ∑ j : ZMod 4, (clockWeight 2 (1/3) j : ℂ) * clockPoint (1/3) j = 1/2 := by
  simpa using clock_first_moment (N := 4) (M := 2) (by decide) (by decide) (1/3)

/-- Operator samples and the moving clock produce a finite Hilbert direct-sum residual. -/
theorem residual_contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M N : ℕ} [NeZero N] (hM : 0 < M) (hMN : M < N)
    (K : ℝ → E →L[ℂ] E) (V : ZMod N → E →L[ℂ] E) (s : ℝ) (ψ : E)
    {α δ Λ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hΛ : 0 ≤ Λ) (hψ : ‖ψ‖ ≤ 1)
    (hper : ∀ t, K (t+2) = K t)
    (hLip : ∀ x y, ‖K x - K y‖ ≤ α*Λ*|x-y|)
    (hV : ∀ j, ‖V j - K (2*(j.val : ℝ)/N)‖ ≤ α*δ) :
    ‖(WithLp.toLp 2 (fun j => clockAmplitude M s j • (V j ψ - K s ψ)) :
      PiLp 2 (fun _ : ZMod N => E))‖ ≤ α * (δ + Λ / √(2*(M : ℝ))) :=
  clock_potential_residual hM hMN K V s ψ hα hδ hΛ hψ hper hLip hV

/-- Integrating the transported residual gives a bound proportional to (A=alpha T). -/
theorem integrated_contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : ℕ} {T α δ Λ : ℝ} (hT : 0 ≤ T) (z r : ℝ → E)
    (hd : ∀ t ∈ Set.uIcc 0 T, HasDerivAt z (r t) t)
    (hi : IntervalIntegrable r MeasureTheory.volume 0 T)
    (hr : ∀ t ∈ Set.uIoc 0 T, ‖r t‖ ≤ α*(δ+Λ/√(2*(M : ℝ)))) :
    ‖z T-z 0‖ ≤ (α*T)*(δ+Λ/√(2*(M : ℝ))) :=
  integrated_orbit_error hT z r hd hi hr

/-- The omitted endpoint and the half-open sample norm have exact binomial expressions. -/
theorem gram_contract (J n : ℕ) :
    gramValue J n J = ((J+n).choose n : ℝ) ∧
    (∑ j ∈ Finset.range J, (gramValue J n j)^2) =
      ((2*n).choose n : ℝ) * ((J+n).choose (2*n+1) : ℝ) :=
  ⟨gram_at_right J n, gram_normSq J n⟩

/-- Query lower bound with the precise finite exponential factor and the Gram-derived amplitude. -/
theorem obstruction_contract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {J n q : ℕ} {A ε P m : ℝ} (hn : 0 < n) (hJ : n < J)
    (hA : 0 < A) (hε : 0 < ε) (hε' : ε ≤ 1/4) (hP : 0 < P)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hmax : (coarseProfile J n m)^2 = P)
    (hpeak : ∀ s ∈ Set.Icc (0 : ℝ) 1, (coarseProfile J n s)^2 ≤ P)
    (plus minus : ℕ → E → E) (x y : ℕ → E) (ψ : E) (hψ : ‖ψ‖ = 1)
    (hx : ∀ k, x (k+1) = plus k (x k)) (hy : ∀ k, y (k+1) = minus k (y k))
    (hzero : x 0 = y 0) (hunit : ∀ k, LipschitzWith 1 (plus k))
    (hclose : ∀ k, ‖plus k (y k) - minus k (y k)‖ ≤
      2 * (2*ε/(A*(∫ s in (0 : ℝ)..1, coarseBump J n P s)*P)))
    (hplus : ‖x q - Complex.exp (↑(2*ε) * Complex.I) • ψ‖ ≤ ε)
    (hminus : ‖y q - Complex.exp (↑(-(2*ε)) * Complex.I) • ψ‖ ≤ ε) :
    A * (2*(n : ℝ)+1) / (32*(2*(n : ℝ))^2*J) * Real.exp ((n : ℝ)*(n+1)/J) ≤ (q : ℝ) :=
  coarse_query_obstruction hn hJ hA hε hε' hP hm hmax hpeak
    plus minus x y ψ hψ hx hy hzero hunit hclose hplus hminus

/-- The finite coarse-grid estimate becomes exponential on the S198 growth regime. -/
theorem growth_contract (J n q : ℝ → ℕ) (σ a b C : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (h : ∀ᶠ L in Filter.atTop, 0 < n L ∧ n L < J L ∧
      a*L^((σ+1)/2) ≤ n L ∧ (n L : ℝ) ≤ b*L^((σ+1)/2) ∧ (J L : ℝ) ≤ C*L^σ ∧
      (2*(n L : ℝ)+1)/(32*(2*(n L : ℝ))^2*J L) *
        Real.exp ((n L : ℝ)*(n L+1)/J L) ≤ q L) :
    ∀ᶠ L in Filter.atTop, Real.exp ((a^2/(2*C))*L) ≤ (q L : ℝ) := by
  rw [show a^2/(2*C) = (a^2/C)/2 by ring]
  exact eventually_exponential_queries J n q σ a b C ha hb hC h

/-- The selected coherent pair is Hermitian unitary with the stated operator distance. -/
theorem oracle_contract {J n : ℕ} {A ε P : ℝ} (hJ : n < J)
    (hA : 0 < A) (hε : 0 < ε) (hP : 0 < P)
    (hI : 0 < ∫ s in (0 : ℝ)..1, coarseBump J n P s)
    (hlegal : 2*ε/(A*(∫ s in (0 : ℝ)..1, coarseBump J n P s)*P) ≤ 1) :
    let r := coarseSample J n A ε P
    let U := coherentCompletion r
    let V := coherentCompletion (fun i => -r i)
    U.conjTranspose = U ∧ U.conjTranspose * U = 1 ∧
      V.conjTranspose = V ∧ V.conjTranspose * V = 1 ∧
      ‖U-V‖ ≤ 2*(2*ε/(A*(∫ s in (0 : ℝ)..1, coarseBump J n P s)*P)) :=
  coarse_coherent_pair hJ hA hε hP hI hlegal

end

end S198Consumer

#print axioms HamTExtension.finite_reflection_decay
#print axioms HamTExtension.reflection_moment
#print axioms HamTExtension.reflect_smooth_jet
#print axioms HamTExtension.periodic_extension_smooth
#print axioms HamTExtension.periodic_extension_jet
#print axioms HamTExtension.periodic_extension_congr
#print axioms HamTExtension.periodic_extension_of_representative
#print axioms HamTExtension.clock_first_moment
#print axioms HamTExtension.clock_distance_mean
#print axioms HamTExtension.clock_potential_residual
#print axioms HamTExtension.integrated_orbit_error
#print axioms HamTExtension.gram_summation_by_parts
#print axioms HamTExtension.gram_at_right
#print axioms HamTExtension.gram_normSq
#print axioms HamTExtension.gram_polynomial_degree
#print axioms HamTExtension.coarse_bump_lipschitz
#print axioms HamTExtension.coarse_bump_peak
#print axioms HamTExtension.gridLeverage_exp_lower
#print axioms HamTExtension.coarse_bump_contract
#print axioms HamTExtension.coarse_query_obstruction
#print axioms HamTExtension.eventually_exponential_queries
#print axioms HamTExtension.coarse_coherent_pair
#print axioms S198Consumer.reflection_contract
#print axioms S198Consumer.extension_contract
#print axioms S198Consumer.extension_value_only_contract
#print axioms S198Consumer.moment_contract
#print axioms S198Consumer.moment_non_grid
#print axioms S198Consumer.residual_contract
#print axioms S198Consumer.integrated_contract
#print axioms S198Consumer.gram_contract
#print axioms S198Consumer.obstruction_contract
#print axioms S198Consumer.growth_contract
#print axioms S198Consumer.oracle_contract
