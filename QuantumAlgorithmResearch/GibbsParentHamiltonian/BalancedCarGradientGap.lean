import QuantumAlgorithmResearch.GibbsParentHamiltonian.NonorthogonalCarRecovery
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalDllGap
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalPauliGradient
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates
import Qatlib.Concepts.GibbsSource.SpectralGeom.PhysicalCkgSpectralGap
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourceNonzero
import Qatlib.Concepts.GibbsSource.SpectralGeom.SourcePositiveGap


/-! Squared-gradient recovery with the original physical DLL normalization.
The matrix source, inverse frame, and paired Gibbs gradients remain explicit. -/

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

set_option maxHeartbeats 800000
set_option maxRecDepth 10000

variable {D : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Weighted Cauchy uses one power of the nonnegative row weights. -/
theorem car_weighted_sum_sq (w t : ι → ℝ) (hw : ∀ i, 0≤w i) :
    (∑ i, w i*t i)^2≤(∑ i, w i)*(∑ i, w i*t i^2) := by
  simpa only [Finset.mem_univ] using
    (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r:=fun i => w i*t i) (f:=w) (g:=fun i => w i*t i^2)
      (fun i _ => hw i) (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
      (fun i _ => by ring_nf; exact le_rfl))

/-- Row and column Schur bounds control the complete squared finite sum. -/
theorem car_schur_sq_sum
    (w : ι → κ → ℝ) (t : ι → ℝ) (s : κ → ℝ) (L : ℝ)
    (hw : ∀ i a, 0≤w i a) (hs : ∀ a, 0≤s a)
    (hL : 0≤L) (hcol : ∀ a, ∑ i, w i a≤L)
    (hrow : ∀ i, ∑ a, w i a≤L)
    (hbound : ∀ a, s a≤∑ i, w i a*t i) :
    ∑ a, s a^2≤L^2*∑ i, t i^2 := by
  have hpoint (a : κ) : s a^2≤L*∑ i, w i a*t i^2 := by
    have hsq : s a^2≤(∑ i, w i a*t i)^2 :=
      pow_le_pow_left₀ (hs a) (hbound a) 2
    exact hsq.trans ((car_weighted_sum_sq (fun i => w i a) t (fun i => hw i a)).trans
      (mul_le_mul_of_nonneg_right (hcol a)
        (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i a) (sq_nonneg _)))))
  calc
    ∑ a, s a^2 ≤ ∑ a, L*∑ i, w i a*t i^2 :=
      Finset.sum_le_sum (fun a _ => hpoint a)
    _ = L*∑ i, (∑ a, w i a)*t i^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ L*∑ i, L*t i^2 := by
      apply mul_le_mul_of_nonneg_left _ hL
      exact Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _))
    _ = L^2*∑ i, t i^2 := by rw [← Finset.mul_sum]; ring

/-- The paired norm is nonnegative for every complex input and state. -/
theorem carPairedGradient_nonneg (ρ Y : Operator D)
    (C : ι → Operator D) (u : ι → ℂ) :
    0≤carPairedGradient ρ Y C u := Real.sqrt_nonneg _

/-- Squaring the actual paired norm retains both CAR orientations. -/
theorem carPairedGradient_sq (ρ Y : Operator D)
    (C : ι → Operator D) (u : ι → ℂ) :
    carPairedGradient ρ Y C u^2=
      kmsNorm ρ (carCreation C u*Y-Y*carCreation C u)^2+
        kmsNorm ρ (carAnnihilation C u*Y-Y*carAnnihilation C u)^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The true complex inverse frame gives a global squared-gradient bound. -/
theorem carPairedGradient_frame_sq [DecidableEq ι]
    (C : ι → Operator D) (U A : Matrix ι ι ℂ) (hUA : U*A=1)
    (ρ Y : Operator D) (L : ℝ) (hL : 0≤L)
    (hcol : ∀ a, ∑ i, ‖A i a‖≤L) (hrow : ∀ i, ∑ a, ‖A i a‖≤L) :
    ∑ a, (kmsNorm ρ (C a*Y-Y*C a)^2+
      kmsNorm ρ ((C a)ᴴ*Y-Y*(C a)ᴴ)^2)≤
      L^2*∑ i, carPairedGradient ρ Y C (fun k => U k i)^2 := by
  have h := car_schur_sq_sum (fun i a => ‖A i a‖)
    (fun i => carPairedGradient ρ Y C (fun k => U k i))
    (fun a => Real.sqrt (kmsNorm ρ (C a*Y-Y*C a)^2+
      kmsNorm ρ ((C a)ᴴ*Y-Y*(C a)ᴴ)^2))
    L (fun _ _ => norm_nonneg _) (fun _ => Real.sqrt_nonneg _)
    hL hcol hrow (carPairedGradient_frame C U A hUA ρ Y)
  simpa only [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] using h

/-- The local-frame Schur value gives the exact global coefficient 400/9. -/
theorem carPairedGradient_frame_sq_twenty_thirds [DecidableEq ι]
    (C : ι → Operator D) (U A : Matrix ι ι ℂ) (hUA : U*A=1)
    (ρ Y : Operator D)
    (hcol : ∀ a, ∑ i, ‖A i a‖≤20/3) (hrow : ∀ i, ∑ a, ‖A i a‖≤20/3) :
    ∑ a, (kmsNorm ρ (C a*Y-Y*C a)^2+
      kmsNorm ρ ((C a)ᴴ*Y-Y*(C a)ᴴ)^2)≤
      (400/9:ℝ)*∑ i, carPairedGradient ρ Y C (fun k => U k i)^2 := by
  have h := carPairedGradient_frame_sq C U A hUA ρ Y (20/3) (by norm_num) hcol hrow
  norm_num at h ⊢
  exact h

omit [Fintype ι] in
/-- A rowwise path estimate pays only the specified source interval. -/
theorem car_path_sq_of_coefficients
    (z w : ι → ℝ) (I : Finset ι) (k b σ ell : ℝ)
    (hz : ∀ i, 0≤z i) (hk : 0≤k) (hb : 0≤b) (hσ : 0<σ)
    (hell : 1≤ell) (hcard : (I.card:ℝ)≤2*ell)
    (hw : ∀ i∈I, w i≤38*b*ell/σ)
    (hpath : k≤∑ i∈I, w i*z i) :
    k^2≤(2^12*b^2*ell^3/σ^2)*∑ i∈I, z i^2 := by
  have hbound : k≤(38*b*ell/σ)*∑ i∈I, z i := by
    apply hpath.trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_right (hw i hi) (hz i))
  have hfactor : 0≤38*b*ell/σ := by positivity
  have hsum : 0≤∑ i∈I, z i := Finset.sum_nonneg (fun i _ => hz i)
  have hsq := pow_le_pow_left₀ hk hbound 2
  have hc := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ : ι => (1:ℝ)) z
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  have hc' : (∑ i∈I, z i)^2≤2*ell*∑ i∈I, z i^2 :=
    hc.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
  have hp := mul_le_mul_of_nonneg_left hc' (sq_nonneg (38*b*ell/σ))
  have hs : 0≤∑ i∈I, z i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  calc
    k^2 ≤ (38*b*ell/σ)^2*(∑ i∈I, z i)^2 := by simpa only [mul_pow] using hsq
    _ ≤ (38*b*ell/σ)^2*(2*ell*∑ i∈I, z i^2) := hp
    _ = (2888*b^2*ell^3/σ^2)*∑ i∈I, z i^2 := by ring
    _ ≤ (2^12*b^2*ell^3/σ^2)*∑ i∈I, z i^2 := by
      have hpos : 0≤b^2*ell^3/σ^2*∑ i∈I, z i^2 := by positivity
      have hc : (2888:ℝ)≤2^12 := by norm_num
      have h := mul_le_mul_of_nonneg_right hc hpos
      convert h using 1 <;> ring

/-- Finite path cubes are summed before applying the complete source budget. -/
theorem car_path_sq_sum
    (k ell : ι → ℝ) (z : κ → ℝ) (I : ι → Finset κ)
    (Q N Z : ℝ) (hQ : 0≤Q)
    (hrows : ∀ i, k i^2≤Q*(ell i)^3*∑ p∈I i, z p^2)
    (hell : ∀ i, 0≤ell i) (hcount : ∑ i, (ell i)^3≤N^4)
    (hz : ∑ p, z p^2≤Z) :
    ∑ i, k i^2≤Q*N^4*Z := by
  have hZ : 0≤Z := (Finset.sum_nonneg (fun p _ => sq_nonneg (z p))).trans hz
  calc
    ∑ i, k i^2 ≤ ∑ i, Q*(ell i)^3*∑ p∈I i, z p^2 :=
      Finset.sum_le_sum (fun i _ => hrows i)
    _ ≤ ∑ i, Q*(ell i)^3*Z := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hQ (pow_nonneg (hell i) 3))
      exact (Finset.sum_le_univ_sum_of_nonneg (fun p => sq_nonneg (z p))).trans hz
    _ = Q*(∑ i, (ell i)^3)*Z := by simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ ≤ Q*N^4*Z := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcount hQ) hZ

/-- Squared paired transport separates the anchor and quadratic row costs. -/
theorem car_transport_sq_sum
    (t k : ι → ℝ) (A M : ℝ)
    (ht : ∀ i, 0≤t i)
    (htransport : ∀ i, t i≤2*A+Real.sqrt 2*M*k i) :
    ∑ i, t i^2≤8*(Fintype.card ι:ℝ)*A^2+4*M^2*∑ i, k i^2 := by
  have hpoint (i : ι) : t i^2≤8*A^2+4*M^2*(k i)^2 := by
    have h := pow_le_pow_left₀ (ht i) (htransport i) 2
    have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have hy := sq_nonneg (2*A-Real.sqrt 2*M*k i)
    nlinarith only [h, hs, hy]
  calc
    ∑ i, t i^2 ≤ ∑ i, (8*A^2+4*M^2*(k i)^2) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring


/-- The complete unnormalized source gradient is a sum over all three axes. -/
noncomputable def carSourceGradientSq {n : ℕ} (ρ : Operator D)
    (Q : Fin n × Fin 3 → Operator D) (Y : Operator D) : ℝ :=
  ∑ p, kmsNorm ρ (Q p*Y-Y*Q p)^2

noncomputable def carSourceGradient {n : ℕ} (ρ : Operator D)
    (Q : Fin n × Fin 3 → Operator D) (Y : Operator D) : ℝ :=
  Real.sqrt (carSourceGradientSq ρ Q Y)

noncomputable def carLongitudinalGradient {n : ℕ} (ρ : Operator D)
    (Q : Fin n × Fin 3 → Operator D) (Y : Operator D) (i : Fin n) : ℝ :=
  kmsNorm ρ (Q (i,2)*Y-Y*Q (i,2))

theorem carSourceGradient_nonneg {n : ℕ} (ρ : Operator D)
    (Q : Fin n × Fin 3 → Operator D) (Y : Operator D) :
    0≤carSourceGradient ρ Q Y := Real.sqrt_nonneg _

theorem carSourceGradient_sq {n : ℕ} (ρ : Operator D)
    (Q : Fin n × Fin 3 → Operator D) (Y : Operator D) :
    carSourceGradient ρ Q Y^2=carSourceGradientSq ρ Q Y :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem carLongitudinalGradient_sq_sum {n : ℕ} (ρ : Operator D)
    (Q : Fin n × Fin 3 → Operator D) (Y : Operator D) :
    ∑ i, carLongitudinalGradient ρ Q Y i^2≤carSourceGradient ρ Q Y^2 := by
  rw [carSourceGradient_sq]
  unfold carSourceGradientSq
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  change kmsNorm ρ (Q (i,2)*Y-Y*Q (i,2))^2≤
    ∑ a : Fin 3, kmsNorm ρ (Q (i,a)*Y-Y*Q (i,a))^2
  exact Finset.single_le_sum
    (f:=fun a : Fin 3 => kmsNorm ρ (Q (i,a)*Y-Y*Q (i,a))^2)
    (fun a _ => sq_nonneg _) (Finset.mem_univ (2 : Fin 3))

theorem carLongitudinalGradient_le_source {n : ℕ} (ρ : Operator D)
    (Q : Fin n × Fin 3 → Operator D) (Y : Operator D) (i : Fin n) :
    carLongitudinalGradient ρ Q Y i≤carSourceGradient ρ Q Y := by
  have hsingle : carLongitudinalGradient ρ Q Y i^2≤
      ∑ j, carLongitudinalGradient ρ Q Y j^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hs := carLongitudinalGradient_sq_sum ρ Q Y
  have hz : 0≤carLongitudinalGradient ρ Q Y i := Real.sqrt_nonneg _
  have hS := carSourceGradient_nonneg ρ Q Y
  nlinarith

/-- The source sum is the same physical Pauli gradient used by the DLL parent. -/
theorem carSourceGradientSq_physical {n : ℕ}
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    carSourceGradientSq (hermGibbs H hH β)
      (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y=
      physicalPauliFilteredGradient n H hH β Y := by
  unfold carSourceGradientSq physicalPauliFilteredGradient
  simp_rw [kmsNorm_sq_eq_kmsInner_re_source]

/-- Actual raw seed and number costs retain the paired coefficient six. -/
theorem carPairedGradient_number_seed_paid [DecidableEq ι]
    (C : ι → Operator D) (hC : SourceCarRelations C)
    (ρ Y : Operator D) (u f : ι → ℂ) (b S : ℝ)
    (hN : KmsCommutatorBound ρ (carQuadratic C u u) 2)
    (hc : KmsCommutatorBound ρ (carCreation C f) (3*Real.sqrt 2))
    (ha : KmsCommutatorBound ρ (carAnnihilation C f) (3*Real.sqrt 2))
    (hseed : carPairedGradient ρ Y C f≤8*S)
    (hnumber : kmsNorm ρ (carQuadratic C u u*Y-Y*carQuadratic C u u)≤b*S) :
    ‖carPairing u f‖*carPairedGradient ρ Y C u≤(16+6*b)*S := by
  have h := carPairedGradient_number_seed C hC ρ Y u f 2 (3*Real.sqrt 2)
    (by norm_num) (by positivity) hN hc ha
  have hs : Real.sqrt 2*(3*Real.sqrt 2)=6 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  rw [hs] at h
  linarith only [h,hseed,hnumber]

/-- A scalar overlap floor divides the raw paired seed exactly once. -/
theorem car_seed_anchor_bound
    (q t η b S : ℝ) (ht : 0≤t) (hη : 0<η) (hηq : η≤q)
    (hpaid : q*t≤(16+6*b)*S) :
    t≤((16+6*b)/η)*S := by
  have h := (mul_le_mul_of_nonneg_right hηq ht).trans hpaid
  have h' : t≤((16+6*b)*S)/η := (le_div_iff₀ hη).mpr (by simpa only [mul_comm] using h)
  simpa only [div_mul_eq_mul_div] using h'

/-- The frame-selected anchor pays the historical square-root size factor. -/
theorem car_seed_anchor_sqrt_size
    (N q t δ b S : ℝ) (hN : 0<N) (hb : 5≤b)
    (hδ : 0<δ) (hS : 0≤S) (ht : 0≤t)
    (hq : 3*δ/(20*Real.sqrt N)≤q)
    (hpaid : q*t≤(16+6*b)*S) :
    t≤64*b*Real.sqrt N/δ*S := by
  have hr : 0<Real.sqrt N := Real.sqrt_pos.mpr hN
  have hη : 0<3*δ/(20*Real.sqrt N) := by positivity
  have h := car_seed_anchor_bound q t _ b S ht hη hq hpaid
  have hb' : (20/3:ℝ)*(16+6*b)≤64*b := by linarith only [hb]
  calc
    t ≤ ((16+6*b)/(3*δ/(20*Real.sqrt N)))*S := h
    _ = ((20/3:ℝ)*(16+6*b))*(Real.sqrt N/δ)*S := by field_simp
    _ ≤ (64*b)*(Real.sqrt N/δ)*S :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb' (by positivity)) hS
    _ = _ := by ring

/-- A boundary overlap floor gives a size-independent raw anchor cost. -/
theorem car_seed_anchor_fixed
    (q t δ b S : ℝ) (hb : 5≤b) (hδ : 0<δ) (hS : 0≤S) (ht : 0≤t)
    (hq : 3*δ/5≤q) (hpaid : q*t≤(16+6*b)*S) :
    t≤16*b/δ*S := by
  have h := car_seed_anchor_bound q t _ b S ht (by positivity) hq hpaid
  have hb' : (5/3:ℝ)*(16+6*b)≤16*b := by linarith only [hb]
  calc
    t ≤ ((16+6*b)/(3*δ/5))*S := h
    _ = ((5/3:ℝ)*(16+6*b))/δ*S := by ring
    _ ≤ (16*b)/δ*S :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb' hδ.le) hS

/-- The transport coefficient is retained before any temperature specialization. -/
theorem car_transport_sq_sum_parametric
    (t k : ι → ℝ) (κ A M : ℝ) (ht : ∀ i, 0≤t i)
    (htransport : ∀ i, t i≤κ*A+Real.sqrt 2*M*k i) :
    ∑ i, t i^2≤2*κ^2*(Fintype.card ι:ℝ)*A^2+4*M^2*∑ i, k i^2 := by
  have hpoint (i : ι) : t i^2≤2*κ^2*A^2+4*M^2*(k i)^2 := by
    have h := pow_le_pow_left₀ (ht i) (htransport i) 2
    have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have hy := sq_nonneg (κ*A-Real.sqrt 2*M*k i)
    have hp : (Real.sqrt 2*M*k i)^2=2*M^2*(k i)^2 := by
      rw [mul_pow, mul_pow, hs]
    nlinarith only [h, hp, hy]
  calc
    ∑ i, t i^2 ≤ ∑ i, (2*κ^2*A^2+4*M^2*(k i)^2) :=
      Finset.sum_le_sum (fun i _ => hpoint i)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring


/-- Analytic inputs are concrete source costs and all-input commutator bounds
in one fixed Gibbs metric. The global CAR recovery and physical gap are derived. -/
structure CarAnchorSourceData {n : ℕ}
    (ρ : Operator D) (Q : Fin n × Fin 3 → Operator D)
    (C : Fin n → Operator D) (U A : Matrix (Fin n) (Fin n) ℂ)
    (b κ M η : ℝ) where
  car : SourceCarRelations C
  inverse : U*A=1
  frame_col : ∀ a, ∑ i, ‖A i a‖≤20/3
  frame_row : ∀ i, ∑ a, ‖A i a‖≤20/3
  unit : ∀ i, carPairing (fun k => U k i) (fun k => U k i)=1
  anchor : Fin n → Fin n
  seed : Fin n → Fin n → ℂ
  overlap : ∀ i, η≤‖carPairing (fun k => U k (anchor i)) (seed i)‖
  number_norm : ∀ i, KmsCommutatorBound ρ
    (carQuadratic C (fun k => U k i) (fun k => U k i)) 2
  quadratic_forward : ∀ i, KmsCommutatorBound ρ
    (carQuadratic C (fun k => U k i) (fun k => U k (anchor i))) κ
  quadratic_reverse : ∀ i, KmsCommutatorBound ρ
    (carQuadratic C (fun k => U k (anchor i)) (fun k => U k i)) κ
  linear_create : ∀ i, KmsCommutatorBound ρ
    (carCreation C (fun k => U k (anchor i))) (Real.sqrt 2*M)
  linear_annihilate : ∀ i, KmsCommutatorBound ρ
    (carAnnihilation C (fun k => U k (anchor i))) (Real.sqrt 2*M)
  seed_create : ∀ i, KmsCommutatorBound ρ (carCreation C (seed i)) (3*Real.sqrt 2)
  seed_annihilate : ∀ i, KmsCommutatorBound ρ (carAnnihilation C (seed i)) (3*Real.sqrt 2)
  number_paid : ∀ Y i, kmsNorm ρ
    (carQuadratic C (fun k => U k i) (fun k => U k i)*Y-
      Y*carQuadratic C (fun k => U k i) (fun k => U k i))≤
      b*carLongitudinalGradient ρ Q Y i
  seed_paid : ∀ Y i, carPairedGradient ρ Y C (seed i)≤8*carSourceGradient ρ Q Y

namespace CarAnchorSourceData

variable {n : ℕ} {ρ : Operator D} {Q : Fin n × Fin 3 → Operator D}
  {C : Fin n → Operator D} {U A : Matrix (Fin n) (Fin n) ℂ}
  {b κ M η : ℝ}

/-- An anchor has zero transport budget. Its number gradient remains paid. -/
noncomputable def transportGradient
    (d : CarAnchorSourceData ρ Q C U A b κ M η) (Y : Operator D) (i : Fin n) : ℝ :=
  if i=d.anchor i then 0 else Real.sqrt
    (kmsNorm ρ (carQuadratic C (fun k => U k i) (fun k => U k (d.anchor i))*Y-
      Y*carQuadratic C (fun k => U k i) (fun k => U k (d.anchor i)))^2+
    kmsNorm ρ (carQuadratic C (fun k => U k (d.anchor i)) (fun k => U k i)*Y-
      Y*carQuadratic C (fun k => U k (d.anchor i)) (fun k => U k i))^2)

theorem transportGradient_nonneg
    (d : CarAnchorSourceData ρ Q C U A b κ M η) (Y : Operator D) (i : Fin n) :
    0≤d.transportGradient Y i := by
  unfold transportGradient
  split
  · exact le_rfl
  · exact Real.sqrt_nonneg _

theorem raw_anchor_paid
    (d : CarAnchorSourceData ρ Q C U A b κ M η) (hb : 0≤b)
    (Y : Operator D) (i : Fin n) :
    ‖carPairing (fun k => U k (d.anchor i)) (d.seed i)‖*
        carPairedGradient ρ Y C (fun k => U k (d.anchor i))≤
      (16+6*b)*carSourceGradient ρ Q Y := by
  apply carPairedGradient_number_seed_paid C d.car ρ Y _ (d.seed i) b _
    (d.number_norm _) (d.seed_create i) (d.seed_annihilate i) (d.seed_paid Y i)
  exact (d.number_paid Y _).trans
    (mul_le_mul_of_nonneg_left (carLongitudinalGradient_le_source ρ Q Y _) hb)

theorem anchor_gradient
    (d : CarAnchorSourceData ρ Q C U A b κ M η) (hb : 0≤b) (hη : 0<η)
    (Y : Operator D) (i : Fin n) :
    carPairedGradient ρ Y C (fun k => U k (d.anchor i))≤
      ((16+6*b)/η)*carSourceGradient ρ Q Y :=
  car_seed_anchor_bound _ _ η b _ (carPairedGradient_nonneg _ _ _ _) hη
    (d.overlap i) (d.raw_anchor_paid hb Y i)

theorem mode_transport
    (d : CarAnchorSourceData ρ Q C U A b κ M η) (hκ : 1≤κ) (hM : 0≤M)
    (Y : Operator D) (i : Fin n) :
    carPairedGradient ρ Y C (fun k => U k i)≤
      κ*carPairedGradient ρ Y C (fun k => U k (d.anchor i))+
        Real.sqrt 2*M*d.transportGradient Y i := by
  by_cases hi : i=d.anchor i
  · rw [transportGradient, if_pos hi]
    have h := mul_le_mul_of_nonneg_right hκ
      (carPairedGradient_nonneg ρ Y C (fun k => U k i))
    simpa only [← hi, mul_zero, add_zero, one_mul] using h
  · rw [transportGradient, if_neg hi]
    exact carPairedGradient_anchor_transport C d.car ρ Y _ _
      (d.unit _) κ (Real.sqrt 2*M) (by linarith only [hκ]) (by positivity)
      (d.quadratic_forward i) (d.quadratic_reverse i) (d.linear_create i) (d.linear_annihilate i)

/-- A generic path budget is combined with the actual raw seed and CAR identities. -/
theorem mode_sq_recovery
    (d : CarAnchorSourceData ρ Q C U A b κ M η)
    (hb : 0≤b) (hη : 0<η) (hκ : 1≤κ) (hM : 0≤M)
    (A₀ K : ℝ) (hA : (16+6*b)/η≤A₀)
    (Y : Operator D)
    (hpath : ∑ i, d.transportGradient Y i^2≤K*carSourceGradient ρ Q Y^2) :
    ∑ i, carPairedGradient ρ Y C (fun k => U k i)^2≤
      (2*κ^2*(n:ℝ)*A₀^2+4*M^2*K)*carSourceGradient ρ Q Y^2 := by
  have hanchor (i : Fin n) :
      carPairedGradient ρ Y C (fun k => U k (d.anchor i))≤A₀*carSourceGradient ρ Q Y :=
    (d.anchor_gradient hb hη Y i).trans
      (mul_le_mul_of_nonneg_right hA (carSourceGradient_nonneg _ _ _))
  have htransport (i : Fin n) :
      carPairedGradient ρ Y C (fun k => U k i)≤
      κ*(A₀*carSourceGradient ρ Q Y)+Real.sqrt 2*M*d.transportGradient Y i :=
    (d.mode_transport hκ hM Y i).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hanchor i)
        (by linarith only [hκ])) (le_refl _))
  have h := car_transport_sq_sum_parametric
    (fun i => carPairedGradient ρ Y C (fun k => U k i))
    (d.transportGradient Y) κ (A₀*carSourceGradient ρ Q Y) M
    (fun _ => carPairedGradient_nonneg _ _ _ _) htransport
  simp only [Fintype.card_fin] at h
  have hp := mul_le_mul_of_nonneg_left hpath
    (show 0≤4*M^2 by positivity)
  nlinarith only [h,hp]

/-- The global coordinate recovery uses both row and column inverse-frame masses. -/
theorem bare_sq_recovery
    (d : CarAnchorSourceData ρ Q C U A b κ M η)
    (hb : 0≤b) (hη : 0<η) (hκ : 1≤κ) (hM : 0≤M)
    (A₀ K : ℝ) (hA : (16+6*b)/η≤A₀)
    (Y : Operator D)
    (hpath : ∑ i, d.transportGradient Y i^2≤K*carSourceGradient ρ Q Y^2) :
    ∑ a, (kmsNorm ρ (C a*Y-Y*C a)^2+kmsNorm ρ ((C a)ᴴ*Y-Y*(C a)ᴴ)^2)≤
      ((400/9:ℝ)*(2*κ^2*(n:ℝ)*A₀^2+4*M^2*K))*carSourceGradient ρ Q Y^2 := by
  have hf := carPairedGradient_frame_sq_twenty_thirds C U A d.inverse ρ Y d.frame_col d.frame_row
  have hm := d.mode_sq_recovery hb hη hκ hM A₀ K hA Y hpath
  exact hf.trans ((mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤400/9)).trans_eq (by ring))

end CarAnchorSourceData


/-- Every path has at most the number of sites, so its finite cubic sum is paid. -/
theorem car_path_length_cube_sum {n : ℕ} (ell : Fin n → ℕ)
    (hell : ∀ i, ell i≤n) :
    ∑ i, (ell i:ℝ)^3≤(n:ℝ)^4 := by
  calc
    ∑ i, (ell i:ℝ)^3 ≤ ∑ _i : Fin n, (n:ℝ)^3 := by
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast hell i) 3
    _ = (n:ℝ)^4 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- The path certificate supplies local linear coefficients for actual quadratic
commutators. Its finite cubic and squared budgets are derived below. -/
structure CarPathSourceData
    {n : ℕ} {ρ : Operator D} {Q : Fin n × Fin 3 → Operator D}
    {C : Fin n → Operator D} {U A : Matrix (Fin n) (Fin n) ℂ}
    {b κ M η : ℝ} (d : CarAnchorSourceData ρ Q C U A b κ M η) (σ : ℝ) where
  length : Fin n → ℕ
  length_pos : ∀ i, 1≤length i
  length_le : ∀ i, length i≤n
  interval : Fin n → Finset (Fin n)
  card_le : ∀ i, ((interval i).card:ℝ)≤2*(length i:ℝ)
  coefficient : Fin n → Fin n → ℝ
  coefficient_le : ∀ i, ∀ p∈interval i, coefficient i p≤38*b*(length i:ℝ)/σ
  paid : ∀ Y i, d.transportGradient Y i≤
    ∑ p∈interval i, coefficient i p*carLongitudinalGradient ρ Q Y p

namespace CarPathSourceData

variable {n : ℕ} {ρ : Operator D} {Q : Fin n × Fin 3 → Operator D}
  {C : Fin n → Operator D} {U A : Matrix (Fin n) (Fin n) ℂ}
  {b κ M η σ : ℝ} {d : CarAnchorSourceData ρ Q C U A b κ M η}

/-- Squaring each local row retains its specified source interval. -/
theorem row_sq (p : CarPathSourceData d σ) (hb : 0≤b) (hσ : 0<σ)
    (Y : Operator D) (i : Fin n) :
    d.transportGradient Y i^2≤
      (2^12*b^2/σ^2)*(p.length i:ℝ)^3*
        ∑ a∈p.interval i, carLongitudinalGradient ρ Q Y a^2 := by
  have h := car_path_sq_of_coefficients
    (carLongitudinalGradient ρ Q Y) (p.coefficient i) (p.interval i)
    (d.transportGradient Y i) b σ (p.length i:ℝ)
    (fun _ => Real.sqrt_nonneg _) (d.transportGradient_nonneg Y i) hb hσ
    (by exact_mod_cast p.length_pos i) (p.card_le i) (p.coefficient_le i) (p.paid Y i)
  convert h using 1; ring

/-- The complete path square budget follows from local coefficients and the
actual longitudinal subset of all three physical source axes. -/
theorem sum_sq (p : CarPathSourceData d σ) (hb : 0≤b) (hσ : 0<σ)
    (Y : Operator D) :
    ∑ i, d.transportGradient Y i^2≤
      (2^12*b^2*(n:ℝ)^4/σ^2)*carSourceGradient ρ Q Y^2 := by
  have h := car_path_sq_sum (d.transportGradient Y) (fun i => (p.length i:ℝ))
    (carLongitudinalGradient ρ Q Y) p.interval (2^12*b^2/σ^2)
    (n:ℝ) (carSourceGradient ρ Q Y^2) (by positivity)
    (p.row_sq hb hσ Y) (fun _ => Nat.cast_nonneg _)
    (car_path_length_cube_sum p.length p.length_le)
    (carLongitudinalGradient_sq_sum ρ Q Y)
  convert h using 1; ring

end CarPathSourceData

private theorem car_hsInner_zero_right (X : Operator D) : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X 0=0 := by
  simp [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner]

/-- A positive form bound derives the scalar kernel of the same linear map. -/
theorem car_source_kernel_of_formGap
    (L : Operator D →ₗ[ℂ] Operator D) (W : Operator D)
    (hW : L W=0) (γ : ℝ) (hγ : 0<γ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (fun X => (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re) W γ)
    (X : Operator D) (hX : L X=0) : ∃ c : ℂ, X=c • W := by
  by_cases hW0 : W=0
  · have h := hgap X
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar, hW0, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_zero_left, Complex.normSq_zero, zero_div,
      sub_zero, hX, car_hsInner_zero_right, Complex.zero_re] at h
    have hzero : X=0 := by
      by_contra hx
      exact (not_lt_of_ge h) (mul_pos hγ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos hx))
    exact ⟨0, by simp [hzero]⟩
  · let c := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner W X/Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner W W
    let Z := X-c • W
    have hWW : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner W W≠0 := by
      intro hz
      have h := Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos hW0
      rw [hz] at h
      exact (lt_irrefl 0) h
    have horth : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner W Z=0 := by
      dsimp only [Z,c]
      rw [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_sub_right, Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_smul_right, div_mul_cancel₀ _ hWW, sub_self]
    have hLZ : L Z=0 := by simp only [Z,map_sub,map_smul,hX,hW,smul_zero,sub_self]
    have h := hgap Z
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar,horth,Complex.normSq_zero,zero_div,sub_zero,
      hLZ,car_hsInner_zero_right,Complex.zero_re] at h
    have hzero : Z=0 := by
      by_contra hz
      exact (not_lt_of_ge h) (mul_pos hγ (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner_self_pos hz))
    exact ⟨c, sub_eq_zero.mp hzero⟩

/-- The actual minimum positive DLL eigenvalue consumes the derived form floor. -/
theorem physicalDllPlainPositiveGap_ge_formGap
    {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β γ : ℝ)
    (hγ : 0<γ)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) γ) :
    γ≤physicalLocalPauliDllPlainPositiveGap n H hH β := by
  let L := physicalDllPlainParentOp H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  let hL := physicalDllPlainParentOp_selfAdjoint H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  let W := CFC.sqrt (hermGibbs H hH β)
  have hLW : L W=0 := physicalDllPlainParentOp_gibbsRoot H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
  have hgap' : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (fun X => (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re) W γ := by
    intro X
    simpa only [L,W,← physicalDllPlainEnergy_eq_parentOp] using hgap X
  have hker := car_source_kernel_of_formGap L W hLW γ hγ hgap'
  have hne := Qatlib.Concepts.GibbsSource.SpectralGeom.sourceMap_ne_zero_of_kernel_scalar_line (one_lt_localPauliDimension hn) L W hker
  have hspec := Qatlib.Concepts.GibbsSource.SpectralGeom.sourcePositiveSpectrum_nonempty_of_nonneg_ne_zero L hL
    (physicalDllPlainParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)) hne
  apply Qatlib.Concepts.GibbsSource.SpectralGeom.le_sourcePositiveGap L hL hspec γ
  intro i hi
  exact Qatlib.Concepts.GibbsSource.SpectralGeom.eigenvalue_ge_source_formGap L hL (fun X => (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X (L X)).re)
    (fun _ => rfl) W hLW γ _ hgap' (ne_of_gt hi)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator L hL i) (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_ne_zero L hL i)
    (Qatlib.Concepts.GibbsSource.SpectralGeom.sourceEigenoperator_apply L hL i)

/-- Primitive CAR, source, overlap, frame, and path estimates recover the original
physical form. The CAR Poincaré inequality is the remaining analytic spectral input. -/
theorem physicalDllPlain_formGap_of_carAnchorSource
    {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (C : Fin n → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (U A : Matrix (Fin n) (Fin n) ℂ) (b κ M η A₀ K B : ℝ)
    (d : CarAnchorSourceData (hermGibbs H hH β)
      (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
      C U A b κ M η)
    (hb : 0≤b) (hη : 0<η) (hκ : 1≤κ) (hM : 0≤M)
    (hA : (16+6*b)/η≤A₀) (hB : 0<B)
    (hbudget : (400/9:ℝ)*(2*κ^2*(n:ℝ)*A₀^2+4*M^2*K)≤B)
    (hpath : ∀ Y, ∑ i, d.transportGradient Y i^2≤
      K*carSourceGradient (hermGibbs H hH β)
        (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y^2)
    (hcar : ∀ Y, 2*Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β))
      (thermalSandwich (hermGibbs H hH β) Y)≤
      ∑ a, (kmsNorm (hermGibbs H hH β) (C a*Y-Y*C a)^2+
        kmsNorm (hermGibbs H hH β) ((C a)ᴴ*Y-Y*(C a)ᴴ)^2)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (1/(3*(n:ℝ)*B)) := by
  intro X
  obtain ⟨Y, rfl⟩ := thermalSandwich_surjective (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β) X
  have h := (hcar Y).trans ((d.bare_sq_recovery hb hη hκ hM A₀ K hA Y (hpath Y)).trans
    (mul_le_mul_of_nonneg_right hbudget (sq_nonneg _)))
  rw [carSourceGradient_sq, carSourceGradientSq_physical] at h
  rw [physicalDllPlainEnergy_eq_filteredGradient hn H hH β Y]
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, one_mul]
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<3*(n:ℝ)*B)
    (by positivity : (0:ℝ)<6*(n:ℝ))).mpr
  have hmul := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤3*(n:ℝ) by positivity)
  nlinarith only [hmul]

/-- The same primitive data give the actual minimum positive eigenvalue of the
full normalized local-Pauli DLL parent. -/
theorem physicalDllPlain_positiveGap_of_carAnchorSource
    {n : ℕ} (hn : 0<n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (C : Fin n → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (U A : Matrix (Fin n) (Fin n) ℂ) (b κ M η A₀ K B : ℝ)
    (d : CarAnchorSourceData (hermGibbs H hH β)
      (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
      C U A b κ M η)
    (hb : 0≤b) (hη : 0<η) (hκ : 1≤κ) (hM : 0≤M)
    (hA : (16+6*b)/η≤A₀) (hB : 0<B)
    (hbudget : (400/9:ℝ)*(2*κ^2*(n:ℝ)*A₀^2+4*M^2*K)≤B)
    (hpath : ∀ Y, ∑ i, d.transportGradient Y i^2≤
      K*carSourceGradient (hermGibbs H hH β)
        (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y^2)
    (hcar : ∀ Y, 2*Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β))
      (thermalSandwich (hermGibbs H hH β) Y)≤
      ∑ a, (kmsNorm (hermGibbs H hH β) (C a*Y-Y*C a)^2+
        kmsNorm (hermGibbs H hH β) ((C a)ᴴ*Y-Y*(C a)ᴴ)^2)) :
    1/(3*(n:ℝ)*B)≤physicalLocalPauliDllPlainPositiveGap n H hH β := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  exact physicalDllPlainPositiveGap_ge_formGap hn H hH β _ (by positivity)
    (physicalDllPlain_formGap_of_carAnchorSource hn H hH β C U A b κ M η A₀ K B
      d hb hη hκ hM hA hB hbudget hpath hcar)

/-- The square-root anchor and finite path square budget give the n^4 recovery
coefficient before the original physical 1/(6n) factor is applied. -/
theorem car_n5_square_budget
    (b σ δ M N : ℝ) (hN : 2≤N) (hσ : 0<σ) (hσ1 : σ≤1)
    (hδ : 0<δ) (hδ1 : δ≤1) (hM : 1≤M) :
    (400/9:ℝ)*(8*N*(64*b*Real.sqrt N/δ)^2+
      4*M^2*(2^12*b^2*N^4/σ^2))≤
      (400/3:ℝ)*2^13*b^2*M^2*N^4/(σ^2*δ^2) := by
  have hN0 : 0≤N := by linarith only [hN]
  have hN2 : 4≤N^2 := by nlinarith only [hN, sq_nonneg (N-2)]
  have hσ2 : σ^2≤1 := by nlinarith only [hσ,hσ1,sq_nonneg (σ-1)]
  have hδ2 : δ^2≤1 := by nlinarith only [hδ,hδ1,sq_nonneg (δ-1)]
  have hM2 : 1≤M^2 := by nlinarith only [hM,sq_nonneg (M-1)]
  have hcore : 4*N^2*σ^2≤M^2*N^4 := by
    calc
      4*N^2*σ^2 ≤ 4*N^2 := by nlinarith only
        [mul_le_mul_of_nonneg_left hσ2 (show 0≤4*N^2 by positivity)]
      _ ≤ N^4 := by nlinarith only [mul_le_mul_of_nonneg_right hN2 (sq_nonneg N)]
      _ ≤ M^2*N^4 := by nlinarith only
        [mul_le_mul_of_nonneg_right hM2 (pow_nonneg hN0 4)]
  have hanchor :
      8*N*(64*b*Real.sqrt N/δ)^2≤2^13*b^2*M^2*N^4/(σ^2*δ^2) := by
    have heq : 8*N*(64*b*Real.sqrt N/δ)^2=32768*b^2*N^2/δ^2 := by
      rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hN0]
      ring
    rw [heq]
    apply (div_le_div_iff₀ (sq_pos_of_pos hδ) (by positivity : 0<σ^2*δ^2)).mpr
    have hmul := mul_le_mul_of_nonneg_left hcore
      (show 0≤8192*b^2*δ^2 by positivity)
    nlinarith only [hmul]
  have hpath :
      4*M^2*(2^12*b^2*N^4/σ^2)≤2^14*b^2*M^2*N^4/(σ^2*δ^2) := by
    have heq : 4*M^2*(2^12*b^2*N^4/σ^2)=2^14*b^2*M^2*N^4/σ^2 := by ring
    rw [heq]
    apply (div_le_div_iff₀ (sq_pos_of_pos hσ) (by positivity : 0<σ^2*δ^2)).mpr
    have hmul := mul_le_mul_of_nonneg_left hδ2
      (show 0≤2^14*b^2*M^2*N^4*σ^2 by positivity)
    nlinarith only [hmul]
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hanchor hpath)
    (show (0:ℝ)≤400/9 by norm_num)
  convert hsum using 1; ring

/-- Substituting b=2^38 retains an exact dyadic n^4 square budget. -/
theorem car_n5_square_budget_dyadic
    (σ δ M N : ℝ) (hN : 2≤N) (hσ : 0<σ) (hσ1 : σ≤1)
    (hδ : 0<δ) (hδ1 : δ≤1) (hM : 1≤M) :
    (400/9:ℝ)*(8*N*(64*2^38*Real.sqrt N/δ)^2+
      4*M^2*(2^12*(2^38)^2*N^4/σ^2))≤
      2^98*M^2*N^4/(3*σ^2*δ^2) := by
  apply (car_n5_square_budget (2^38) σ δ M N hN hσ hσ1 hδ hδ1 hM).trans
  have hnum : (400/3:ℝ)*2^13*(2^38)^2≤2^98/3 := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hnum
    (show 0≤M^2*N^4/(σ^2*δ^2) by positivity)
  convert hmul using 1 <;> ring

/-- The scalar seed division uses the same square-root size as the analytic
overlap estimate, with no independent anchor budget. -/
theorem car_sqrt_anchor_coefficient
    (b δ N : ℝ) (hb : 5≤b) (hδ : 0<δ) (hN : 0<N) :
    (16+6*b)/(3*δ/(20*Real.sqrt N))≤64*b*Real.sqrt N/δ := by
  have hη : 0<3*δ/(20*Real.sqrt N) := by positivity
  have ht : 0≤(16+6*b)/(3*δ/(20*Real.sqrt N)) := by positivity
  have hpaid : (3*δ/(20*Real.sqrt N))*((16+6*b)/(3*δ/(20*Real.sqrt N)))≤
      (16+6*b)*1 := by
    rw [mul_div_cancel₀ _ (ne_of_gt hη)]
    simp only [mul_one,le_refl]
  simpa only [mul_one] using car_seed_anchor_sqrt_size
    N (3*δ/(20*Real.sqrt N)) ((16+6*b)/(3*δ/(20*Real.sqrt N)))
    δ b 1 hN hb hδ (by norm_num) ht (le_refl _) hpaid

/-- The original full normalized Pauli parent has an n^-5 form floor and actual
positive spectral floor from local path rows and primitive CAR data. -/
theorem physicalDllPlain_n5_of_balancedCarSource
    {n : ℕ} (hn : 2≤n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (C : Fin n → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (U A : Matrix (Fin n) (Fin n) ℂ) (σ δ M : ℝ)
    (d : CarAnchorSourceData (hermGibbs H hH β)
      (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
      C U A (2^38) 2 M (3*δ/(20*Real.sqrt (n:ℝ))))
    (p : CarPathSourceData d σ)
    (hσ : 0<σ) (hσ1 : σ≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hM : 1≤M)
    (hcar : ∀ Y, 2*Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β))
      (thermalSandwich (hermGibbs H hH β) Y)≤
      ∑ a, (kmsNorm (hermGibbs H hH β) (C a*Y-Y*C a)^2+
        kmsNorm (hermGibbs H hH β) ((C a)ᴴ*Y-Y*(C a)ᴴ)^2)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β))
      (σ^2*δ^2/(2^98*M^2*(n:ℝ)^5)) ∧
    σ^2*δ^2/(2^98*M^2*(n:ℝ)^5)≤
      physicalLocalPauliDllPlainPositiveGap n H hH β := by
  have hn0 : 0<n := by omega
  have hnR : (0:ℝ)<n := by exact_mod_cast hn0
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hM0 : 0<M := by linarith only [hM]
  have hη : 0<3*δ/(20*Real.sqrt (n:ℝ)) := by positivity
  have hB : 0<2^98*M^2*(n:ℝ)^4/(3*σ^2*δ^2) := by positivity
  have hbudget := car_n5_square_budget_dyadic σ δ M (n:ℝ) hn2 hσ hσ1 hδ hδ1 hM
  have hA := car_sqrt_anchor_coefficient (2^38) δ (n:ℝ) (by norm_num) hδ hnR
  have hform := physicalDllPlain_formGap_of_carAnchorSource hn0 H hH β C U A
    (2^38) 2 M (3*δ/(20*Real.sqrt (n:ℝ)))
    (64*2^38*Real.sqrt (n:ℝ)/δ) (2^12*(2^38)^2*(n:ℝ)^4/σ^2)
    (2^98*M^2*(n:ℝ)^4/(3*σ^2*δ^2)) d
    (by positivity) hη (by norm_num) (le_of_lt hM0) hA hB
    (by convert hbudget using 1; ring)
    (p.sum_sq (by positivity) hσ) hcar
  have heq : 1/(3*(n:ℝ)*(2^98*M^2*(n:ℝ)^4/(3*σ^2*δ^2)))=
      σ^2*δ^2/(2^98*M^2*(n:ℝ)^5) := by
    field_simp
  rw [heq] at hform
  exact ⟨hform, physicalDllPlainPositiveGap_ge_formGap hn0 H hH β _
    (by positivity) hform⟩

/-- Bounded-field and paid-number parameters turn the dyadic n^-5 floor into
the explicit beta^4 Jmin^4 floor. -/
theorem car_n5_bounded_parameter_floor
    (β Jmin σ δ M N : ℝ) (hM : 0<M) (hN : 0<N)
    (hσcost : β^2*Jmin^2≤24*σ) (hfield : M^2≤12*δ^2) :
    β^4*Jmin^4/(2^111*N^5)≤σ^2*δ^2/(2^98*M^2*N^5) := by
  have hcost := pow_le_pow_left₀ (show 0≤β^2*Jmin^2 by positivity) hσcost 2
  have hpair := mul_le_mul hfield hcost
    (sq_nonneg (β^2*Jmin^2)) (show 0≤12*δ^2 by positivity)
  have hcore : 2^98*M^2*β^4*Jmin^4≤2^111*σ^2*δ^2 := by
    have hpaid := mul_le_mul_of_nonneg_left hpair (show (0:ℝ)≤2^98 by positivity)
    have hnum : (2:ℝ)^98*12*576≤2^111 := by norm_num
    have hround := mul_le_mul_of_nonneg_right hnum
      (show 0≤σ^2*δ^2 by positivity)
    nlinarith only [hpaid,hround]
  apply (div_le_div_iff₀ (by positivity : (0:ℝ)<2^111*N^5)
    (by positivity : (0:ℝ)<2^98*M^2*N^5)).mpr
  have h := mul_le_mul_of_nonneg_right hcore (pow_nonneg (le_of_lt hN) 5)
  nlinarith only [h]

/-- A nonnegative physical form allows weakening its nonnegative spectral floor. -/
theorem car_formGap_weaken
    (E : Operator D → ℝ) (W : Operator D) (r R : ℝ)
    (hr : 0≤r) (hle : r≤R) (hE : ∀ X, 0≤E X)
    (hgap : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast E W R) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast E W r := by
  intro X
  by_cases hv : 0≤Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar W X
  · exact (mul_le_mul_of_nonneg_right hle hv).trans (hgap X)
  · exact (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_ge hv)).trans (hE X)

/-- The bounded-parameter n^-5 consequence retains both the actual physical
form and its actual minimum positive eigenvalue. -/
theorem physicalDllPlain_n5_bounded_of_balancedCarSource
    {n : ℕ} (hn : 2≤n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β Jmin : ℝ)
    (C : Fin n → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (U A : Matrix (Fin n) (Fin n) ℂ) (σ δ M : ℝ)
    (d : CarAnchorSourceData (hermGibbs H hH β)
      (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
      C U A (2^38) 2 M (3*δ/(20*Real.sqrt (n:ℝ))))
    (p : CarPathSourceData d σ)
    (hσ : 0<σ) (hσ1 : σ≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hM : 1≤M)
    (hσcost : β^2*Jmin^2≤24*σ) (hfield : M^2≤12*δ^2)
    (hcar : ∀ Y, 2*Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β))
      (thermalSandwich (hermGibbs H hH β) Y)≤
      ∑ a, (kmsNorm (hermGibbs H hH β) (C a*Y-Y*C a)^2+
        kmsNorm (hermGibbs H hH β) ((C a)ᴴ*Y-Y*(C a)ᴴ)^2)) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (β^4*Jmin^4/(2^111*(n:ℝ)^5)) ∧
    β^4*Jmin^4/(2^111*(n:ℝ)^5)≤physicalLocalPauliDllPlainPositiveGap n H hH β := by
  have h := physicalDllPlain_n5_of_balancedCarSource hn H hH β C U A σ δ M
    d p hσ hσ1 hδ hδ1 hM hcar
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hle := car_n5_bounded_parameter_floor β Jmin σ δ M (n:ℝ)
    (by linarith only [hM]) hn0 hσcost hfield
  refine ⟨car_formGap_weaken _ _ _ _ (by positivity) hle ?_ h.1, hle.trans h.2⟩
  intro X
  rw [physicalDllPlainEnergy_eq_parentOp]
  exact physicalDllPlainParentOp_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X

end QuantumAlgorithmResearch.GibbsParentHamiltonian
