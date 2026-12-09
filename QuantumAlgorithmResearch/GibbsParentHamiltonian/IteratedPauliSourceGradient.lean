import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCenteredTime
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-! All-order collective commutator estimates. The support incidence is re-rooted
at each step; hence no sum over the system's sites enters the constants. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {n : ℕ} {ι : Type*} [Fintype ι]

private noncomputable def incomingMass (w : ι → List (Fin n × Fin 3)) (v : ι → ℝ)
    (i : Fin n) : ℝ := ∑ j, if i ∈ pauliProductSupport (w j) then v j else 0

private theorem overlap_le_incoming (w : ι → List (Fin n × Fin 3)) (v : ι → ℝ)
    (hv : ∀ j, 0 ≤ v j) (S : Finset (Fin n)) :
    (∑ j ∈ pauliProductOverlapTerms w S, v j) ≤ ∑ i ∈ S, incomingMass w v i := by
  classical
  simp only [incomingMass, pauliProductOverlapTerms, Finset.sum_filter]
  rw [Finset.sum_comm (s := S)]
  apply Finset.sum_le_sum
  intro j _
  by_cases hn : Disjoint (pauliProductSupport (w j)) S
  · rw [if_neg (not_not_intro hn)]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hv]
  · obtain ⟨i, hi, hiS⟩ := Finset.not_disjoint_iff.mp hn
    rw [if_pos hn]
    simpa only [if_pos hi] using Finset.single_le_sum (f := fun i =>
      if i ∈ pauliProductSupport (w j) then v j else 0)
      (fun i _ => by split_ifs <;> simp [hv]) hiS

private theorem incoming_total (w : ι → List (Fin n × Fin 3)) (v : ι → ℝ)
    (hv : ∀ j, 0 ≤ v j) (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k) :
    (∑ i, incomingMass w v i) ≤ k * ∑ j, v j := by
  classical
  simp only [incomingMass]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk j)) (hv j)

private noncomputable def gradientTransfer (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (b : ℕ) (K : ℝ) (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  b*K*g i + incomingMass w (fun j => |J j| * ∑ a ∈ pauliProductSupport (w j), g a) i

private theorem transfer_overlap (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (K : ℝ)
    (hK0 : 0 ≤ K) (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (b : ℕ)
    (S : Finset (Fin n)) (hb : S.card ≤ b) (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ j ∈ pauliProductOverlapTerms w S, |J j| * ∑ a ∈ S ∪ pauliProductSupport (w j), g a)
      ≤ ∑ i ∈ S, gradientTransfer w J b K g i := by
  classical
  let T := pauliProductOverlapTerms w S
  let v := fun j => |J j| * ∑ a ∈ pauliProductSupport (w j), g a
  have hv (j) : 0 ≤ v j := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => hg i)
  have hm : (∑ j ∈ T, |J j|) ≤ b*K := (pauliProductOverlapTerms_strength_le w J K hK S).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hK0)
  calc
    _ ≤ ∑ j ∈ T, |J j| * ((∑ a ∈ S, g a) + ∑ a ∈ pauliProductSupport (w j), g a) := by
      apply Finset.sum_le_sum; intro j _
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hg i)
    _ = (∑ j ∈ T, |J j|)*(∑ a ∈ S, g a) + ∑ j ∈ T, v j := by
      simp only [v, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ b*K*(∑ a ∈ S, g a) + ∑ i ∈ S, incomingMass w v i :=
      add_le_add (mul_le_mul_of_nonneg_right hm (Finset.sum_nonneg fun i _ => hg i))
        (overlap_le_incoming w v hv S)
    _ = _ := by simp only [gradientTransfer, Finset.sum_add_distrib, Finset.mul_sum, v]

private theorem transfer_total (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (b k : ℕ) (K : ℝ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, gradientTransfer w J b K g i) ≤ ((b:ℝ)+k)*K*∑ i, g i := by
  let v := fun j => |J j| * ∑ a ∈ pauliProductSupport (w j), g a
  have hv (j) : 0 ≤ v j := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => hg i)
  have h1 := incoming_total w v hv k hk
  have h2 : (∑ j, v j) ≤ K * ∑ i, g i := by
    dsimp only [v]
    rw [sum_pauliProductSupport_weights, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hK i) (hg i)
  calc
    _ = b*K*(∑ i, g i) + ∑ i, incomingMass w v i := by
      simp only [gradientTransfer, v, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ b*K*(∑ i,g i) + k*(K*∑ i,g i) :=
      add_le_add_right (h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))) _
    _ = _ := by ring


private theorem weighted_two_bound {α : Type*} (T : Finset α) (a d f g : α → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hd : ∀ j ∈ T, d j ^ 2 ≤ g j)
    (hf : ∀ j ∈ T, f j ^ 2 ≤ g j) :
    (∑ j ∈ T, a j*(d j + f j)) ^ 2 ≤ 4*(∑ j ∈ T,a j)*(∑ j ∈ T,a j*g j) := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T
    (r := fun j => a j*(d j+f j)) (f := a) (g := fun j => a j*(d j+f j)^2)
    (fun j _ => ha j) (fun j _ => mul_nonneg (ha _) (sq_nonneg _))
    (fun j _ => le_of_eq (by ring))
  have hm : (∑ j ∈ T, a j*(d j+f j)^2) ≤ 4 * ∑ j ∈ T, a j*g j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have h : (d j+f j)^2 ≤ 4*g j := by nlinarith [hd j hj, hf j hj, sq_nonneg (d j-f j)]
    exact (mul_le_mul_of_nonneg_left h (ha j)).trans_eq (by ring)
  exact hcs.trans ((mul_le_mul_of_nonneg_left hm (Finset.sum_nonneg fun j _ => ha j)).trans_eq (by ring))

private noncomputable def sourceGradientNorm (H ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (r : ℕ)
    (L : List (Fin n × Fin 3)) : ℝ :=
  let A := hamiltonianCommutatorIterate H r (pauliProduct L)
  kmsNorm ρ (A*Y - Y*A)

private theorem sourceGradientNorm_step (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (ρ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (r : ℕ) (L : List (Fin n × Fin 3)) :
    sourceGradientNorm (pauliProductHamiltonian w J) ρ Y (r+1) L ≤
      ∑ j ∈ pauliProductOverlapTerms w (pauliProductSupport L), |J j| *
        (sourceGradientNorm (pauliProductHamiltonian w J) ρ Y r (w j ++ L) +
         sourceGradientNorm (pauliProductHamiltonian w J) ρ Y r (L ++ w j)) := by
  unfold sourceGradientNorm
  dsimp only
  rw [hamiltonianCommutatorIterate_succ_right, pauliProductHamiltonian_commutator_eq_overlap_sum,
    hamiltonianCommutatorIterate_sum, Finset.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  refine (kmsNorm_sum_le_source _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simp only [hamiltonianCommutatorIterate_smul, hamiltonianCommutatorIterate_sub,
    Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, kmsNorm_smul_source,
    Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  let A := hamiltonianCommutatorIterate (pauliProductHamiltonian w J) r (pauliProduct (w j ++ L))
  let B := hamiltonianCommutatorIterate (pauliProductHamiltonian w J) r (pauliProduct (L ++ w j))
  change kmsNorm ρ ((A-B)*Y-Y*(A-B)) ≤ _
  rw [show (A-B)*Y-Y*(A-B)=(A*Y-Y*A)-(B*Y-Y*B) by noncomm_ring]
  exact kmsNorm_sub_le_source _ _ _

/-- Closed square-norm cost at depth r, with b input sites and interaction locality k. -/
noncomputable def iteratedPauliSourceCost (k : ℕ) (K M : ℝ) : ℕ → ℕ → ℝ
  | 0, b => b*(M^(b-1))^2
  | r+1, b => (4 * (b:ℝ)*K * (((b:ℝ)+k)*K)) * iteratedPauliSourceCost k K M r (b+k)

private theorem support_append {A B : List (Fin n × Fin 3)} :
    pauliProductSupport (A++B) = pauliProductSupport A ∪ pauliProductSupport B := by
  simp [pauliProductSupport]

/-- Simultaneous control for every word with at most b sites. The sitewise envelope
is independent of the input word; its total obeys the explicit recursion. -/
private theorem source_gradient_envelope (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (k : ℕ) (K M : ℝ) (hK0 : 0 ≤ K) (hM : 1 ≤ M)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hs : ∀ p, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hf : ∀ p, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) (r b : ℕ) :
    ∃ g : Fin n → ℝ, (∀ i, 0 ≤ g i) ∧
      (∑ i,g i) ≤ iteratedPauliSourceCost k K M r b * ∑ i, pauliSiteGradient ρ Y i ∧
      ∀ L, (pauliProductSupport L).card ≤ b →
        sourceGradientNorm (pauliProductHamiltonian w J) ρ Y r L ^ 2 ≤
        ∑ i ∈ pauliProductSupport L, g i := by
  classical
  induction r generalizing b with
  | zero =>
    let c : ℝ := b*(M^(b-1))^2
    have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    refine ⟨fun i => c*pauliSiteGradient ρ Y i, fun i => mul_nonneg hc (pauliSiteGradient_nonneg ..),
      by rw [← Finset.mul_sum]; rfl, ?_⟩
    intro L hL
    rw [← Finset.mul_sum]
    exact kmsNorm_pauliProduct_commutator_sq_le_support_of_card hρ L Y M hM b hL hs hf
  | succ r ih =>
    obtain ⟨g,hg,hgT,hgL⟩ := ih (b+k)
    let tr := gradientTransfer w J b K g
    have htr (i) : 0 ≤ tr i := add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hK0) (hg i))
      (Finset.sum_nonneg fun j _ => by
        dsimp only; split_ifs
        · exact mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun a _ => hg a)
        · exact le_rfl)
    let c : ℝ := 4*b*K
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hcost : 0 ≤ ((b:ℝ)+k)*K := by positivity
    refine ⟨fun i => c*tr i, fun i => mul_nonneg hc (htr i), ?_, ?_⟩
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left ((transfer_total w J b k K hk hK g hg).trans
        (mul_le_mul_of_nonneg_left hgT hcost)) hc).trans_eq (by simp [iteratedPauliSourceCost,c,mul_assoc])
    · intro L hL
      let S := pauliProductSupport L
      let T := pauliProductOverlapTerms w S
      let E := sourceGradientNorm (pauliProductHamiltonian w J) ρ Y
      let v := fun j => ∑ i ∈ S ∪ pauliProductSupport (w j), g i
      have hv (j) : 0 ≤ v j := Finset.sum_nonneg fun i _ => hg i
      have hcard (j) : (S ∪ pauliProductSupport (w j)).card ≤ b+k :=
        (Finset.card_union_le ..).trans (Nat.add_le_add hL (hk j))
      have h1 (j) : E r (w j++L)^2 ≤ v j := by
        have hsu : pauliProductSupport (w j++L) = S ∪ pauliProductSupport (w j) :=
          support_append.trans (Finset.union_comm ..)
        simpa only [hsu,v] using hgL (w j++L) (by rw [hsu]; exact hcard j)
      have h2 (j) : E r (L++w j)^2 ≤ v j := by
        simpa only [support_append,v,S] using hgL (L++w j) (by rw [support_append]; exact hcard j)
      have hm : (∑ j ∈ T, |J j|) ≤ b*K := (pauliProductOverlapTerms_strength_le w J K hK S).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) hK0)
      have hws := weighted_two_bound T (fun j => |J j|) (fun j => E r (w j++L))
        (fun j => E r (L++w j)) v (fun j => abs_nonneg _) (fun j _ => h1 j) (fun j _ => h2 j)
      rw [← Finset.mul_sum]
      calc
        _ ≤ (∑ j ∈ T, |J j| * (E r (w j++L)+E r (L++w j)))^2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (sourceGradientNorm_step w J ρ Y r L) 2
        _ ≤ _ := hws
        _ ≤ (4*(b*K))*(∑ j ∈ T, |J j| * v j) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num))
          exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hv j)
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (transfer_overlap w J K hK0 hK b S hL g hg) hc

noncomputable def iteratedLocalPauliSource (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (r : ℕ)
    (p : Fin n × Fin 3) := hamiltonianCommutatorIterate H r (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)

/-- The collective unfiltered KMS commutator source at **every** order. Arbitrary
Pauli words (including repeated letters), actual local strength, and arbitrary
complex input. The cost is independent of site count and global Hamiltonian norm. -/
theorem iteratedPauliSourceGradient_le (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    {ρ : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hρ : ρ.PosDef) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (k : ℕ) (K M : ℝ) (hK0 : 0 ≤ K) (hM : 1 ≤ M)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hs : ∀ p, ‖sharp ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hf : ∀ p, ‖flat ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M) (r : ℕ) :
    (∑ p : Fin n × Fin 3, kmsNorm ρ (iteratedLocalPauliSource (pauliProductHamiltonian w J) r p * Y -
      Y * iteratedLocalPauliSource (pauliProductHamiltonian w J) r p)^2) ≤
      3 * iteratedPauliSourceCost k K M r 1 * ∑ p : Fin n × Fin 3,
        kmsNorm ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p*Y-Y*Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)^2 := by
  obtain ⟨g,_,hT,hL⟩ := source_gradient_envelope w J hρ Y k K M hK0 hM hk hK hs hf r 1
  have hp (p : Fin n × Fin 3) := hL [p] (by simp [pauliProductSupport])
  calc
    _ ≤ ∑ p : Fin n × Fin 3, g p.1 := Finset.sum_le_sum fun p _ =>
      by simpa [sourceGradientNorm, pauliProductSupport, pauliProduct, iteratedLocalPauliSource] using hp p
    _ = 3 * ∑ i, g i := by simp [Fintype.sum_prod_type, ← Finset.mul_sum]
    _ ≤ 3*(iteratedPauliSourceCost k K M r 1 * ∑ i, pauliSiteGradient ρ Y i) :=
      mul_le_mul_of_nonneg_left hT (by norm_num)
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [pauliSiteGradient]; ring


private theorem cost_aux (k : ℕ) (hk : 0 < k) {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (r j : ℕ) :
    iteratedPauliSourceCost k K M r (1+j*k) ≤ ((1+j*k : ℕ) : ℝ) *
      (((j+2).ascFactorial r : ℝ) * (2*k*K)^r * M^((j+r)*k))^2 := by
  induction r generalizing j with
  | zero => simp [iteratedPauliSourceCost]
  | succ r ih =>
    let b := (1+j*k : ℕ)
    let l := (j+1)
    let B : ℝ := ((l+2).ascFactorial r : ℝ) * (2*k*K)^r * M^((l+r)*k)
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hadd : b+k = 1+l*k := by dsimp [b,l]; ring
    have hle : (b:ℝ) + k ≤ (j+2:ℕ)*k := by
      have hn : b+k ≤ (j+2)*k := by dsimp [b]; nlinarith
      exact_mod_cast hn
    have hasc : (j+2).ascFactorial (r+1) = (j+2)*(l+2).ascFactorial r :=
      (Nat.succ_ascFactorial (j+2) r).symm
    have hexp : (j+(r+1))*k = (l+r)*k := by dsimp [l]; ring
    have h1 : iteratedPauliSourceCost k K M r (b+k) ≤ ((b:ℝ)+k)*B^2 := by
      simpa only [hadd, ← Nat.cast_add, B] using ih l
    calc
      _ ≤ (4*(b:ℝ)*K*(((b:ℝ)+k)*K)) * (((b:ℝ)+k)*B^2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (b:ℝ)*(2*K*((b:ℝ)+k)*B)^2 := by ring
      _ ≤ (b:ℝ)*(2*K*((j+2:ℕ)*k)*B)^2 := by gcongr
      _ = _ := by rw [hasc,hexp,pow_succ]; dsimp only [B,b]; push_cast; ring

/-- Starting from a single physical site, the support factors cost at most
(r+1)! (2kK)^r in norm; the modular multiplier enters as M^(kr). -/
theorem iteratedPauliSourceCost_single_le (k : ℕ) (hk : 0 < k) {K M : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (r : ℕ) :
    iteratedPauliSourceCost k K M r 1 ≤
      (((r+1).factorial : ℝ) * (2*k*K*M^k)^r)^2 := by
  have hasc : (2:ℕ).ascFactorial r = (r+1).factorial := by
    simpa only [one_mul,Nat.one_ascFactorial,Nat.add_comm 1 r,Nat.factorial_succ] using
      Nat.succ_ascFactorial 1 r
  have h := cost_aux k hk hK hM r 0
  simpa only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.cast_one,one_mul,hasc,
    mul_pow, ← pow_mul, Nat.mul_comm k r,mul_assoc] using h

private theorem single_modular_pow_k (β K : ℝ) (hK : 0 ≤ K) (k : ℕ) (hk : 0 < k)
    (hsmall : |β| * (k:ℝ)*K < 2) :
    noncommutingPauliSingleSiteModularConstant β K k ^ k =
      noncommutingPauliLocalModularConstant β K k := by
  have hM := (one_le_noncommutingPauliLocalModularConstant β K hK k hsmall).trans' zero_le_one
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [noncommutingPauliSingleSiteModularConstant, ← Real.rpow_natCast, ← Real.rpow_mul hM]
  simp [hk']

/-- Actual iterated-source family in physical coordinates at the same Gibbs state.
Both time orientations and all orders r are covered; no derivative or comparison
premise appears. The r=3 and r=4 cases control the missing higher time sources. -/
theorem kmsCommutatorVector_evolvedIteratedSource_le (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (hsmall : |β| * (k:ℝ)*K < 2)
    (r : ℕ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
      (fun p => physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t
        (iteratedLocalPauliSource (pauliProductHamiltonian w J) r p)) Y‖ ≤
      (Real.sqrt 3 * ((r+1).factorial : ℝ) * (2*k*K*noncommutingPauliLocalModularConstant β K k)^r) *
      Real.exp (noncommutingPauliSharpRate β K k * |t|) *
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  let H := pauliProductHamiltonian w J
  let ρ := hermGibbs H hH β
  let Y' := physicalRealTimeEvolution H hH (-t) Y
  let A := iteratedLocalPauliSource H r
  let M := noncommutingPauliSingleSiteModularConstant β K k
  let f : ℝ := ((r+1).factorial : ℝ) * (2*k*K*noncommutingPauliLocalModularConstant β K k)^r
  have hM := one_le_noncommutingPauliSingleSiteModularConstant β K hK0 k hsmall
  have hML := one_le_noncommutingPauliLocalModularConstant β K hK0 k hsmall
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hc : iteratedPauliSourceCost k K M r 1 ≤ f^2 := by
    simpa only [f, M, single_modular_pow_k β K hK0 k hk1 hsmall] using
      iteratedPauliSourceCost_single_le k hk1 hK0 (hM.trans' zero_le_one) r
  have hs := iteratedPauliSourceGradient_le w J (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef _ hH β) Y' k K M hK0 hM hk hK
    (norm_sharp_localPauli_le_noncommuting_singleSiteRpow w J hH β K hK0 k hk1 hk hK hsmall)
    (norm_flat_localPauli_le_noncommuting_singleSiteRpow w J hH β K hK0 k hk1 hk hK hsmall) r
  have hs' : ‖kmsCommutatorVector ρ A Y'‖^2 ≤
      3*iteratedPauliSourceCost k K M r 1 * ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y'‖^2 := by
    simpa only [kmsCommutatorVector_norm_sq] using hs
  have hb : ‖kmsCommutatorVector ρ A Y'‖ ≤ Real.sqrt 3*f*‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y'‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ ≤ _ := hs'
      _ ≤ 3*f^2 * ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y'‖^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (sq_nonneg _)
      _ = _ := by simp only [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hg := kmsCommutatorVector_localPauli_growth_sharp w J hH β K hK0 k hk1 hk hK hsmall Y (-t)
  rw [abs_neg] at hg
  rw [kmsCommutatorVector_norm_evolved_family]
  exact (hb.trans (mul_le_mul_of_nonneg_left hg (mul_nonneg (Real.sqrt_nonneg _) hf))).trans_eq
    (by dsimp only [f,ρ,H,noncommutingPauliSharpRate]; ring)


/-- Time-zero specialization for the Gaussian-filtered derivative transport. -/
theorem kmsCommutatorVector_iteratedSource_le (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (hsmall : |β| * (k:ℝ)*K < 2)
    (r : ℕ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
      (iteratedLocalPauliSource (pauliProductHamiltonian w J) r) Y‖ ≤
      (Real.sqrt 3 * ((r+1).factorial : ℝ) * (2*k*K*noncommutingPauliLocalModularConstant β K k)^r) *
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  simpa only [physicalRealTimeEvolution_zero, abs_zero, mul_zero, Real.exp_zero, mul_one] using
    kmsCommutatorVector_evolvedIteratedSource_le w J hH β K hK0 k hk1 hk hK hsmall r Y 0

#print axioms kmsCommutatorVector_evolvedIteratedSource_le

end QuantumAlgorithmResearch.GibbsParentHamiltonian
