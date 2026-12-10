import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingQuadratic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Finite-time conjugation on the actual spin register.  The infinitesimal
CAR representation is integrated by differentiating a constant conjugate;
rho is never treated as a homomorphism of associative algebras. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Real-linear evaluation of the actual Majorana combination after a matrix. -/
def matrixCombination {n : ℕ} (v : MajoranaIndex n → ℝ) :
    SingleParticle n →ₗ[ℝ] Register n where
  toFun K := majoranaCombination (K.mulVec v)
  map_add' K L := by
    simp [majoranaCombination, Matrix.add_mulVec, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  map_smul' c K := by
    simp [majoranaCombination, Matrix.smul_mulVec, Pi.smul_apply, smul_smul,
      Finset.smul_sum]

/-- Differentiating the single-particle exponential gives the already proved
spin commutator on this same finite register. -/
theorem hasDerivAt_evolved_combination {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) (v : MajoranaIndex n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => majoranaCombination ((NormedSpace.exp (s • K)).mulVec v))
      (rho K * majoranaCombination ((NormedSpace.exp (t • K)).mulVec v) -
        majoranaCombination ((NormedSpace.exp (t • K)).mulVec v) * rho K) t := by
  let F := (matrixCombination v).toContinuousLinearMap
  have h := F.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' K t)
  change HasDerivAt (fun s : ℝ => majoranaCombination ((NormedSpace.exp (s • K)).mulVec v))
    (majoranaCombination ((K * NormedSpace.exp (t • K)).mulVec v)) t at h
  rw [← Matrix.mulVec_mulVec, ← rho_combination_action K hK] at h
  exact h

/-- The conjugated single-particle evolution has zero derivative for all real
times, not only for the small time window used in the error theorem. -/
theorem hasDerivAt_constant_conjugate {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) (v : MajoranaIndex n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ =>
      NormedSpace.exp (s • (-rho K)) *
        majoranaCombination ((NormedSpace.exp (s • K)).mulVec v) *
          NormedSpace.exp (s • rho K)) 0 t := by
  have hl := hasDerivAt_exp_smul_const (-rho K) t
  have hm := hasDerivAt_evolved_combination K hK v t
  have hr := hasDerivAt_exp_smul_const' (rho K) t
  convert (hl.mul hm).mul hr using 1
  simp only [Pi.mul_apply]
  noncomm_ring

/-- Exact column-vector finite-time conjugation in the full spin register. -/
theorem exp_rho_conjugates_combination {n : ℕ} (K : SingleParticle n)
    (hK : IsSkew K) (v : MajoranaIndex n → ℝ) (t : ℝ) :
    NormedSpace.exp (t • rho K) * majoranaCombination v *
        NormedSpace.exp (-(t • rho K)) =
      majoranaCombination ((NormedSpace.exp (t • K)).mulVec v) := by
  let f : ℝ → Register n := fun s =>
    NormedSpace.exp (s • (-rho K)) *
      majoranaCombination ((NormedSpace.exp (s • K)).mulVec v) *
        NormedSpace.exp (s • rho K)
  have hd (s : ℝ) : HasDerivAt f 0 s := hasDerivAt_constant_conjugate K hK v s
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have he : NormedSpace.exp (-(t • rho K)) *
      majoranaCombination ((NormedSpace.exp (t • K)).mulVec v) *
        NormedSpace.exp (t • rho K) = majoranaCombination v := by
    simpa only [f, smul_neg, zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one,
      Matrix.one_mulVec] using hc
  have hinv : NormedSpace.exp (t • rho K) * NormedSpace.exp (-(t • rho K)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • rho K)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  calc
    _ = NormedSpace.exp (t • rho K) *
        (NormedSpace.exp (-(t • rho K)) *
          majoranaCombination ((NormedSpace.exp (t • K)).mulVec v) *
            NormedSpace.exp (t • rho K)) *
          NormedSpace.exp (-(t • rho K)) := by rw [he]
    _ = (NormedSpace.exp (t • rho K) * NormedSpace.exp (-(t • rho K))) *
        majoranaCombination ((NormedSpace.exp (t • K)).mulVec v) *
          (NormedSpace.exp (t • rho K) * NormedSpace.exp (-(t • rho K))) := by
      noncomm_ring
    _ = _ := by rw [hinv, one_mul, mul_one]

#print axioms hasDerivAt_evolved_combination
#print axioms hasDerivAt_constant_conjugate
#print axioms exp_rho_conjugates_combination

/-- The exact conjugation action, with a real column-vector convention. -/
def MajoranaAction {n : ℕ} (U : Register n) (O : SingleParticle n) : Prop :=
  ∀ v : MajoranaIndex n → ℝ,
    U * majoranaCombination v * Uᴴ = majoranaCombination (O.mulVec v)

theorem majorana_action_one (n : ℕ) :
    MajoranaAction (1 : Register n) (1 : SingleParticle n) := by
  intro v
  simp

/-- Left-to-right spin products act by left-to-right real matrix products. -/
theorem majorana_action_mul {n : ℕ} {U V : Register n} {O P : SingleParticle n}
    (hU : MajoranaAction U O) (hV : MajoranaAction V P) :
    MajoranaAction (U * V) (O * P) := by
  intro v
  rw [Matrix.conjTranspose_mul]
  calc
    _ = U * (V * majoranaCombination v * Vᴴ) * Uᴴ := by noncomm_ring
    _ = majoranaCombination (O.mulVec (P.mulVec v)) := by rw [hV v, hU]
    _ = _ := by rw [Matrix.mulVec_mulVec]

theorem majorana_action_pow {n : ℕ} {U : Register n} {O : SingleParticle n}
    (h : MajoranaAction U O) (r : ℕ) : MajoranaAction (U^r) (O^r) := by
  induction r with
  | zero => simpa using majorana_action_one n
  | succ r ih => simpa only [pow_succ] using majorana_action_mul ih h

theorem exp_rho_action {n : ℕ} (K : SingleParticle n) (hK : IsSkew K) (t : ℝ) :
    MajoranaAction (NormedSpace.exp (t • rho K)) (NormedSpace.exp (t • K)) := by
  intro v
  have hs : (NormedSpace.exp (t • rho K))ᴴ = NormedSpace.exp (-(t • rho K)) := by
    rw [← Matrix.exp_conjTranspose]
    simp only [Matrix.conjTranspose_smul, star_trivial, rho_antiHermitian K hK, smul_neg]
  rw [hs]
  exact exp_rho_conjugates_combination K hK v t

/-- The column formula fixes the transpose in the Majorana-vector convention. -/
theorem exp_rho_conjugates_majorana {n : ℕ} (K : SingleParticle n) (hK : IsSkew K)
    (p : MajoranaIndex n) (t : ℝ) :
    NormedSpace.exp (t • rho K) * majorana p * (NormedSpace.exp (t • rho K))ᴴ =
      ∑ q, (NormedSpace.exp (t • K)) q p • majorana q := by
  simpa [majoranaCombination, Matrix.mulVec_single_one] using
    exp_rho_action K hK t (Pi.single p 1)

theorem exp_rho_unitary {n : ℕ} (K : SingleParticle n) (hK : IsSkew K) (t : ℝ) :
    NormedSpace.exp (t • rho K) ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
  Qatlib.Concepts.TrotterFormula.GeneralOrder.general_trotter_exp_unitary (rho K) t (rho_antiHermitian K hK)

/-- Arbitrary finite words: no regrouping, cancellation or reversal of visits. -/
theorem majorana_word_action {n : ℕ} (ks : List (SingleParticle n))
    (hks : ∀ K ∈ ks, IsSkew K) (t : ℝ) :
    MajoranaAction ((ks.map (fun K => NormedSpace.exp (t • rho K))).prod)
      ((ks.map (fun K => NormedSpace.exp (t • K))).prod) := by
  induction ks with
  | nil => simpa using majorana_action_one n
  | cons K ks ih =>
    simp only [List.map_cons, List.prod_cons]
    exact majorana_action_mul (exp_rho_action K (hks K (by simp)) t)
      (ih (fun L hL => hks L (by simp [hL])))

theorem isSkew_add {n : ℕ} {K L : SingleParticle n} (hK : IsSkew K) (hL : IsSkew L) :
    IsSkew (K + L) := by
  intro p q
  simp only [Matrix.add_apply, hK p q, hL p q, neg_add]

theorem isSkew_smul {n : ℕ} (c : ℝ) {K : SingleParticle n} (hK : IsSkew K) :
    IsSkew (c • K) := by
  intro p q
  simp only [Matrix.smul_apply, smul_eq_mul, hK p q, mul_neg]

/-- The real copy of the exact frozen recursive macro ledger. The next theorem
checks its image against that frozen definition at every recursion level. -/
def realSuzukiGenerators {n : ℕ} (ks : List (SingleParticle n)) :
    ℕ → List (SingleParticle n)
  | 0 => ks.map (fun K => (1/2 : ℝ) • K) ++
      ks.reverse.map (fun K => (1/2 : ℝ) • K)
  | k+1 =>
    let xs := realSuzukiGenerators ks k
    let u := Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale k
    let a := xs.map (fun K => u • K)
    let b := xs.map (fun K => (1-4*u) • K)
    a ++ a ++ b ++ a ++ a

theorem rho_realSuzukiGenerators {n : ℕ} (ks : List (SingleParticle n)) (k : ℕ) :
    (realSuzukiGenerators ks k).map rho =
      Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiGenerators (ks.map rho) k := by
  have hs (xs : List (SingleParticle n)) (c : ℝ) :
      (xs.map (fun K => c • K)).map rho = (xs.map rho).map (fun A => c • A) := by
    simp only [List.map_map, Function.comp_def, rho_smul]
  induction k with
  | zero =>
    simp only [realSuzukiGenerators, Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiGenerators,
      List.map_append, hs, List.map_reverse]
  | succ k ih =>
    simp only [realSuzukiGenerators, Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiGenerators,
      List.map_append, hs, ih]

theorem realSuzukiGenerators_skew {n : ℕ} (ks : List (SingleParticle n))
    (hks : ∀ K ∈ ks, IsSkew K) (k : ℕ) :
    ∀ K ∈ realSuzukiGenerators ks k, IsSkew K := by
  induction k with
  | zero =>
    intro K h
    simp only [realSuzukiGenerators, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨L, hL, rfl⟩ := List.mem_map.mp h
      exact isSkew_smul _ (hks L hL)
    · obtain ⟨L, hL, rfl⟩ := List.mem_map.mp h
      exact isSkew_smul _ (hks L (List.mem_reverse.mp hL))
  | succ k ih =>
    have hs (c : ℝ) (K : SingleParticle n)
        (h : K ∈ (realSuzukiGenerators ks k).map (fun L => c • L)) : IsSkew K := by
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp h
      exact isSkew_smul c (ih L hL)
    intro K h
    simp only [realSuzukiGenerators, List.mem_append] at h
    rcases h with (((h | h) | h) | h) | h <;> exact hs _ K h

/-- Same field-then-bond input, same recursive scales and every exponential visit. -/
def singleParticleSuzukiWord (n k : ℕ) (t : ℝ) (r : ℕ) : List (SingleParticle n) :=
  (List.replicate r ((realSuzukiGenerators (singleParticleGenerators n) k).map
    (fun K => NormedSpace.exp ((t/r) • K)))).flatten

/-- The actual frozen spin word acts by the same uncompressed real word. -/
theorem ising_suzuki_action (n k : ℕ) (t : ℝ) (r : ℕ) :
    MajoranaAction (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod
      (singleParticleSuzukiWord n k t r).prod := by
  simp only [Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord, ising_generators_rho,
    ← rho_realSuzukiGenerators, List.map_map, Function.comp_def,
    singleParticleSuzukiWord, List.prod_flatten, List.map_replicate, List.prod_replicate]
  exact majorana_action_pow (majorana_word_action _
    (realSuzukiGenerators_skew _ (singleParticle_generators_skew n) k) (t/r)) r

/-- Ideal evolution and product formula now share the same proved action model. -/
theorem ising_ideal_action (n : ℕ) (t : ℝ) :
    MajoranaAction (NormedSpace.exp (t • (isingGenerators n).sum))
      (NormedSpace.exp (t • (fieldMatrix n + bondMatrix n))) := by
  rw [← rho_ising_hamiltonian]
  exact exp_rho_action _ (isSkew_add (fieldMatrix_skew n) (bondMatrix_skew n)) t

#print axioms majorana_action_one
#print axioms majorana_action_mul
#print axioms majorana_action_pow
#print axioms exp_rho_action
#print axioms exp_rho_conjugates_majorana
#print axioms exp_rho_unitary
#print axioms majorana_word_action
#print axioms isSkew_add
#print axioms isSkew_smul
#print axioms rho_realSuzukiGenerators
#print axioms realSuzukiGenerators_skew
#print axioms ising_suzuki_action
#print axioms ising_ideal_action

end TrotterConnectedIsingResearch
