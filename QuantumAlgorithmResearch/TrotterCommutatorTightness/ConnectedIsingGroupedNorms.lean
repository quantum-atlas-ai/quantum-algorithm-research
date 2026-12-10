import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingRegrouping
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Dimension-independent bounds for the two actual grouped generators.
Disjoint planes give a cubic identity, avoiding an n-dependent triangle bound. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem plane_square {n : ℕ} (p q : MajoranaIndex n) (hpq : p ≠ q) :
    plane p q * plane p q =
      (-4 : ℝ) • (Matrix.single p p 1 + Matrix.single q q 1) := by
  simp only [plane_eq_singles, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.single_mul_single_of_ne (1 : ℝ) p q p hpq.symm 1,
    Matrix.single_mul_single_of_ne (1 : ℝ) q p q hpq 1,
    Matrix.single_mul_single_same, one_mul, smul_zero, zero_add, add_zero]
  module

theorem plane_cube {n : ℕ} (p q : MajoranaIndex n) (hpq : p ≠ q) :
    (plane p q)^3 = (-4 : ℝ) • plane p q := by
  rw [pow_succ, pow_two, plane_square p q hpq]
  simp only [plane_eq_singles, smul_add, add_mul, mul_add,
    Matrix.smul_mul, Matrix.mul_smul,
    Matrix.single_mul_single_of_ne (1 : ℝ) p p q hpq 1,
    Matrix.single_mul_single_of_ne (1 : ℝ) q q p hpq.symm 1,
    Matrix.single_mul_single_same, one_mul, smul_zero, zero_add, add_zero]
  module

theorem sum_cube_of_annihilating {n N : ℕ} (F : Fin N → SingleParticle n)
    (hcross : ∀ i j, i ≠ j → F i * F j = 0)
    (hcube : ∀ i, (F i)^3 = (-4 : ℝ) • F i) :
    (∑ i, F i)^3 = (-4 : ℝ) • ∑ i, F i := by
  classical
  have hsquare : (∑ i, F i) * (∑ i, F i) = ∑ i, F i * F i := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_eq_single i
    · intro j _ hji
      exact hcross i j hji.symm
    · simp
  have hrow (i : Fin N) : (F i * F i) * (∑ j, F j) = (F i)^3 := by
    rw [Finset.mul_sum]
    calc
      _ = (F i * F i) * F i := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          rw [mul_assoc, hcross i j hji.symm, mul_zero]
        · simp
      _ = _ := by noncomm_ring
  calc
    _ = ((∑ i, F i) * (∑ i, F i)) * (∑ i, F i) := by noncomm_ring
    _ = (∑ i, F i * F i) * (∑ i, F i) := by rw [hsquare]
    _ = ∑ i, (F i)^3 := by rw [Finset.sum_mul]; simp only [hrow]
    _ = _ := by simp only [hcube, Finset.smul_sum]

/-- Skewness and the exact cubic force norm zero or two; no nonempty-space
or normal-form certificate is required for this upper bound. -/
theorem skew_cubic_norm_le_two {n : ℕ} (K : SingleParticle n) (hK : IsSkew K)
    (hcube : K^3 = (-4 : ℝ) • K) : ‖K‖ ≤ 2 := by
  have hstar : Kᴴ = -K := by
    ext p q
    change K q p = -K p q
    exact hK q p
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self K
  rw [hstar, neg_mul, norm_neg] at hn
  have hs : (K*K)ᴴ = K*K := by
    rw [Matrix.conjTranspose_mul, hstar]
    simp
  have hfour : (K*K)*(K*K) = (-4 : ℝ) • (K*K) := by
    calc
      _ = (K^3)*K := by noncomm_ring
      _ = _ := by rw [hcube, Matrix.smul_mul]
  have hns := Matrix.l2_opNorm_conjTranspose_mul_self (K*K)
  rw [hs, hfour, norm_smul] at hns
  rw [show ‖(-4 : ℝ)‖ = 4 by norm_num] at hns
  have hz : ‖K*K‖ * (‖K*K‖-4) = 0 := by nlinarith
  have hbound : ‖K*K‖ ≤ 4 := by
    rcases mul_eq_zero.mp hz with h | h <;> linarith
  nlinarith [norm_nonneg K]

theorem fieldMatrix_cube (n : ℕ) : (fieldMatrix n)^3 = (-4 : ℝ) • fieldMatrix n := by
  apply sum_cube_of_annihilating
  · intro j k hjk
    apply plane_mul_zero_of_disjoint <;> intro h <;> exact hjk (congrArg Prod.fst h)
  · intro j
    exact plane_cube (j,false) (j,true) (by simp)

theorem bondMatrix_cube (n : ℕ) : (bondMatrix n)^3 = (-4 : ℝ) • bondMatrix n := by
  apply sum_cube_of_annihilating
  · intro e f hef
    apply plane_mul_zero_of_disjoint
    · intro h
      apply hef
      apply Fin.ext
      exact congrArg (fun p : MajoranaIndex n => p.1.val) h
    · simp
    · simp
    · intro h
      apply hef
      apply Fin.ext
      have hh := congrArg (fun p : MajoranaIndex n => p.1.val) h
      change e.val+1=f.val+1 at hh
      omega
  · intro e
    exact plane_cube (edgeLeft e,true) (edgeRight e,false) (by simp)

theorem fieldMatrix_norm_le_two (n : ℕ) : ‖fieldMatrix n‖ ≤ 2 :=
  skew_cubic_norm_le_two _ (fieldMatrix_skew n) (fieldMatrix_cube n)

theorem bondMatrix_norm_le_two (n : ℕ) : ‖bondMatrix n‖ ≤ 2 :=
  skew_cubic_norm_le_two _ (bondMatrix_skew n) (bondMatrix_cube n)

theorem groupedHamiltonian_norm_le_four (n : ℕ) : ‖fieldMatrix n + bondMatrix n‖ ≤ 4 := by
  exact (norm_add_le _ _).trans (by linarith [fieldMatrix_norm_le_two n, bondMatrix_norm_le_two n])

theorem first_recursive_scale_lt_five_twelfths :
    Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0 < (5/12 : ℝ) := by
  let a := Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0
  have ha : 0 < a := by linarith [(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale_bounds 0).1]
  have hc : 4*a^3+(1-4*a)^3=0 := by
    simpa only [Nat.mul_zero, Nat.zero_add] using Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale_order_condition 0
  have hcube : (4*a-1)^3=4*a^3 := by nlinarith only [hc]
  change a < 5/12
  by_contra hn
  have hle : (5/12 : ℝ) ≤ a := le_of_not_gt hn
  have hlin : (8/5 : ℝ)*a ≤ 4*a-1 := by linarith
  have hp : ((8/5 : ℝ)*a)^3 ≤ (4*a-1)^3 := by gcongr
  have ha3 : 0 < a^3 := pow_pos ha 3
  nlinarith only [hcube,hp,ha3]

/-- All twenty grouped macro positions count in the mass; the central
negative coefficient contributes its absolute value. -/
theorem fourth_group_generator_mass {n : ℕ} (A B : SingleParticle n) :
    ((realSuzukiGenerators [A,B] 1).map norm).sum =
      (8*Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0-1)*(‖A‖+‖B‖) := by
  have hbounds := Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale_bounds 0
  have ha : 0 < Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0 := by linarith
  have hb : 1-4*Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0 < 0 := by linarith
  simp only [realSuzukiGenerators, List.map_append, List.sum_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, norm_smul, Real.norm_eq_abs,
    abs_of_pos ha, abs_of_neg hb]
  norm_num
  ring

theorem actual_fourth_group_mass_le (n : ℕ) :
    ((realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1).map norm).sum ≤ (28/3 : ℝ) := by
  rw [fourth_group_generator_mass]
  have hfactor : 0 ≤ 8*Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0-1 := by
    linarith [(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale_bounds 0).1]
  have hsum : ‖fieldMatrix n‖+‖bondMatrix n‖ ≤ 4 := by
    linarith [fieldMatrix_norm_le_two n,bondMatrix_norm_le_two n]
  calc
    _ ≤ (8*Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiScale 0-1)*4 :=
      mul_le_mul_of_nonneg_left hsum hfactor
    _ ≤ _ := by linarith [first_recursive_scale_lt_five_twelfths]

#print axioms plane_square
#print axioms plane_cube
#print axioms sum_cube_of_annihilating
#print axioms skew_cubic_norm_le_two
#print axioms fieldMatrix_cube
#print axioms bondMatrix_cube
#print axioms fieldMatrix_norm_le_two
#print axioms bondMatrix_norm_le_two
#print axioms groupedHamiltonian_norm_le_four
#print axioms first_recursive_scale_lt_five_twelfths
#print axioms fourth_group_generator_mass
#print axioms actual_fourth_group_mass_le
end TrotterConnectedIsingResearch
