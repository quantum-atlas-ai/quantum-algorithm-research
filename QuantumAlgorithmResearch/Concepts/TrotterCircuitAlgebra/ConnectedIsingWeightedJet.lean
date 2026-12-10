module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingCoefficientSeries

@[expose] public section
/-! A bounded coefficient transport for five genuine Strang blocks. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open scoped BigOperators

structure WeightedJetParameters where
  s : ℝ
  d : ℝ
  u : ℝ
  v : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  e : ℝ

def zeroWeightedJet : WeightedJetParameters := ⟨0,0,0,0,0,0,0,0⟩

def advanceWeightedJet (p : WeightedJetParameters) (c : ℝ) : WeightedJetParameters :=
  ⟨p.s+c, p.d+c^3, p.u+p.s*c^3+c^4/2, p.v+p.d*c+c^4/2,
   p.x+p.s^2*c^3/2+p.s*c^4/2+c^5/6,
   p.y+p.u*c+p.s*c^4/2+c^5/6,
   p.z+p.v*c+p.d*c^2/2+c^5/6, p.e+c^5⟩

variable {R : Type} [Ring R] [Algebra ℝ R]

structure HasWeightedJet (f : PowerSeries R) (H D E : R) (p : WeightedJetParameters) : Prop where
  zero : PowerSeries.coeff 0 f = 1
  one : PowerSeries.coeff 1 f = p.s • H
  two : PowerSeries.coeff 2 f = (p.s^2/2) • H^2
  three : PowerSeries.coeff 3 f = (p.s^3/6) • H^3 + p.d • D
  four : PowerSeries.coeff 4 f = (p.s^4/24) • H^4 + p.u • (H*D) + p.v • (D*H)
  five : PowerSeries.coeff 5 f = (p.s^5/120) • H^5 + p.x • (H^2*D) +
    p.y • (H*D*H) + p.z • (D*H^2) + p.e • E

theorem weightedJet_one (H D E : R) :
    HasWeightedJet 1 H D E zeroWeightedJet := by
  constructor <;> simp [zeroWeightedJet]

theorem strang_weightedJet (A B : R) (c : ℝ) :
    HasWeightedJet (strangCoefficientSeries A B c) (A+B)
      (strangDefectThree A B) (strangDefectFive A B)
      (advanceWeightedJet zeroWeightedJet c) := by
  constructor
  · norm_num [strangCoefficientSeries, PowerSeries.coeff_mul, coefficientExp_coeff]
  · rw [strang_coeff_scale]
    norm_num [strangCoefficientSeries, PowerSeries.coeff_mul, coefficientExp_coeff,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      advanceWeightedJet, zeroWeightedJet]
    module
  · rw [strang_coeff_scale]
    norm_num [strangCoefficientSeries, PowerSeries.coeff_mul, coefficientExp_coeff,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Nat.factorial, advanceWeightedJet, zeroWeightedJet]
    simp only [add_mul, mul_add, pow_succ, pow_zero, one_mul,
      smul_add, smul_mul_assoc]
    module
  · rw [strang_coeff_scale]
    dsimp [advanceWeightedJet, zeroWeightedJet]
    simp only [strangDefectThree, zero_add]
    module
  · rw [strang_coeff_scale, strang_coeff_four]
    dsimp [advanceWeightedJet, zeroWeightedJet]
    module
  · rw [strang_coeff_scale]
    dsimp [advanceWeightedJet, zeroWeightedJet]
    simp only [strangDefectFive]
    module

theorem weightedJet_append (f g : PowerSeries R) (H D E : R)
    (p : WeightedJetParameters) (c : ℝ)
    (hf : HasWeightedJet f H D E p)
    (hg : HasWeightedJet g H D E (advanceWeightedJet zeroWeightedJet c)) :
    HasWeightedJet (f*g) H D E (advanceWeightedJet p c) := by
  rcases hf with ⟨hf0,hf1,hf2,hf3,hf4,hf5⟩
  rcases hg with ⟨hg0,hg1,hg2,hg3,hg4,hg5⟩
  constructor <;>
    norm_num only [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub, Prod.fst, Prod.snd,
      hf0,hf1,hf2,hf3,hf4,hf5,hg0,hg1,hg2,hg3,hg4,hg5,
      advanceWeightedJet, zeroWeightedJet, zero_add, add_zero, zero_mul, mul_zero,
      zero_pow, one_mul, mul_one] <;>
    (try simp only [add_mul, mul_add, pow_succ, pow_zero, one_mul,
      smul_add, smul_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]) <;> module

#print axioms weightedJet_one
#print axioms strang_weightedJet
#print axioms weightedJet_append
end TrotterConnectedIsingResearch
