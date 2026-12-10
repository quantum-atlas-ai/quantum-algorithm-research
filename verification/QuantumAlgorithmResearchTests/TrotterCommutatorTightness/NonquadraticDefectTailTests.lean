import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticDefectTail
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticDefectTailTests
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterNonquadraticResearch
open TrotterConnectedIsingResearch (edgeLeft edgeRight)
open scoped Classical BigOperators Matrix.Norms.L2Operator

private abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Spin (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ
private def IZ : Qubit := !![Complex.I,0;0,-Complex.I]
private def IX : Qubit := !![0,Complex.I;Complex.I,0]
private def Z : Qubit := !![1,0;0,-1]

private def physicalSource (N : ℕ) (ε g : ℝ) : List (Spin N) :=
  interleaved N ((1/2 : ℝ) • ((1+g) • IZ + ε • IX))
    ((1/2 : ℝ) • ((g-1) • IZ + ε • IX)) ++
      List.ofFn (fun e : Fin (N-1) =>
        g • (Complex.I • (slot (edgeLeft e) Z * slot (edgeRight e) Z)))

private def physicalHamiltonian (N : ℕ) (ε g : ℝ) : Spin N :=
  (∑ j : Fin N, slot j (g • IZ + ε • IX)) +
    ∑ e : Fin (N-1), g • (Complex.I • (slot (edgeLeft e) Z * slot (edgeRight e) Z))

private theorem source_literal (N : ℕ) (ε g : ℝ) :
    input N ε g = physicalSource N ε g := by
  simp only [input,localA_formula,localB_formula,physicalSource]
  rfl

private theorem hamiltonian_literal (N : ℕ) (ε g : ℝ) :
    hamiltonian N ε g = physicalHamiltonian N ε g := by
  rfl

/-- The full analytic tail belongs to the literal physical A/B/ZZ input,
with the normalized leading matrix expanded in the conclusion. -/
theorem literal_physical_global_tail (N k : ℕ) (ε g t : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    let hs := recursiveSuzukiGenerators (physicalSource N ε g) k
    let H := physicalHamiltonian N ε g
    ‖(pfLeftGenerator hs t-H) - t^(2*(k+1)) •
      (((2*k+3 : ℕ) : ℝ) • (suzukiSeries hs (2*k+3) -
        (((2*k+3).factorial : ℝ)⁻¹) • H^(2*k+3)))‖ ≤
      ((N : ℝ)*|ε| *(9*(5 : ℝ)^k)) *
        (|t| * (192*((5 : ℝ)^k)^2))^(2*k+3) / ((2*k+3).factorial : ℝ) *
          Real.exp (|t| * (192*((5 : ℝ)^k)^2)) := by
  have h := originalDefect_taylor_tail N k ε g t hε hg
  simpa only [source_literal,hamiltonian_literal,originalLeading,leadingCoefficient,
    prefixConeRate,show 2*(k+1)+1=2*k+3 by omega] using! h

/-- The coefficient sum is over every original position and converges for
all real parameters and all real times, without a unit-domain premise. -/
theorem actual_prefix_series_all_real (N k : ℕ) (ε g t : ℝ) :
    let hs := recursiveSuzukiGenerators (input N ε g) k
    HasSum (fun n : ℕ => t^n •
      ((∑ j : Fin hs.length, pfConjCoeff (hs.take j.val) (hs.getD j.val 0) n) -
        (if n=0 then hamiltonian N ε g else 0)))
      (pfLeftGenerator hs t-hamiltonian N ε g) := by
  simpa only [originalDefectCoefficient_eval,prefixCoefficient] using!
    originalDefectCoefficient_hasSum N k ε g t

/-- Charging the unchanged list retains both the perturbation factor and
linear system-size dependence in every normalized coefficient. -/
theorem actual_all_coefficients_and_charged_length (N k n : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    let hs := recursiveSuzukiGenerators (input N ε g) k
    hs.length = 2*(3*N-1)*5^k ∧
      ‖(∑ j : Fin hs.length, pfConjCoeff (hs.take j.val) (hs.getD j.val 0) n) -
        (if n=0 then hamiltonian N ε g else 0)‖ ≤
      (N : ℝ)*|ε| *(9*(5 : ℝ)^k)*(192*((5 : ℝ)^k)^2)^n/(n.factorial : ℝ) := by
  try dsimp only
  constructor
  · have h := congrArg List.length (taggedStages_map_actual N k ε g)
    simpa only [List.length_map,taggedStages_length] using! h.symm
  · simpa only [originalDefectCoefficient_eval,prefixCoefficient,prefixConeRate] using!
      originalDefectCoefficient_eval_norm N k n ε g hε hg

/-- Low-order cancellation and the first coefficient are derived from the
actual recursive Suzuki word, with d rather than d! multiplying D. -/
theorem actual_automatic_matching_and_leading (N k : ℕ) (ε g : ℝ) :
    let hs := recursiveSuzukiGenerators (input N ε g) k
    let H := hamiltonian N ε g
    (∀ n < 2*(k+1),
      (∑ j : Fin hs.length, pfConjCoeff (hs.take j.val) (hs.getD j.val 0) n) -
        (if n=0 then H else 0) = 0) ∧
      (∑ j : Fin hs.length,
        pfConjCoeff (hs.take j.val) (hs.getD j.val 0) (2*(k+1))) =
        ((2*k+3 : ℕ) : ℝ) • (suzukiSeries hs (2*k+3) -
          (((2*k+3).factorial : ℝ)⁻¹) • H^(2*k+3)) := by
  try dsimp only
  constructor
  · intro n hn
    simpa only [originalDefectCoefficient_eval,prefixCoefficient] using!
      originalDefectCoefficient_eval_low_zero N k n ε g hn
  · have h := originalDefectCoefficient_eval_leading N k ε g
    simpa only [originalDefectCoefficient_eval,prefixCoefficient,
      ite_eq_right (by omega : 2*(k+1) ≠ 0),sub_zero,originalLeading,leadingCoefficient,
      show 2*(k+1)+1=2*k+3 by omega] using! h

/-- The first level has the explicit rate 192 and cubic-tail constant
31850496; the matrix on the left is the literal normalized cubic defect. -/
theorem lowest_order_numeric_tail (N : ℕ) (ε g t : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) (ht : |t| ≤ (192 : ℝ)⁻¹) :
    prefixConeRate 0 = 192 ∧ originalDefectTailConstant 0 = 31850496 ∧
      let hs := recursiveSuzukiGenerators (input N ε g) 0
      let H := hamiltonian N ε g
      ‖(pfLeftGenerator hs t-H) - t^2 •
        ((3 : ℝ) • (suzukiSeries hs 3 - (1/6 : ℝ) • H^3))‖ ≤
          (N : ℝ)*|ε| *31850496*|t|^3 := by
  have hR : prefixConeRate 0 = 192 := by norm_num [prefixConeRate]
  have hC : originalDefectTailConstant 0 = 31850496 := by
    norm_num [originalDefectTailConstant,prefixConeRate]
  refine ⟨hR,hC,?_⟩
  have h := originalDefect_taylor_tail_small_window N 0 ε g t hε hg (by simpa [hR] using! ht)
  norm_num [originalLeading,leadingCoefficient,hC] at h
  exact h

/-- Both signs of the physical fields and of time are covered at the unit
corners; no individual-stage norm-at-most-one premise is inserted. -/
theorem signed_unit_corner_tail (N : ℕ) (sε sg st τ : ℝ)
    (hε : |sε|=1) (hg : |sg|=1) (hst : |st|=1) (hτ : |τ| ≤ (192 : ℝ)⁻¹) :
    let hs := recursiveSuzukiGenerators (input N sε sg) 0
    let H := hamiltonian N sε sg
    ‖(pfLeftGenerator hs (st*τ)-H) - (st*τ)^2 •
      ((3 : ℝ) • (suzukiSeries hs 3 - (1/6 : ℝ) • H^3))‖ ≤
        (N : ℝ)*31850496*|τ|^3 := by
  have ht : |st*τ| ≤ (192 : ℝ)⁻¹ := by simpa only [abs_mul,hst,one_mul] using! hτ
  have h := (lowest_order_numeric_tail N sε sg (st*τ) hε.le hg.le ht).2.2
  simpa only [hε,abs_mul,hst,one_mul,mul_one] using! h

/-- Zero transverse field makes the actual full left defect vanish for
every real coupling and time, by its exact projection and actual HasSum. -/
theorem zero_transverse_actual_defect (N k : ℕ) (g t : ℝ) :
    pfLeftGenerator (recursiveSuzukiGenerators (input N 0 g) k) t = hamiltonian N 0 g := by
  have hz (n : ℕ) : jointEval 0 g (originalDefectCoefficient N k n) = 0 := by
    rw [jointEval_apply,TrotterNearOppositeResearch.polynomialEval_zero,
      originalDefectCoefficient_epsilon_constant_zero]
  have hs := originalDefectCoefficient_hasSum N k 0 g t
  simp_rw [hz,smul_zero] at hs
  exact sub_eq_zero.mp (hs.unique (hasSum_zero : HasSum (fun _ : ℕ => (0 : Spin N)) 0))

/-- The empty physical register has no charged stages and no defect,
without restricting either physical parameter or time. -/
theorem empty_register_actual_defect (k : ℕ) (ε g t : ℝ) :
    (recursiveSuzukiGenerators (input 0 ε g) k).length = 0 ∧
      pfLeftGenerator (recursiveSuzukiGenerators (input 0 ε g) k) t = 0 ∧
        hamiltonian 0 ε g = 0 := by
  have hl : (recursiveSuzukiGenerators (input 0 ε g) k).length = 0 := by
    have h := congrArg List.length (taggedStages_map_actual 0 k ε g)
    simpa only [List.length_map,taggedStages_length,Nat.mul_zero,Nat.zero_mul,Nat.zero_sub] using! h.symm
  have he := List.eq_nil_iff_length_eq_zero.mpr hl
  exact ⟨hl,by rw [he]; rfl,by simp [hamiltonian]⟩

/-- The actual zero-time defect cancels for arbitrary real fields. -/
theorem zero_time_actual_defect (N k : ℕ) (ε g : ℝ) :
    pfLeftGenerator (recursiveSuzukiGenerators (input N ε g) k) 0 = hamiltonian N ε g := by
  have h := originalDefectCoefficient_jet N k 0 ε g
  simpa only [iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,originalDefectCoefficient_zero,
    map_zero,smul_zero,sub_eq_zero] using! h

#print axioms literal_physical_global_tail
#print axioms actual_prefix_series_all_real
#print axioms actual_all_coefficients_and_charged_length
#print axioms actual_automatic_matching_and_leading
#print axioms lowest_order_numeric_tail
#print axioms signed_unit_corner_tail
#print axioms zero_transverse_actual_defect
#print axioms empty_register_actual_defect
#print axioms zero_time_actual_defect

end TrotterNonquadraticDefectTailTests
