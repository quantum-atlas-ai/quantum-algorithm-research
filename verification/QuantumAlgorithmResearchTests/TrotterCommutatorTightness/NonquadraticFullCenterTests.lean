import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticFullCenter
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticFullCenterTests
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
    hamiltonian N ε g = physicalHamiltonian N ε g := by rfl

private theorem leading_literal (N k : ℕ) (ε g : ℝ) :
    originalLeading N k ε g =
      suzukiSeries (recursiveSuzukiGenerators (input N ε g) k) (2*k+3) -
        (((2*k+3).factorial : ℝ)⁻¹) • (hamiltonian N ε g)^(2*k+3) := by
  simp only [originalLeading,leadingCoefficient,show 2*(k+1)+1=2*k+3 by omega]

/-- The full centre, unitarity and exact fee concern one literal physical
A/B/ZZ execution list. D is the actual normalized coefficient of that list. -/
theorem literal_full_center_and_execution (N k r : ℕ) (ε g t : ℝ)
    (hr : 0 < r) (hε : |ε| ≤ 1) (hg : |g| ≤ 1)
    (ht : |t| ≤ (192*((5 : ℝ)^k)^2)⁻¹) :
    let hs := recursiveSuzukiGenerators (physicalSource N ε g) k
    let H := physicalHamiltonian N ε g
    let D := suzukiSeries hs (2*k+3) - (((2*k+3).factorial : ℝ)⁻¹) • H^(2*k+3)
    let w := recursiveSuzukiWord (physicalSource N ε g) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length = r*(2*(3*N-1)*5^k) ∧
      ‖NormedSpace.exp ((-t) • H)*w.prod -
        NormedSpace.exp (((r : ℝ)*(t/r)^(2*k+3)) • D)‖ ≤
        (N : ℝ)*|ε| *originalFullCenterConstant k*|t|^(2*k+4)/(r : ℝ)^(2*k+2) := by
  have hc := recursive_suzuki_actual_simulation_and_cost (Fin N → Fin 2)
    (input N ε g) k r t (input_antiHermitian N ε g) hr
  have hb := originalWord_full_exponential_center N k r ε g t hr hε hg
    (by simpa only [prefixConeRate] using! ht)
  try dsimp only at hc ⊢
  refine ⟨?_,?_,?_⟩
  · simpa only [source_literal] using! hc.1
  · have hl := hc.2.1
    rw [input_length] at hl
    simpa only [source_literal] using! hl
  · simpa only [leading_literal,source_literal,hamiltonian_literal] using! hb

/-- One repetition retains the sharper one-step constant, with no crossing
loss; the target remains the literal executed product. -/
theorem one_repetition_local_constant (N k : ℕ) (ε g t : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) (ht : |t| ≤ (prefixConeRate k)⁻¹) :
    let hs := recursiveSuzukiGenerators (input N ε g) k
    let H := hamiltonian N ε g
    let D := suzukiSeries hs (2*k+3) - (((2*k+3).factorial : ℝ)⁻¹) • H^(2*k+3)
    ‖NormedSpace.exp ((-t) • H)*(recursiveSuzukiWord (input N ε g) k t 1).prod -
      NormedSpace.exp ((t^(2*k+3)) • D)‖ ≤
      (N : ℝ)*|ε| *originalLocalCenterConstant k*|t|^(2*k+4) := by
  try dsimp only
  rw [originalWord_execution_product,Nat.cast_one,div_one,pow_one,← leading_literal]
  exact originalWord_exponential_center N k ε g t hε hg ht

/-- Numeric k=0 constants check both integrations and the full-word
crossing loss. The accumulated centre has coefficient t^3/r^2. -/
theorem lowest_order_numeric_center (N r : ℕ) (ε g t : ℝ)
    (hr : 0 < r) (hε : |ε| ≤ 1) (hg : |g| ≤ 1) (ht : |t| ≤ (192 : ℝ)⁻¹) :
    relativeGeneratorTailConstant 0 = 31856796 ∧
      originalLocalCenterConstant 0 = 7964199 ∧ originalFullCenterConstant 0 = 7966299 ∧
      let hs := recursiveSuzukiGenerators (input N ε g) 0
      let H := hamiltonian N ε g
      let D := suzukiSeries hs 3 - (1/6 : ℝ) • H^3
      ‖NormedSpace.exp ((-t) • H)*(recursiveSuzukiWord (input N ε g) 0 t r).prod -
        NormedSpace.exp ((t^3/(r : ℝ)^2) • D)‖ ≤
        (N : ℝ)*|ε| *7966299*|t|^4/(r : ℝ)^2 := by
  have hc : relativeGeneratorTailConstant 0 = 31856796 ∧
      originalLocalCenterConstant 0 = 7964199 ∧ originalFullCenterConstant 0 = 7966299 := by
    norm_num [relativeGeneratorTailConstant,originalDefectTailConstant,prefixConeRate,
      originalLocalCenterConstant,originalFullCenterConstant,leadingCommutatorConstant,
      nonquadraticBudgetConstant,extensionConstant,rho_zero]
  refine ⟨hc.1,hc.2.1,hc.2.2,?_⟩
  have he : (r : ℝ)*(t/(r : ℝ))^3 = t^3/(r : ℝ)^2 := by
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  have h := originalWord_full_exponential_center N 0 r ε g t hr hε hg
    (by simpa only [prefixConeRate,pow_zero,one_pow,mul_one] using! ht)
  simpa only [leading_literal,hc.2.2,Nat.mul_zero,Nat.zero_add,he,
    show (((3 : ℕ).factorial : ℝ)⁻¹)=(1/6 : ℝ) by norm_num] using! h

/-- All signed unit field corners and both signs of the total time use the
actual repeated product and the sign-preserving cubic centre. -/
theorem signed_unit_full_center (N r : ℕ) (sε sg st τ : ℝ)
    (hr : 0 < r) (hε : |sε|=1) (hg : |sg|=1) (hst : |st|=1)
    (hτ : |τ| ≤ (192 : ℝ)⁻¹) :
    let hs := recursiveSuzukiGenerators (input N sε sg) 0
    let H := hamiltonian N sε sg
    let D := suzukiSeries hs 3 - (1/6 : ℝ) • H^3
    ‖NormedSpace.exp ((-(st*τ)) • H)*
      (recursiveSuzukiWord (input N sε sg) 0 (st*τ) r).prod -
      NormedSpace.exp (((st*τ)^3/(r : ℝ)^2) • D)‖ ≤
      (N : ℝ)*7966299*|τ|^4/(r : ℝ)^2 := by
  have ht : |st*τ| ≤ (192 : ℝ)⁻¹ := by simpa only [abs_mul,hst,one_mul] using! hτ
  have h := (lowest_order_numeric_center N r sε sg (st*τ) hr hε.le hg.le ht).2.2.2
  simpa only [hε,abs_mul,hst,one_mul,mul_one] using! h

/-- Zero transverse field gives exact relative execution on the stated
uniform window, including all positive repetition counts. -/
theorem zero_transverse_full_execution (N k r : ℕ) (g t : ℝ)
    (hr : 0 < r) (hg : |g| ≤ 1) (ht : |t| ≤ (prefixConeRate k)⁻¹) :
    NormedSpace.exp ((-t) • hamiltonian N 0 g)*
      (recursiveSuzukiWord (input N 0 g) k t r).prod = 1 := by
  have h := originalWord_full_exponential_center N k r 0 g t hr (by norm_num) hg ht
  have hz : originalLeading N k 0 g = 0 := by
    rw [originalLeading_eq_epsilonCore,zero_smul]
  have he : ‖NormedSpace.exp ((-t) • hamiltonian N 0 g)*
      (recursiveSuzukiWord (input N 0 g) k t r).prod - 1‖ ≤ 0 := by
    simpa only [hz,smul_zero,NormedSpace.exp_zero,abs_zero,mul_zero,zero_mul,zero_div] using! h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

private theorem recursive_empty (k : ℕ) :
    recursiveSuzukiGenerators ([] : List (Spin 0)) k = [] := by
  induction k with
  | zero => simp [recursiveSuzukiGenerators]
  | succ k ih => simp [recursiveSuzukiGenerators,ih]

/-- The empty physical register is exact outside the small-time and unit
parameter domains too, including zero repetitions. -/
theorem empty_register_full_execution (k r : ℕ) (ε g t : ℝ) :
    (recursiveSuzukiWord (input 0 ε g) k t r).prod = 1 ∧
      NormedSpace.exp ((-t) • hamiltonian 0 ε g)*
        (recursiveSuzukiWord (input 0 ε g) k t r).prod = 1 := by
  have hi : input 0 ε g = [] := List.eq_nil_iff_length_eq_zero.mpr (by
    simpa only [Nat.mul_zero,Nat.zero_mul,Nat.zero_sub] using! input_length 0 ε g)
  have hw : (recursiveSuzukiWord (input 0 ε g) k t r).prod = 1 := by
    rw [originalWord_execution_product,hi,recursive_empty]
    simp [suzukiExponentialWord]
  exact ⟨hw,by simp [hw,hamiltonian]⟩

/-- Every repetition count at time zero executes the identity, independently
of the physical fields and of the register size. -/
theorem zero_time_full_execution (N k r : ℕ) (ε g : ℝ) :
    (recursiveSuzukiWord (input N ε g) k 0 r).prod = 1 ∧
      NormedSpace.exp ((-(0 : ℝ)) • hamiltonian N ε g)*
        (recursiveSuzukiWord (input N ε g) k 0 r).prod = 1 := by
  have hw : (recursiveSuzukiWord (input N ε g) k 0 r).prod = 1 := by
    simp [originalWord_execution_product,suzukiExponentialWord]
  exact ⟨hw,by simp [hw]⟩

/-- A direct zero-repetition boundary sanity check, including the empty
crossing sum. It does not rely on the segmented reordering theorem. -/
theorem zero_repetitions_and_crossings (N k : ℕ) (ε g t : ℝ) :
    recursiveSuzukiWord (input N ε g) k t 0 = [] ∧
      (recursiveSuzukiWord (input N ε g) k t 0).prod = 1 ∧
      (∀ U V Q : Spin N, ‖U^0-V^0*Q^0‖ = 0 ∧
        (∑ j ∈ Finset.range 0, ‖Q*V^j-V^j*Q‖) = 0) := by
  simp [recursiveSuzukiWord]

#print axioms literal_full_center_and_execution
#print axioms one_repetition_local_constant
#print axioms lowest_order_numeric_center
#print axioms signed_unit_full_center
#print axioms zero_transverse_full_execution
#print axioms empty_register_full_execution
#print axioms zero_time_full_execution
#print axioms zero_repetitions_and_crossings

end TrotterNonquadraticFullCenterTests
