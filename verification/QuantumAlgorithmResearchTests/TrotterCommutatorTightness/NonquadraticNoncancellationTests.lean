import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticNoncancellation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace TrotterNonquadraticNoncancellationTests
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterNonquadraticResearch TrotterNearOppositeResearch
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

/-- The two explicit minima constrain actual total time and the actual
unsaturated N|epsilon| scale. Both norm bounds concern the same physical
execution product, retaining every original exponential visit. -/
theorem literal_weak_coupling_two_sided (N k r : ℕ) (ε g t : ℝ)
    (hr : 0 < r) (hε : |ε| ≤ perturbationWindow k)
    (hg : |g| ≤ couplingLeadingWindow k)
    (ht : |t| ≤ min (192*((5 : ℝ)^k)^2)⁻¹
      (leadingConstant k/(16*(originalFullCenterConstant k+1))))
    (hx : (N : ℝ)*|ε| *|t|^(2*k+3)/(r : ℝ)^(2*k+2) ≤
      min (1/(nonquadraticBudgetConstant k/(2*k+3)+1))
        (leadingConstant k/(24*(nonquadraticBudgetConstant k/(2*k+3)+1)^2))) :
    let w := recursiveSuzukiWord (physicalSource N ε g) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length = r*(2*(3*N-1)*5^k) ∧
      ((N : ℝ)*|ε| *|t|^(2*k+3)/(r : ℝ)^(2*k+2))*leadingConstant k/8 ≤
        ‖w.prod-NormedSpace.exp (t • physicalHamiltonian N ε g)‖ ∧
      ‖w.prod-NormedSpace.exp (t • physicalHamiltonian N ε g)‖ ≤
        ((N : ℝ)*|ε| *|t|^(2*k+3)/(r : ℝ)^(2*k+2))*
          (nonquadraticBudgetConstant k/(2*k+3)) := by
  have ht' : |t| ≤ noncancellationTimeWindow k := by
    simpa only [noncancellationTimeWindow,prefixConeRate] using! ht
  have hx' : noncancellationScale N k r ε t ≤ noncancellationSizeWindow k := by
    simpa only [noncancellationScale,noncancellationSizeWindow,noncancellationLeadingRate,
      div_eq_mul_inv,mul_assoc] using! hx
  have h := originalWord_noncancellation_two_sided N k r ε g t hr hε hg ht' hx'
  simpa only [source_literal,hamiltonian_literal,noncancellationScale,
    noncancellationLeadingRate,div_eq_mul_inv,mul_assoc] using! h

/-- The lower bound is strictly positive when the register, perturbation
and signed total time are nonzero. Thus the actual repeated word really
differs from the ideal evolution on the explicit window. -/
theorem genuine_nonzero_execution (N k r : ℕ) (ε g t : ℝ)
    (hN : 0 < N) (hε0 : ε ≠ 0) (ht0 : t ≠ 0) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (hg : |g| ≤ couplingLeadingWindow k)
    (ht : |t| ≤ min (192*((5 : ℝ)^k)^2)⁻¹
      (leadingConstant k/(16*(originalFullCenterConstant k+1))))
    (hx : (N : ℝ)*|ε| *|t|^(2*k+3)/(r : ℝ)^(2*k+2) ≤
      min (1/(nonquadraticBudgetConstant k/(2*k+3)+1))
        (leadingConstant k/(24*(nonquadraticBudgetConstant k/(2*k+3)+1)^2))) :
    (recursiveSuzukiWord (input N ε g) k t r).prod ≠
      NormedSpace.exp (t • hamiltonian N ε g) := by
  have ht' : |t| ≤ noncancellationTimeWindow k := by
    simpa only [noncancellationTimeWindow,prefixConeRate] using! ht
  have hx' : noncancellationScale N k r ε t ≤ noncancellationSizeWindow k := by
    simpa only [noncancellationScale,noncancellationSizeWindow,noncancellationLeadingRate,
      div_eq_mul_inv,mul_assoc] using! hx
  have hl := originalWord_noncancellation_lower N k r ε g t hr hε hg ht' hx'
  have hscale : 0 < noncancellationScale N k r ε t := by
    unfold noncancellationScale
    exact mul_pos (mul_pos (by exact_mod_cast hN) (abs_pos.mpr hε0))
      (div_pos (pow_pos (abs_pos.mpr ht0) _)
        (pow_pos (by exact_mod_cast hr) _))
  have hpos : 0 < noncancellationScale N k r ε t*leadingConstant k/8 :=
    div_pos (mul_pos hscale (leadingConstant_pos k)) (by norm_num)
  intro he
  rw [he,sub_self,norm_zero] at hl
  exact (not_le_of_gt hpos) hl

#print axioms literal_weak_coupling_two_sided
#print axioms genuine_nonzero_execution

end TrotterNonquadraticNoncancellationTests
