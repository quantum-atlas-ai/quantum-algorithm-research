import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticInput
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Literal physical matrices, two-site bonds and the same charged execution.
The zero-coupling tests retain the additional zero bond position. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticInputTests
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterIntegralResearch
open TrotterNonquadraticResearch
open TrotterConnectedIsingResearch (edgeLeft edgeRight)
open scoped Classical BigOperators Matrix.Norms.L2Operator

private abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Spin (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ

private def physicalZ : Qubit := !![1,0;0,-1]
private def physicalIZ : Qubit := !![Complex.I,0;0,-Complex.I]
private def physicalIX : Qubit := !![0,Complex.I;Complex.I,0]

private def A (ε g : ℝ) : Qubit :=
  (1/2 : ℝ) • ((1+g) • physicalIZ + ε • physicalIX)

private def B (ε g : ℝ) : Qubit :=
  (1/2 : ℝ) • ((g-1) • physicalIZ + ε • physicalIX)

private def source (N : ℕ) (ε g : ℝ) : List (Spin N) :=
  interleaved N (A ε g) (B ε g) ++
    List.ofFn (fun e : Fin (N-1) =>
      g • (Complex.I • (slot (edgeLeft e) physicalZ * slot (edgeRight e) physicalZ)))

private def physicalHamiltonian (N : ℕ) (ε g : ℝ) : Spin N :=
  ε • (∑ j : Fin N, slot j physicalIX) +
    g • (∑ j : Fin N, slot j physicalIZ) +
    g • (∑ e : Fin (N-1),
      Complex.I • (slot (edgeLeft e) physicalZ * slot (edgeRight e) physicalZ))

private theorem axisX_literal : TrotterNearOppositeResearch.axisX = physicalIZ := rfl
private theorem axisY_literal : TrotterNearOppositeResearch.axisY = physicalIX := rfl
private theorem Z_literal : TrotterConnectedIsingResearch.Z = physicalZ := rfl

private theorem A_literal (ε g : ℝ) : localA ε g = A ε g := by
  rw [localA_formula]
  rfl

private theorem B_literal (ε g : ℝ) : localB ε g = B ε g := by
  rw [localB_formula]
  rfl

private theorem source_literal (N : ℕ) (ε g : ℝ) : input N ε g = source N ε g := by
  simp only [input, source, A_literal, B_literal]
  rfl

private theorem hamiltonian_literal (N : ℕ) (ε g : ℝ) :
    hamiltonian N ε g = physicalHamiltonian N ε g := by
  simp only [hamiltonian, physicalHamiltonian, bond, axisX_literal, axisY_literal,
    Z_literal, slot_add, slot_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  abel

/-- The half factors and physical axes are independent literal matrices. -/
theorem literal_local_matrices (ε g : ℝ) :
    localA ε g = (1/2 : ℝ) •
        ((1+g) • !![Complex.I,0;0,-Complex.I] + ε • !![0,Complex.I;Complex.I,0]) ∧
      localB ε g = (1/2 : ℝ) •
        ((g-1) • !![Complex.I,0;0,-Complex.I] + ε • !![0,Complex.I;Complex.I,0]) :=
  ⟨A_literal ε g, B_literal ε g⟩

theorem literal_local_sum (ε g : ℝ) :
    A ε g + B ε g = g • !![Complex.I,0;0,-Complex.I] +
      ε • !![0,Complex.I;Complex.I,0] := by
  rw [← A_literal, ← B_literal, local_sum]
  rfl

/-- A one-site chain contains two source positions and no bond. -/
theorem one_site_source (ε g : ℝ) :
    input 1 ε g = [slot (0 : Fin 1) (A ε g), slot (0 : Fin 1) (B ε g)] := by
  simp [input, interleaved, interleavedTags, liftTags, List.finRange,
    List.ofFn_succ, A_literal, B_literal]

/-- The fifth source position is the actual neighboring ZZ bond. -/
theorem two_site_source (ε g : ℝ) :
    input 2 ε g =
      [slot (0 : Fin 2) (A ε g), slot (0 : Fin 2) (B ε g),
       slot (1 : Fin 2) (A ε g), slot (1 : Fin 2) (B ε g),
       g • (Complex.I • (slot (0 : Fin 2) physicalZ * slot (1 : Fin 2) physicalZ))] := by
  simp [input, interleaved, interleavedTags, liftTags, List.finRange,
    List.ofFn_succ, A_literal, B_literal, bond, Z_literal, edgeLeft, edgeRight]

private theorem two_slot_entry (x y : Fin 2 → Fin 2) :
    (slot (0 : Fin 2) physicalZ * slot (1 : Fin 2) physicalZ) x y =
      physicalZ (x 0) (y 0) * physicalZ (x 1) (y 1) := by
  unfold slot
  rw [Qatlib.Concepts.TensorRegisters.RegisterModel.productMatrix_mul]
  simp [Qatlib.Concepts.TensorRegisters.RegisterModel.productMatrix, Fin.prod_univ_two]

theorem two_site_bond_entry (g : ℝ) (x y : Fin 2 → Fin 2) :
    bond (N := 2) g (0 : Fin 1) x y =
      (g : ℂ) * Complex.I *
        (physicalZ (x 0) (y 0) * physicalZ (x 1) (y 1)) := by
  simp only [bond, Z_literal, edgeLeft, edgeRight, Matrix.smul_apply,
    Complex.real_smul, smul_eq_mul]
  change (g : ℂ) * (Complex.I *
    (slot (0 : Fin 2) physicalZ * slot (1 : Fin 2) physicalZ) x y) = _
  rw [two_slot_entry]
  ring

private def state00 : Fin 2 → Fin 2 := ![0,0]
private def state01 : Fin 2 → Fin 2 := ![0,1]

/-- Equal and opposite diagonal signs detect the two different slots. -/
theorem two_site_bond_diagonal (g : ℝ) :
    bond (N := 2) g (0 : Fin 1) state00 state00 = (g : ℂ) * Complex.I ∧
      bond (N := 2) g (0 : Fin 1) state01 state01 = -((g : ℂ) * Complex.I) := by
  constructor
  · rw [two_site_bond_entry]
    norm_num [physicalZ, state00]
  · rw [two_site_bond_entry]
    norm_num [physicalZ, state01]

/-- A nonzero neighboring bond is not the same-site square i g I. -/
theorem two_site_bond_not_scalar_identity :
    bond (N := 2) (1/6) (0 : Fin 1) ≠
      (1/6 : ℝ) • (Complex.I • (1 : Spin 2)) := by
  intro he
  have h := congrArg (fun M : Spin 2 => M state01 state01) he
  rw [(two_site_bond_diagonal (1/6)).2] at h
  have hi := congrArg Complex.im h
  norm_num [Matrix.smul_apply, Complex.real_smul, smul_eq_mul] at hi

/-- The actual source sum is the longitudinal/transverse/bond Hamiltonian. -/
theorem literal_source_sum (N : ℕ) (ε g : ℝ) :
    (input N ε g).sum =
      ε • (∑ j : Fin N, slot j physicalIX) +
        g • (∑ j : Fin N, slot j physicalIZ) +
        g • (∑ e : Fin (N-1),
          Complex.I • (slot (edgeLeft e) physicalZ * slot (edgeRight e) physicalZ)) := by
  rw [input_sum, hamiltonian_literal]
  rfl

theorem two_site_source_sum (ε g : ℝ) :
    (input 2 ε g).sum =
      ε • (slot (0 : Fin 2) physicalIX + slot (1 : Fin 2) physicalIX) +
        g • (slot (0 : Fin 2) physicalIZ + slot (1 : Fin 2) physicalIZ) +
        g • (Complex.I • (slot (0 : Fin 2) physicalZ * slot (1 : Fin 2) physicalZ)) := by
  simpa [Fin.sum_univ_two, Fin.sum_univ_one, edgeLeft, edgeRight] using!
    literal_source_sum 2 ε g

/-- The zero-coupling source equality retains every zero bond label. -/
theorem zero_coupling_keeps_positions (N : ℕ) (ε : ℝ) :
    input N ε 0 = interleaved N (A ε 0) (B ε 0) ++ List.replicate (N-1) 0 := by
  have hA : TrotterNearOppositeResearch.nearA ε = A ε 0 := by
    simpa only [localA, zero_div, zero_smul, add_zero] using! A_literal ε 0
  have hB : TrotterNearOppositeResearch.nearB ε = B ε 0 := by
    simpa only [localB, zero_div, zero_smul, add_zero] using! B_literal ε 0
  rw [input_zero_coupling]
  simp only [TrotterNearOppositeResearch.nearInput, hA, hB]

theorem two_site_zero_source (ε : ℝ) :
    input 2 ε 0 =
      [slot (0 : Fin 2) (A ε 0), slot (0 : Fin 2) (B ε 0),
       slot (1 : Fin 2) (A ε 0), slot (1 : Fin 2) (B ε 0), 0] := by
  simpa only [zero_smul] using! two_site_source ε 0

/-- The extra zero label still costs ten visits at fourth order. -/
theorem zero_coupling_fifty_vs_forty (ε t : ℝ) :
    (recursiveSuzukiWord (input 2 ε 0) 1 t 1).length = 50 ∧
      (recursiveSuzukiWord (TrotterNearOppositeResearch.nearInput 2 ε) 1 t 1).length = 40 := by
  obtain ⟨_, hnew, _⟩ := original_execution 2 1 1 ε 0 t (by decide)
  have hold := interleaved_word_length 2
    (TrotterNearOppositeResearch.nearA ε) (TrotterNearOppositeResearch.nearB ε) 1 t 1
  constructor
  · simpa using! hnew
  · simpa [TrotterNearOppositeResearch.nearInput] using! hold

theorem literal_zero_coupling_product (N k r : ℕ) (ε t : ℝ) :
    (recursiveSuzukiWord (source N ε 0) k t r).prod =
      (recursiveSuzukiWord (interleaved N (A ε 0) (B ε 0)) k t r).prod := by
  have hA : TrotterNearOppositeResearch.nearA ε = A ε 0 := by
    simpa only [localA, zero_div, zero_smul, add_zero] using! A_literal ε 0
  have hB : TrotterNearOppositeResearch.nearB ε = B ε 0 := by
    simpa only [localB, zero_div, zero_smul, add_zero] using! B_literal ε 0
  simpa only [source_literal, TrotterNearOppositeResearch.nearInput, hA, hB] using!
    zero_coupling_product N k r ε t

theorem literal_zero_coupling_coefficients (N k n : ℕ) (ε : ℝ) :
    suzukiSeries (recursiveSuzukiGenerators (source N ε 0) k) n =
      suzukiSeries (recursiveSuzukiGenerators (interleaved N (A ε 0) (B ε 0)) k) n := by
  have hA : TrotterNearOppositeResearch.nearA ε = A ε 0 := by
    simpa only [localA, zero_div, zero_smul, add_zero] using! A_literal ε 0
  have hB : TrotterNearOppositeResearch.nearB ε = B ε 0 := by
    simpa only [localB, zero_div, zero_smul, add_zero] using! B_literal ε 0
  simpa only [source_literal, TrotterNearOppositeResearch.nearInput, hA, hB] using!
    zero_coupling_suzukiSeries N k n ε

/-- All four signed half-parameter corners satisfy the literal input contract. -/
theorem signed_half_parameter_corners (N : ℕ) :
    ∀ ε ∈ ([1/2,-1/2] : List ℝ), ∀ g ∈ ([1/2,-1/2] : List ℝ),
      ∀ X ∈ source N ε g, Xᴴ = -X ∧ ‖X‖ ≤ 1 := by
  intro ε hε g hg X hX
  have he : |ε| ≤ 1/2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hε
    rcases hε with rfl | rfl <;> norm_num
  have hgg : |g| ≤ 1/2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> norm_num
  rw [← source_literal] at hX
  exact ⟨input_antiHermitian N ε g X hX, input_norm_le_one N ε g he hgg X hX⟩

/-- The returned literal word keeps its own Hamiltonian, tariff and visits. -/
theorem literal_original_execution (N k r : ℕ) (ε g t : ℝ) (hr : 0 < r) :
    let hs := source N ε g
    let w := recursiveSuzukiWord hs k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length = r*(2*(3*N-1)*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • physicalHamiltonian N ε g)‖ ≤
        orderedPrefixBudget (recursiveSuzukiGenerators hs k) (2*k+2) *
          |t|^(2*k+3) / ((2*k+3 : ℝ)*(r : ℝ)^(2*(k+1))) := by
  have h := original_execution N k r ε g t hr
  simpa only [budget, source_literal, hamiltonian_literal,
    show 2*(k+1)=2*k+2 by omega] using! h

#print axioms literal_local_matrices
#print axioms literal_local_sum
#print axioms one_site_source
#print axioms two_site_source
#print axioms two_site_bond_entry
#print axioms two_site_bond_diagonal
#print axioms two_site_bond_not_scalar_identity
#print axioms literal_source_sum
#print axioms two_site_source_sum
#print axioms zero_coupling_keeps_positions
#print axioms two_site_zero_source
#print axioms zero_coupling_fifty_vs_forty
#print axioms literal_zero_coupling_product
#print axioms literal_zero_coupling_coefficients
#print axioms signed_half_parameter_corners
#print axioms literal_original_execution
end TrotterNonquadraticInputTests
