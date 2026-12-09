import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSaturation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath.BornBridge

/-! Literal physical-source consumers of the saturated actual-word bounds.
The only total-time restriction in the all-size theorem is the saturation
window; no extensive-scale smallness assumption is supplied. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticSaturationTests
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterNonquadraticResearch
open TrotterNearOppositeResearch
open TrotterConnectedIsingResearch (edgeLeft edgeRight)
open scoped Classical BigOperators Kronecker Matrix.Norms.L2Operator

private abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Spin (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ
private def Z : Qubit := !![1,0;0,-1]
private def iZ : Qubit := !![Complex.I,0;0,-Complex.I]
private def iX : Qubit := !![0,Complex.I;Complex.I,0]
private def A (ε g : ℝ) : Qubit := (1/2 : ℝ) • ((1+g) • iZ+ε • iX)
private def B (ε g : ℝ) : Qubit := (1/2 : ℝ) • ((g-1) • iZ+ε • iX)
private def physicalSource (N : ℕ) (ε g : ℝ) : List (Spin N) :=
  interleaved N (A ε g) (B ε g) ++ List.ofFn (fun e : Fin (N-1) =>
    g • (Complex.I • (slot (edgeLeft e) Z*slot (edgeRight e) Z)))
private def physicalH (N : ℕ) (ε g : ℝ) : Spin N :=
  ε • (∑ j : Fin N,slot j iX)+g • (∑ j : Fin N,slot j iZ)+
    g • (∑ e : Fin (N-1),Complex.I • (slot (edgeLeft e) Z*slot (edgeRight e) Z))

private theorem A_eq (ε g : ℝ) : localA ε g=A ε g := by rw [localA_formula]; rfl
private theorem B_eq (ε g : ℝ) : localB ε g=B ε g := by rw [localB_formula]; rfl
private theorem source_eq (N : ℕ) (ε g : ℝ) : input N ε g=physicalSource N ε g := by
  simp only [input,physicalSource,A_eq,B_eq]
  rfl
private theorem H_eq (N : ℕ) (ε g : ℝ) : hamiltonian N ε g=physicalH N ε g := by
  change (∑ j : Fin N,slot j (g • iZ+ε • iX))+
    ∑ e : Fin (N-1),g • (Complex.I • (slot (edgeLeft e) Z*slot (edgeRight e) Z)) = _
  simp only [physicalH,slot_add,slot_smul,Finset.sum_add_distrib,← Finset.smul_sum]
  abel

/-- Literal matrices fix both half factors, both Pauli axes, and the
two-distinct-slot ZZ source before the error theorem is consumed. -/
theorem physical_source_and_hamiltonian (N : ℕ) (ε g : ℝ) :
    localA ε g=A ε g ∧ localB ε g=B ε g ∧
      input N ε g=physicalSource N ε g ∧ (physicalSource N ε g).sum=physicalH N ε g := by
  refine ⟨A_eq ε g,B_eq ε g,source_eq N ε g,?_⟩
  rw [← source_eq,input_sum,H_eq]

/-- The extensive scale is expanded in both bounds on exactly the same
literal original word. No condition on N times epsilon is an input. -/
theorem physical_saturated_execution (N k r : ℕ) (ε g t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (hg : |g| ≤ couplingLeadingWindow k)
    (ht : |t| ≤ saturationTimeWindow k) :
    let w := recursiveSuzukiWord (physicalSource N ε g) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length=r*(2*(3*N-1)*5^k) ∧
      saturationLowerConstant k * min 1
        ((N : ℝ)*|ε| * (|t|^(2*k+3)/(r : ℝ)^(2*k+2))) ≤
          ‖w.prod-NormedSpace.exp (t • physicalH N ε g)‖ ∧
      ‖w.prod-NormedSpace.exp (t • physicalH N ε g)‖ ≤
        min 2 (((N : ℝ)*|ε| * (|t|^(2*k+3)/(r : ℝ)^(2*k+2)))*
          (nonquadraticBudgetConstant k/(2*k+3))) := by
  simpa only [source_eq,H_eq,noncancellationScale,noncancellationLeadingRate] using!
    originalWord_saturation_two_sided N k r ε g t hr hε hg ht

/-- One fixed nonzero coupling and perturbation work for all positive N
and r, at either sign of the fixed half-window time. -/
theorem fixed_signed_time_family (N k r : ℕ) (negative : Bool) (hN : 0 < N) (hr : 0 < r) :
    let ε := perturbationWindow k/2
    let g := couplingLeadingWindow k/2
    let t := if negative then -(saturationTimeWindow k/2) else saturationTimeWindow k/2
    0 < ‖(recursiveSuzukiWord (physicalSource N ε g) k t r).prod-
      NormedSpace.exp (t • physicalH N ε g)‖ ∧
      ∀ X ∈ physicalSource N ε g, ‖X‖ ≤ 1 := by
  try dsimp only
  let ep := perturbationWindow k/2
  let gg := couplingLeadingWindow k/2
  let tt := if negative then -(saturationTimeWindow k/2) else saturationTimeWindow k/2
  have hep : 0 < ep := div_pos (perturbationWindow_pos k) (by norm_num)
  have hgg : 0 < gg := div_pos (couplingLeadingWindow_pos k) (by norm_num)
  have htime := saturationTimeWindow_pos k
  have he : |ep| ≤ perturbationWindow k := by
    rw [abs_of_pos hep]; dsimp [ep]; linarith [perturbationWindow_pos k]
  have hg : |gg| ≤ couplingLeadingWindow k := by
    rw [abs_of_pos hgg]; dsimp [gg]; linarith [couplingLeadingWindow_pos k]
  have htpos : 0 < |tt| := by
    cases negative <;> simpa [tt,abs_of_pos (div_pos htime (by norm_num : (0 : ℝ)<2))] using!
      (div_pos htime (by norm_num : (0 : ℝ)<2))
  have ht : |tt| ≤ saturationTimeWindow k := by
    cases negative <;> simp only [tt,Bool.false_eq_true,ite_false,ite_true,abs_neg,
      abs_of_pos (div_pos htime (by norm_num : (0 : ℝ)<2))] <;> linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hx : 0 < noncancellationScale N k r ep tt := by
    dsimp [noncancellationScale]
    exact mul_pos (mul_pos hNr (abs_pos.mpr (ne_of_gt hep)))
      (div_pos (pow_pos htpos _) (pow_pos hrR _))
  have hl := originalWord_saturation_lower N k r ep gg tt hr he hg ht
  have hp : 0 < saturationLowerConstant k*min 1 (noncancellationScale N k r ep tt) :=
    mul_pos (saturationLowerConstant_pos k) (lt_min (by norm_num) hx)
  refine ⟨?_,?_⟩
  · simpa only [source_eq,H_eq,ep,gg,tt] using! lt_of_lt_of_le hp hl
  · simpa only [source_eq] using! fixed_coupled_input_norms N k

private theorem empty_stages (k : ℕ) : recursiveSuzukiGenerators ([] : List (Spin 0)) k=[] := by
  induction k with
  | zero => simp [recursiveSuzukiGenerators]
  | succ k ih => simp [recursiveSuzukiGenerators,ih]

/-- The zero-spin register is exact even outside all parameter windows,
and has zero charged visits at every repetition count. -/
theorem empty_physical_register (k r : ℕ) (ε g t : ℝ) :
    (recursiveSuzukiWord (physicalSource 0 ε g) k t r).prod=1 ∧
      (recursiveSuzukiWord (physicalSource 0 ε g) k t r).length=0 ∧
      ‖(recursiveSuzukiWord (physicalSource 0 ε g) k t r).prod-
        NormedSpace.exp (t • physicalH 0 ε g)‖=0 := by
  have hs : physicalSource 0 ε g=[] := by simp [physicalSource,interleaved,interleavedTags,liftTags]
  have hh : physicalH 0 ε g=0 := by simp [physicalH]
  simp [hs,hh,recursiveSuzukiWord,empty_stages]

/-- The raw tuple zero theorem certifies exact simulation on the entire
epsilon-zero line, without a restriction on g or total time. -/
theorem zero_transverse_physical_exact (N k r : ℕ) (g t : ℝ) (hr : 0 < r) :
    (recursiveSuzukiWord (physicalSource N 0 g) k t r).prod=
      NormedSpace.exp (t • physicalH N 0 g) := by
  have hb : budget N k 0 g ≤ 0 := by
    unfold budget
    have h := budget_ordered_prefix_le_raw
      (recursiveSuzukiGenerators (input N 0 g) k) (2*(k+1))
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,raw_original_zero_epsilon] at h
    exact h
  have he := (original_execution N k r 0 g t hr).2.2
  have hzero : ‖(recursiveSuzukiWord (input N 0 g) k t r).prod-
      NormedSpace.exp (t • hamiltonian N 0 g)‖ ≤ 0 := by
    apply he.trans
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hb (by positivity)) (by positivity)
  have hEq := sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
  simpa only [source_eq,H_eq] using! hEq

/-- Zero elapsed time still retains all charged visits. -/
theorem zero_time_keeps_tariff (N k r : ℕ) (ε g : ℝ) (hr : 0 < r) :
    let w := recursiveSuzukiWord (physicalSource N ε g) k 0 r
    w.prod=1 ∧ NormedSpace.exp ((0 : ℝ) • physicalH N ε g)=1 ∧
      w.length=r*(2*(3*N-1)*5^k) := by
  have hp : (recursiveSuzukiWord (physicalSource N ε g) k 0 r).prod=1 := by
    simp [recursiveSuzukiWord]
  refine ⟨hp,by simp,?_⟩
  simpa only [source_eq] using! (original_execution N k r ε g 0 hr).2.1

private def cutTwo (ε g : ℝ) : List (Spin 2) :=
  [slot (0 : Fin 2) (A ε g),slot (0 : Fin 2) (B ε g),
   slot (1 : Fin 2) (A ε g),slot (1 : Fin 2) (B ε g),0]
private theorem cutTwo_eq (ε g : ℝ) :
    cutInput 2 (separatingEdge 1 1 (by decide) (by decide)) ε g=cutTwo ε g := by
  simp [cutInput,cutSourceMatrix,sourceLabels,List.finRange,List.ofFn_succ,
    sourceMatrix,labelJoint,jointA_eval,jointB_eval,separatingEdge,cutTwo,A_eq,B_eq]
private theorem oneSource_eq (ε g : ℝ) :
    physicalSource 1 ε g=[slot (0 : Fin 1) (A ε g),slot (0 : Fin 1) (B ε g)] := by
  simp [physicalSource,interleaved,interleavedTags,liftTags,List.finRange,List.ofFn_succ]

/-- Removing the unique two-spin bond gives an exact physical tensor
product, while its zero bond retains the original ten visits per block. -/
theorem two_site_cut_tensor_and_tariff (k r : ℕ) (ε g t : ℝ) (hr : 0 < r) :
    let c := cutTwo ε g
    let q := NormedSpace.exp ((-t) • physicalH 1 ε g)*
      (recursiveSuzukiWord (physicalSource 1 ε g) k t r).prod
    spinSplitAlg 1 1 (NormedSpace.exp ((-t) • c.sum)*
      (recursiveSuzukiWord c k t r).prod)=q ⊗ₖ q ∧
      (recursiveSuzukiWord c k t r).length=r*(10*5^k) ∧
      (recursiveSuzukiWord (physicalSource 1 ε g) k t r).length+
        (recursiveSuzukiWord (physicalSource 1 ε g) k t r).length=r*(8*5^k) := by
  have ht := cut_relative_tensor 1 1 (by decide) (by decide) k r ε g t
  have hcut : cutInput (1+1) (separatingEdge 1 1 (by decide) (by decide)) ε g=cutTwo ε g :=
    cutTwo_eq ε g
  rw [cutHamiltonian,hcut] at ht
  have hc := cut_execution 2 k r (separatingEdge 1 1 (by decide) (by decide)) ε g t hr
  have hl := (original_execution 1 k r ε g t hr).2.1
  refine ⟨?_,?_,?_⟩
  · simpa only [originalRelativeExecution,source_eq,H_eq] using! ht
  · simpa only [cutTwo_eq] using! hc.2.2
  · rw [← source_eq,hl]
    ring

/-- Zero repetitions mean an empty execution, with no simulation assertion
about the nonzero-time ideal target. -/
theorem zero_repetitions_are_empty (N k : ℕ) (ε g t : ℝ) :
    recursiveSuzukiWord (physicalSource N ε g) k t 0=[] ∧
      (recursiveSuzukiWord (physicalSource N ε g) k t 0).prod=1 := by
  simp [recursiveSuzukiWord]

#print axioms physical_source_and_hamiltonian
#print axioms physical_saturated_execution
#print axioms fixed_signed_time_family
#print axioms empty_physical_register
#print axioms zero_transverse_physical_exact
#print axioms zero_time_keeps_tariff
#print axioms two_site_cut_tensor_and_tariff
#print axioms zero_repetitions_are_empty
end TrotterNonquadraticSaturationTests
