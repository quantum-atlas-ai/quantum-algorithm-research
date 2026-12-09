import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLabels
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.NonquadraticExponentialStability
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLeadingTransport
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Cutting one bond retains the entire original source and execution lists.
Only the selected source dictionary entry is replaced by zero. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

def sourceMatrix (N : ℕ) (ε g : ℝ) (l : SourceLabel N) : RegisterMatrix N :=
  jointEval ε g (labelJoint l)

def cutSourceMatrix {N : ℕ} (e : Fin (N-1)) (ε g : ℝ)
    (l : SourceLabel N) : RegisterMatrix N :=
  if l=Sum.inr e then 0 else sourceMatrix N ε g l

def cutInput (N : ℕ) (e : Fin (N-1)) (ε g : ℝ) : List (RegisterMatrix N) :=
  (sourceLabels N).map (cutSourceMatrix e ε g)

def cutHamiltonian (N : ℕ) (e : Fin (N-1)) (ε g : ℝ) : RegisterMatrix N :=
  (cutInput N e ε g).sum

theorem sourceMatrix_map (N : ℕ) (ε g : ℝ) :
    (sourceLabels N).map (sourceMatrix N ε g) = input N ε g := by
  change (sourceLabels N).map ((jointEval ε g) ∘ labelJoint) = _
  rw [← List.map_map,sourceLabels_map_joint,jointInput_eval]

theorem sourceMatrix_bond {N : ℕ} (e : Fin (N-1)) (ε g : ℝ) :
    sourceMatrix N ε g (Sum.inr e) = bond g e := by
  simp only [sourceMatrix,labelJoint,jointC_eval]

theorem sourceMatrix_antiHermitian (N : ℕ) (ε g : ℝ) (l : SourceLabel N) :
    (sourceMatrix N ε g l)ᴴ = -sourceMatrix N ε g l := by
  apply input_antiHermitian N ε g
  rw [← sourceMatrix_map]
  exact List.mem_map.mpr ⟨l,sourceLabels_mem N l,rfl⟩

theorem cutSourceMatrix_antiHermitian {N : ℕ} (e : Fin (N-1)) (ε g : ℝ)
    (l : SourceLabel N) : (cutSourceMatrix e ε g l)ᴴ = -cutSourceMatrix e ε g l := by
  unfold cutSourceMatrix
  split_ifs
  · simp
  · exact sourceMatrix_antiHermitian N ε g l

theorem cutInput_length (N : ℕ) (e : Fin (N-1)) (ε g : ℝ) :
    (cutInput N e ε g).length = (input N ε g).length := by
  simp only [cutInput,List.length_map,sourceLabels_length,input_length]

theorem cutInput_antiHermitian (N : ℕ) (e : Fin (N-1)) (ε g : ℝ) :
    ∀ X ∈ cutInput N e ε g, Xᴴ = -X := by
  intro X hX
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hX
  exact cutSourceMatrix_antiHermitian e ε g l

private theorem sum_remove_entry {α : Type} [DecidableEq α] {I : Type}
    [Fintype I] [DecidableEq I] (xs : List α) (f : α → Matrix I I ℂ) (c : α)
    (hn : xs.Nodup) (hc : c ∈ xs) :
    (xs.map f).sum-(xs.map (fun l => if l=c then 0 else f l)).sum = f c := by
  induction xs with
  | nil => simp at hc
  | cons l xs ih =>
    obtain ⟨hnot,hn⟩ := List.nodup_cons.mp hn
    by_cases he : l=c
    · subst l
      have hm : xs.map (fun l => if l=c then (0 : Matrix I I ℂ) else f l) = xs.map f := by
        apply List.map_congr_left
        intro l hl
        exact if_neg (by intro h; subst l; exact hnot hl)
      simp [hm]
    · have hct : c ∈ xs := by
        rcases List.mem_cons.mp hc with h | h
        · exact False.elim (he h.symm)
        · exact h
      have hi := ih hn hct
      simp only [List.map_cons,List.sum_cons,if_neg he]
      calc
        _ = (xs.map f).sum-(xs.map (fun l => if l=c then 0 else f l)).sum := by abel
        _ = _ := hi

theorem hamiltonian_sub_cutHamiltonian (N : ℕ) (e : Fin (N-1)) (ε g : ℝ) :
    hamiltonian N ε g-cutHamiltonian N e ε g = bond g e := by
  rw [← input_sum,← sourceMatrix_map]
  exact (sum_remove_entry (sourceLabels N) (sourceMatrix N ε g) (Sum.inr e)
    (sourceLabels_nodup N) (sourceLabels_mem N (Sum.inr e))).trans
      (sourceMatrix_bond e ε g)

theorem cutHamiltonian_antiHermitian (N : ℕ) (e : Fin (N-1)) (ε g : ℝ) :
    (cutHamiltonian N e ε g)ᴴ = -cutHamiltonian N e ε g := by
  have hs (xs : List (RegisterMatrix N)) (h : ∀ X ∈ xs, Xᴴ = -X) :
      xs.sumᴴ = -xs.sum := by
    induction xs with
    | nil => simp
    | cons X xs ih =>
      simp only [List.sum_cons,Matrix.conjTranspose_add,
        h X (List.mem_cons_self),ih (fun Y hY => h Y (List.mem_cons_of_mem X hY)),neg_add]
  exact hs _ (cutInput_antiHermitian N e ε g)

private theorem scaleTagged_map_dictionary {N : ℕ} (xs : List (TaggedStage N))
    (f : SourceLabel N → RegisterMatrix N) (a : ℝ) :
    (scaleTagged a xs).map (fun z => z.1 • f z.2) =
      (xs.map (fun z => z.1 • f z.2)).map (fun X => a • X) := by
  simp only [scaleTagged,List.map_map,Function.comp_def,mul_smul]

/-- This dictionary bridge preserves every repeated and negatively scaled
original stage, independently of the matrix values of source entries. -/
theorem taggedStages_map_dictionary (N k : ℕ) (f : SourceLabel N → RegisterMatrix N) :
    (taggedStages N k).map (fun z => z.1 • f z.2) =
      recursiveSuzukiGenerators ((sourceLabels N).map f) k := by
  induction k with
  | zero =>
    simp only [taggedStages,recursiveSuzukiGenerators,List.map_append,
      scaleTagged_map_dictionary,List.map_reverse,taggedSource,List.map_map,
      Function.comp_def,one_smul]
  | succ k ih =>
    simp only [taggedStages,recursiveSuzukiGenerators,List.map_append,
      scaleTagged_map_dictionary,ih]

private theorem scalar_skew {N : ℕ} (X : RegisterMatrix N) (a : ℝ) (hX : Xᴴ=-X) :
    (a • X)ᴴ = -(a • X) := by
  simp only [Matrix.conjTranspose_smul,star_trivial,hX,smul_neg]

private theorem stage_cut_error {N : ℕ} (e : Fin (N-1)) (ε g h : ℝ)
    (z : TaggedStage N) :
    ‖NormedSpace.exp (h • (z.1 • sourceMatrix N ε g z.2))-
      NormedSpace.exp (h • (z.1 • cutSourceMatrix e ε g z.2))‖ ≤
      |h| * (if z.2=Sum.inr e then |z.1| else 0) * |g| := by
  have hl := skew_exp_lipschitz (z.1 • sourceMatrix N ε g z.2)
    (z.1 • cutSourceMatrix e ε g z.2) h
    (scalar_skew _ _ (sourceMatrix_antiHermitian N ε g z.2))
    (scalar_skew _ _ (cutSourceMatrix_antiHermitian e ε g z.2))
  by_cases he : z.2=Sum.inr e
  · simp only [cutSourceMatrix,if_pos he,smul_zero,sub_zero] at hl
    rw [he,sourceMatrix_bond,norm_smul,Real.norm_eq_abs] at hl
    have hb : ‖NormedSpace.exp (h • (z.1 • bond g e))-NormedSpace.exp 0‖ ≤
        |h| * |z.1| * |g| := by
      calc
        _ ≤ |h| * (|z.1| * ‖bond g e‖) := hl
        _ ≤ |h| * (|z.1| * |g|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (bond_norm_le_abs g e) (abs_nonneg z.1)) (abs_nonneg h)
        _ = _ := by ring
    simpa [cutSourceMatrix,he,sourceMatrix_bond] using hb
  · simp [cutSourceMatrix,he]

private theorem list_cut_error {N : ℕ} (e : Fin (N-1)) (ε g h : ℝ)
    (xs : List (TaggedStage N)) :
    ‖(xs.map (fun z => NormedSpace.exp (h • (z.1 • sourceMatrix N ε g z.2)))).prod-
      (xs.map (fun z => NormedSpace.exp (h • (z.1 • cutSourceMatrix e ε g z.2)))).prod‖ ≤
      |h| * originMass xs (Sum.inr e) * |g| := by
  have he := l2_norm_list_map_prod_sub_prod_le xs
    (fun z => NormedSpace.exp (h • (z.1 • sourceMatrix N ε g z.2)))
    (fun z => NormedSpace.exp (h • (z.1 • cutSourceMatrix e ε g z.2)))
    (fun z _ => l2_norm_unitary_le_one (general_trotter_exp_unitary _ h
      (scalar_skew _ _ (sourceMatrix_antiHermitian N ε g z.2))))
    (fun z _ => l2_norm_unitary_le_one (general_trotter_exp_unitary _ h
      (scalar_skew _ _ (cutSourceMatrix_antiHermitian e ε g z.2))))
  apply he.trans
  clear he
  induction xs with
  | nil => simp [originMass]
  | cons z xs ih =>
    simp only [List.map_cons,List.sum_cons] at *
    calc
      _ ≤ (|h| * (if z.2=Sum.inr e then |z.1| else 0) * |g|) +
        (|h| * originMass xs (Sum.inr e) * |g|) := add_le_add (stage_cut_error e ε g h z) ih
      _ = _ := by simp only [originMass,List.map_cons,List.sum_cons]; ring

theorem cut_segment_stability (N k : ℕ) (e : Fin (N-1)) (ε g h : ℝ) :
    ‖suzukiExponentialWord (recursiveSuzukiGenerators (input N ε g) k) h-
      suzukiExponentialWord (recursiveSuzukiGenerators (cutInput N e ε g) k) h‖ ≤
      rho k * |h| * |g| := by
  have he := list_cut_error e ε g h (taggedStages N k)
  rw [originMass_taggedStages] at he
  have hm (f : SourceLabel N → RegisterMatrix N) :
      ((taggedStages N k).map (fun z => NormedSpace.exp (h • (z.1 • f z.2)))).prod =
        suzukiExponentialWord (recursiveSuzukiGenerators ((sourceLabels N).map f) k) h := by
    rw [suzukiExponentialWord,← taggedStages_map_dictionary]
    simp only [List.map_map,Function.comp_def]
  rw [hm,hm,sourceMatrix_map] at he
  exact he.trans_eq (by ring)

theorem cutStages_antiHermitian (N k : ℕ) (e : Fin (N-1)) (ε g : ℝ) :
    ∀ X ∈ recursiveSuzukiGenerators (cutInput N e ε g) k, Xᴴ = -X :=
  recursiveSuzukiGenerators_antiHermitian _ k (cutInput_antiHermitian N e ε g)

/-- The zero replacement is still an exponential visit at every original
occurrence; the exact original charged execution length is unchanged. -/
theorem cut_execution (N k r : ℕ) (e : Fin (N-1)) (ε g t : ℝ) (hr : 0 < r) :
    let w := recursiveSuzukiWord (cutInput N e ε g) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length = (recursiveSuzukiWord (input N ε g) k t r).length ∧
      w.length = r*(2*(3*N-1)*5^k) := by
  obtain ⟨hu,hl,_⟩ := recursive_suzuki_actual_simulation_and_cost
    (Fin N → Fin 2) (cutInput N e ε g) k r t (cutInput_antiHermitian N e ε g) hr
  obtain ⟨_,hlorig,_⟩ := original_execution N k r ε g t hr
  have hlcut : (recursiveSuzukiWord (cutInput N e ε g) k t r).length =
      r*(2*(3*N-1)*5^k) := by
    simpa only [cutInput_length,input_length] using hl
  exact ⟨hu,hlcut.trans hlorig.symm,hlcut⟩

private theorem execution_product {N : ℕ} (xs : List (RegisterMatrix N))
    (k r : ℕ) (t : ℝ) :
    (recursiveSuzukiWord xs k t r).prod =
      suzukiExponentialWord (recursiveSuzukiGenerators xs k) (t/r)^r := by
  simp [recursiveSuzukiWord,List.prod_flatten,suzukiExponentialWord]

/-- Per-label absolute stage mass, rather than total source length, controls
the repeated actual word difference for every positive repetition count. -/
theorem originalWord_cut_stability (N k r : ℕ) (e : Fin (N-1)) (ε g t : ℝ)
    (hr : 0 < r) :
    ‖(recursiveSuzukiWord (input N ε g) k t r).prod-
      (recursiveSuzukiWord (cutInput N e ε g) k t r).prod‖ ≤
      rho k * |t| * |g| := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hU := pf_word_unitary (recursiveSuzukiGenerators (input N ε g) k) (t/r)
    (recursiveSuzukiGenerators_antiHermitian _ k (input_antiHermitian N ε g))
  have hV := pf_word_unitary (recursiveSuzukiGenerators (cutInput N e ε g) k) (t/r)
    (cutStages_antiHermitian N k e ε g)
  have hp := pf_unitary_power_error _ _ hU hV r
  have hs := cut_segment_stability N k e ε g (t/r)
  rw [execution_product,execution_product]
  apply (hp.trans (mul_le_mul_of_nonneg_left hs hrpos.le)).trans_eq
  rw [abs_div,abs_of_pos hrpos]
  field_simp [ne_of_gt hrpos]

/-- A single missing ZZ bond changes the actual relative execution by a
bound independent of register size and repetition count. No epsilon gain or
small-time hypothesis is claimed. -/
theorem originalWord_cut_relative_stability (N k r : ℕ) (e : Fin (N-1)) (ε g t : ℝ)
    (hr : 0 < r) :
    ‖NormedSpace.exp ((-t) • hamiltonian N ε g)*
        (recursiveSuzukiWord (input N ε g) k t r).prod-
      NormedSpace.exp ((-t) • cutHamiltonian N e ε g)*
        (recursiveSuzukiWord (cutInput N e ε g) k t r).prod‖ ≤
      (rho k+1) * |t| * |g| := by
  let U := NormedSpace.exp ((-t) • hamiltonian N ε g)
  let V := NormedSpace.exp ((-t) • cutHamiltonian N e ε g)
  let W := (recursiveSuzukiWord (input N ε g) k t r).prod
  let Z := (recursiveSuzukiWord (cutInput N e ε g) k t r).prod
  have hU : ‖U‖ ≤ 1 := l2_norm_unitary_le_one
    (general_trotter_exp_unitary _ (-t) (hamiltonian_antiHermitian N ε g))
  have hZ : ‖Z‖ ≤ 1 := l2_norm_unitary_le_one (cut_execution N k r e ε g t hr).1
  have hword : ‖W-Z‖ ≤ rho k * |t| * |g| := originalWord_cut_stability N k r e ε g t hr
  have hideal : ‖U-V‖ ≤ |t| * |g| := by
    have h := skew_exp_lipschitz (hamiltonian N ε g) (cutHamiltonian N e ε g) (-t)
      (hamiltonian_antiHermitian N ε g) (cutHamiltonian_antiHermitian N e ε g)
    rw [abs_neg,hamiltonian_sub_cutHamiltonian] at h
    exact h.trans (mul_le_mul_of_nonneg_left (bond_norm_le_abs g e) (abs_nonneg t))
  change ‖U*W-V*Z‖ ≤ _
  have hid : U*W-V*Z = U*(W-Z)+(U-V)*Z := by noncomm_ring
  rw [hid]
  calc
    _ ≤ ‖U*(W-Z)‖+‖(U-V)*Z‖ := norm_add_le _ _
    _ ≤ ‖U‖*‖W-Z‖+‖U-V‖*‖Z‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 1*‖W-Z‖+‖U-V‖*1 := add_le_add
      (mul_le_mul_of_nonneg_right hU (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hZ (norm_nonneg _))
    _ ≤ rho k * |t| * |g|+|t| * |g| := by simpa only [one_mul,mul_one] using add_le_add hword hideal
    _ = _ := by ring

#print axioms sourceMatrix
#print axioms cutSourceMatrix
#print axioms cutInput
#print axioms cutHamiltonian
#print axioms sourceMatrix_map
#print axioms sourceMatrix_bond
#print axioms sourceMatrix_antiHermitian
#print axioms cutSourceMatrix_antiHermitian
#print axioms cutInput_length
#print axioms cutInput_antiHermitian
#print axioms hamiltonian_sub_cutHamiltonian
#print axioms cutHamiltonian_antiHermitian
#print axioms taggedStages_map_dictionary
#print axioms cut_segment_stability
#print axioms cutStages_antiHermitian
#print axioms cut_execution
#print axioms originalWord_cut_stability
#print axioms originalWord_cut_relative_stability
end TrotterNonquadraticResearch
