import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRedundantSign
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantGridTable
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# The same actual Pell word from unreduced scores and exact natural comparisons

This consumer preserves the original target, enumeration, strict comparison
and tie rule. The sign machine pays comparison on the encoded score difference;
score construction, packing and the complete scan machine remain unpaid.
-/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantPellSelection
open Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational RedundantCayley PellGateParameters PellRationalSelection FixedGateExecution

abbrev Qubit := Fin 2 → Fin 2 → Gaussian

def valuesMatrix (A : Qubit) : RationalQubit := fun i j => values (A i j)
def signed (b : Bool) (A : Qubit) : Qubit := if b then fun i j => RedundantGridTable.negate (A i j) else A

def entry (A B : Qubit) (i j : Fin 2) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
  let x := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).1 (B i j).1
  let y := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (A i j).2 (B i j).2
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul x x) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul y y)
def squared (A B : Qubit) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (entry A B 0 0) (entry A B 0 1)) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add (entry A B 1 0) (entry A B 1 1))

def scores (k : ℕ) (A : Qubit) (i : Index k) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
  squared A (signed i.2 (RedundantGridTable.certifiedTable k i.1))
def selected (k : ℕ) (A : Qubit) : Index k := RedundantOrder.scan (scores k A) (initial k) (indices k)
def codes (k : ℕ) (A : Qubit) : List OneQubitOpcode :=
  let i := (selected k A).1
  meshCodes k i.1 i.2.1 i.2.2

theorem squared_value (A B : Qubit) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (squared A B) = rationalSquared (valuesMatrix A) (valuesMatrix B) := by
  simp only [squared, entry, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_add, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_mul, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_sub, rationalSquared, valuesMatrix,
    values, Fin.sum_univ_two, pow_two]

theorem signed_values (b : Bool) (A : Qubit) : valuesMatrix (signed b A) = signedRational b (valuesMatrix A) := by
  funext i j
  cases b
  · rfl
  · exact RedundantGridTable.negate_values (A i j)

theorem grid_values (k : ℕ) (i : Triple k) :
    valuesMatrix (RedundantGridTable.certifiedTable k i) = PellGridTable.certifiedTable k i := by
  funext u v
  exact RedundantGridTable.certified_values k i u v

theorem scores_value (k : ℕ) (A : Qubit) (i : Index k) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (scores k A i) = PellRationalSelection.scores k (valuesMatrix A) (PellGridTable.certifiedTable k) i := by
  simp only [scores, squared_value, signed_values, grid_values, PellRationalSelection.scores]

theorem selected_eq (k : ℕ) (A : Qubit) :
    selected k A = PellRationalSelection.selected k (valuesMatrix A) (PellGridTable.certifiedTable k) := by
  unfold selected
  rw [RedundantOrder.scan_eq]
  have hs : (fun i => Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (scores k A i)) = PellRationalSelection.scores k (valuesMatrix A) (PellGridTable.certifiedTable k) :=
    funext (scores_value k A)
  rw [hs]
  rfl

theorem selected_scanFold (k : ℕ) (A : Qubit) :
    RedundantOrder.scanFold (scores k A) (initial k) (indices k) = selected k A := by
  rw [RedundantOrder.scan_fold_eq]
  rfl

/-- Exact original emitted opcode list, including all earlier-index ties. -/
theorem codes_eq (k : ℕ) (A : Qubit) : codes k A = PellGridTable.codes k (valuesMatrix A) := by
  rw [codes, selected_eq]
  rfl

theorem score_accuracy (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (A : Qubit)
    (hA : PellRationalSelection.Approximates (valuesMatrix A) U
      (PellRationalSelection.scoreTolerance k)) (i : Index k) :
    |((Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (scores k A i) : ℚ) : ℝ) - PellRationalSelection.trueScore k U i| ≤
      1 / (PellGateParameters.denominator k : ℝ) ^ 2 := by
  have hG : ∀ i, PellRationalSelection.Approximates
      (valuesMatrix (RedundantGridTable.certifiedTable k i))
      (PellRationalSelection.grid k i)
      (PellRationalSelection.scoreTolerance k) := by
    intro i
    have hi := PellGridTable.certifiedTable_approximates k i
    simpa only [grid_values] using hi
  have h := PellRationalSelection.scores_accuracy k U hU
    (valuesMatrix A)
    (fun i => valuesMatrix (RedundantGridTable.certifiedTable k i)) hA hG i
  have hG_eq :
      (fun i => valuesMatrix (RedundantGridTable.certifiedTable k i)) =
        PellGridTable.certifiedTable k := by
    funext j
    exact grid_values k j
  rw [hG_eq] at h
  rw [scores_value]
  exact h

theorem selected_true_score_bound (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hdet : U.det = 1)
    (A : Qubit)
    (hA : PellRationalSelection.Approximates (valuesMatrix A) U
      (PellRationalSelection.scoreTolerance k)) :
    PellRationalSelection.trueScore k U (selected k A) ≤
      (8 * Real.pi ^ 2 + 2) / (PellGateParameters.denominator k : ℝ) ^ 2 := by
  have hG : ∀ i, PellRationalSelection.Approximates
      (PellGridTable.certifiedTable k i) (PellRationalSelection.grid k i)
      (PellRationalSelection.scoreTolerance k) :=
    PellGridTable.certifiedTable_approximates k
  have hscore := PellRationalSelection.scores_accuracy k U hU
    (valuesMatrix A) (PellGridTable.certifiedTable k) hA hG
  rw [selected_eq]
  obtain ⟨w, hw⟩ := PellRationalSelection.covering_score k U hU hdet
  have hmin := PellRationalSelection.selected_min k (valuesMatrix A)
    (PellGridTable.certifiedTable k) w
  have hmin_real :
      (PellRationalSelection.scores k (valuesMatrix A)
        (PellGridTable.certifiedTable k)
        (PellRationalSelection.selected k (valuesMatrix A)
          (PellGridTable.certifiedTable k)) : ℝ) ≤
        (PellRationalSelection.scores k (valuesMatrix A)
          (PellGridTable.certifiedTable k) w : ℝ) := by
    exact_mod_cast hmin
  have hs := (abs_le.mp (hscore
    (PellRationalSelection.selected k (valuesMatrix A)
      (PellGridTable.certifiedTable k)))).1
  have ht := (abs_le.mp (hscore w)).2
  have hb : PellRationalSelection.trueScore k U
      (PellRationalSelection.selected k (valuesMatrix A) (PellGridTable.certifiedTable k)) ≤
      (8 * Real.pi ^ 2 + 2) / (PellGateParameters.denominator k : ℝ) ^ 2 := by
    have h : PellRationalSelection.trueScore k U
          (PellRationalSelection.selected k (valuesMatrix A) (PellGridTable.certifiedTable k)) ≤
        8 * Real.pi ^ 2 / (PellGateParameters.denominator k : ℝ) ^ 2 +
          (1 / (PellGateParameters.denominator k : ℝ) ^ 2 +
            1 / (PellGateParameters.denominator k : ℝ) ^ 2) := by
      linarith
    convert h using 1
    ring
  exact hb

/-- Bounds all actual target fields, rather than an uncharged cost certificate. -/
def MatrixBound (b : ℕ) (A : Qubit) : Prop := ∀ i j, PairBound b (A i j)

theorem signed_bound {b : ℕ} {A : Qubit} (h : MatrixBound b A) (s : Bool) : MatrixBound b (signed s A) := by
  intro i j
  cases s
  · exact h i j
  · exact RedundantGridTable.negate_bound (h i j)

theorem entry_bound {b c : ℕ} {A B : Qubit} (hA : MatrixBound b A) (hB : MatrixBound c B) (i j : Fin 2) :
    Bound (4 * b + 4 * c + 12) (entry A B i j) := by
  have hx := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (hA i j).1 (hB i j).1
  have hy := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (hA i j).2 (hB i j).2
  exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hx hx) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mul_bound hy hy)) (by omega)

theorem squared_bound {b c : ℕ} {A B : Qubit} (hA : MatrixBound b A) (hB : MatrixBound c B) :
    Bound (16 * b + 16 * c + 54) (squared A B) := by
  exact Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound (entry_bound hA hB 0 0) (entry_bound hA hB 0 1))
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.add_bound (entry_bound hA hB 1 0) (entry_bound hA hB 1 1))) (by omega)

def scoreBudget (b k : ℕ) : ℕ := 16 * b + 16 * RedundantGridTable.gridPolynomial (denominator k) + 54

theorem scores_bound {b k : ℕ} {A : Qubit} (hA : MatrixBound b A) (i : Index k) :
    Bound (scoreBudget b k) (scores k A i) :=
  squared_bound hA (signed_bound (fun u v => RedundantGridTable.certified_bound k i.1 u v) i.2)

def difference (k : ℕ) (A : Qubit) (i j : Index k) : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac := Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (scores k A i) (scores k A j)
def comparisonInput (k : ℕ) (A : Qubit) (i j : Index k) : Bits :=
  let d := difference k A i j
  PaidRedundantSign.input d.num.1 d.num.2 d.den.1 d.den.2

theorem difference_value (k : ℕ) (A : Qubit) (i j : Index k) :
    Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (difference k A i j) =
      PellRationalSelection.scores k (valuesMatrix A) (PellGridTable.certifiedTable k) i -
        PellRationalSelection.scores k (valuesMatrix A) (PellGridTable.certifiedTable k) j := by
  simp only [difference, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_sub, scores_value]

theorem difference_bound {b k : ℕ} {A : Qubit} (hA : MatrixBound b A) (i j : Index k) :
    Bound (2 * scoreBudget b k + 2) (difference k A i j) :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.mono (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub_bound (scores_bound hA i) (scores_bound hA j)) (by omega)

theorem comparisonInput_length {b k : ℕ} {A : Qubit} (hA : MatrixBound b A) (i j : Index k) :
    (comparisonInput k A i j).length ≤ 8 * (2 * scoreBudget b k + 2) + 12 := by
  simpa only [comparisonInput, PaidRedundantSign.input, RedundantGridTable.encode, List.append_assoc]
    using RedundantGridTable.encode_length (difference_bound hA i j)

def scanComparisonBudget (b k coef : ℕ) : ℕ :=
  (2 * PellGateParameters.denominator k ^ 3) *
    (coef * (8 * (2 * scoreBudget b k + 2) + 13) ^ 2)

theorem scan_comparison_budget_eq (b k coef : ℕ) :
    scanComparisonBudget b k coef =
      (PellRationalSelection.indices k).length *
        (coef * (8 * (2 * scoreBudget b k + 2) + 13) ^ 2) := by
  simp only [scanComparisonBudget, PellRationalSelection.indices_length]

/-- A real fixed machine compares actual original scores from the given
encoded redundant difference. This does not pay preparation of that difference. -/
theorem paid_comparison :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
      ∀ (k : ℕ) (A : Qubit) (i j : Index k),
      Runs M (comparisonInput k A i j)
        [decide (PellRationalSelection.scores k (valuesMatrix A) (PellGridTable.certifiedTable k) i <
          PellRationalSelection.scores k (valuesMatrix A) (PellGridTable.certifiedTable k) j)]
        (c * (1 + (comparisonInput k A i j).length) ^ 2) (c * (1 + (comparisonInput k A i j).length) ^ 2) := by
  obtain ⟨q, c, M, hc, hM⟩ := PaidRedundantSign.raw_negative
  refine ⟨q, c, M, hc, ?_⟩
  intro k A i j
  let d := difference k A i j
  have h := hM d.num.1 d.num.2 d.den.1 d.den.2
  change Runs M (comparisonInput k A i j) [decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value d < 0)] _ _ at h
  simpa only [comparisonInput, d, difference, Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value_sub, scores_value, sub_neg] using h

theorem bounded_comparison :
    ∃ (q c : ℕ) (M : TM0.Machine Symbol (Fin (q + 1))), 0 < c ∧
      ∀ (b k : ℕ) (A : Qubit), MatrixBound b A → ∀ i j : Index k,
      Runs M (comparisonInput k A i j)
        [decide (PellRationalSelection.scores k (valuesMatrix A) (PellGridTable.certifiedTable k) i <
          PellRationalSelection.scores k (valuesMatrix A) (PellGridTable.certifiedTable k) j)]
        (c * (8 * (2 * scoreBudget b k + 2) + 13) ^ 2)
        (c * (8 * (2 * scoreBudget b k + 2) + 13) ^ 2) := by
  obtain ⟨q, c, M, hc, hM⟩ := paid_comparison
  refine ⟨q, c, M, hc, ?_⟩
  intro b k A hA i j
  have hl := comparisonInput_length hA i j
  have hb := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show 1 + (comparisonInput k A i j).length ≤ 8 * (2 * scoreBudget b k + 2) + 13 by omega) 2)
  exact runs_mono (hM k A i j) hb hb

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.RedundantPellSelection
