import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingEvolution
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Position-preserving coefficient/label ledgers for the original execution.
Zero and negative coefficients retain their visits. A tariff is charged per
label occurrence; angle-dependent fees require a separate explicit envelope. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
noncomputable section
namespace TrotterConnectedIsingResearch.LabelLedger
open Matrix Qatlib
open scoped Classical BigOperators Matrix.Norms.L2Operator

abbrev Tag (α : Type) := ℝ × α

def scaleTags {α : Type} (c : ℝ) (xs : List (Tag α)) : List (Tag α) :=
  xs.map (fun z => (c*z.1, z.2))

/-- The literal recursive stages, with physical labels retained at all positions. -/
def taggedSuzuki {α : Type} (ls : List α) : ℕ → List (Tag α)
  | 0 => ls.map (fun l => ((1/2 : ℝ), l)) ++
      ls.reverse.map (fun l => ((1/2 : ℝ), l))
  | k+1 =>
    let xs := taggedSuzuki ls k
    let u := recursiveSuzukiScale k
    let a := scaleTags u xs
    let b := scaleTags (1-4*u) xs
    a ++ a ++ b ++ a ++ a

def taggedExecution {α : Type} (ls : List α) (k : ℕ) (t : ℝ) (r : ℕ) :
    List (Tag α) := (List.replicate r (scaleTags (t/r) (taggedSuzuki ls k))).flatten

def labelCharge {α : Type} (cost : α → ℕ) (xs : List (Tag α)) : ℕ :=
  (xs.map (fun z => cost z.2)).sum

theorem scaleTags_charge {α : Type} (c : ℝ) (cost : α → ℕ) (xs : List (Tag α)) :
    labelCharge cost (scaleTags c xs) = labelCharge cost xs := by
  simp [scaleTags, labelCharge, List.map_map, Function.comp_def]

theorem taggedSuzuki_charge {α : Type} (ls : List α) (cost : α → ℕ) (k : ℕ) :
    labelCharge cost (taggedSuzuki ls k) = 2*5^k*(ls.map cost).sum := by
  induction k with
  | zero =>
    simp only [taggedSuzuki, labelCharge, List.map_append, List.sum_append,
      List.map_map, List.map_reverse, List.sum_reverse, Function.comp_def, pow_zero, mul_one]
    change (ls.map cost).sum+(ls.map cost).sum = 2*(ls.map cost).sum
    omega
  | succ k ih =>
    have happ (xs ys : List (Tag α)) :
        labelCharge cost (xs++ys) = labelCharge cost xs+labelCharge cost ys := by
      simp [labelCharge]
    simp only [taggedSuzuki, happ, scaleTags_charge, ih, pow_succ]
    ring

/-- All r repetitions are charged, even when t=0 or a coefficient vanishes. -/
theorem taggedExecution_charge {α : Type} (ls : List α) (cost : α → ℕ)
    (k : ℕ) (t : ℝ) (r : ℕ) :
    labelCharge cost (taggedExecution ls k t r) =
      r*(2*5^k*(ls.map cost).sum) := by
  simp only [taggedExecution, labelCharge, List.map_flatten, List.map_replicate,
    List.sum_flatten, List.sum_replicate, smul_eq_mul]
  change r*labelCharge cost (scaleTags (t/r) (taggedSuzuki ls k)) = _
  rw [scaleTags_charge, taggedSuzuki_charge]

variable {I : Type} [Fintype I] [DecidableEq I]

def evaluateTag {α : Type} (G : α → Matrix I I ℂ) (z : Tag α) : Matrix I I ℂ :=
  z.1 • G z.2

omit [Fintype I] [DecidableEq I] in
theorem evaluate_scaleTags {α : Type} (G : α → Matrix I I ℂ)
    (xs : List (Tag α)) (c : ℝ) :
    (scaleTags c xs).map (evaluateTag G) =
      (xs.map (evaluateTag G)).map (fun X => c • X) := by
  simp only [scaleTags, List.map_map, Function.comp_def, evaluateTag, smul_smul]

/-- Exact list equality to the Frozen generators, not just product equality. -/
theorem evaluate_taggedSuzuki {α : Type} (ls : List α) (G : α → Matrix I I ℂ) (k : ℕ) :
    (taggedSuzuki ls k).map (evaluateTag G) = recursiveSuzukiGenerators (ls.map G) k := by
  induction k with
  | zero => simp [taggedSuzuki, recursiveSuzukiGenerators, evaluateTag,
      List.map_map, Function.comp_def]
  | succ k ih =>
    simp only [taggedSuzuki, recursiveSuzukiGenerators, List.map_append,
      evaluate_scaleTags, ih]

/-- Evaluating each tagged angle gives the very same exponential list. -/
theorem taggedExecution_exponentials {α : Type} (ls : List α)
    (G : α → Matrix I I ℂ) (k : ℕ) (t : ℝ) (r : ℕ) :
    (taggedExecution ls k t r).map (fun z => NormedSpace.exp (evaluateTag G z)) =
      recursiveSuzukiWord (ls.map G) k t r := by
  have he := congrArg (fun ys : List (Matrix I I ℂ) =>
      ys.map (fun X => NormedSpace.exp X))
    (evaluate_scaleTags G (taggedSuzuki ls k) (t/r))
  rw [evaluate_taggedSuzuki] at he
  simp only [List.map_map, Function.comp_def] at he
  simp only [taggedExecution, recursiveSuzukiWord, List.map_flatten, List.map_replicate]
  exact congrArg (fun ys => (List.replicate r ys).flatten) he

abbrev IsingLabel (n : ℕ) := Fin n ⊕ Fin (n-1)

def physicalLabels (n : ℕ) : List (IsingLabel n) :=
  List.ofFn Sum.inl ++ List.ofFn Sum.inr

def physicalGenerator {n : ℕ} : IsingLabel n → Register n
  | .inl j => slot j (Complex.I • X)
  | .inr e => Complex.I • (slot (edgeLeft e) Z * slot (edgeRight e) Z)

theorem physicalLabels_generators (n : ℕ) :
    (physicalLabels n).map physicalGenerator = isingGenerators n := by
  simp [physicalLabels, physicalGenerator, isingGenerators, List.map_ofFn, Function.comp_def]

theorem ising_execution_exponentials (n k : ℕ) (t : ℝ) (r : ℕ) :
    (taggedExecution (physicalLabels n) k t r).map
      (fun z => NormedSpace.exp (evaluateTag physicalGenerator z)) =
      recursiveSuzukiWord (isingGenerators n) k t r := by
  rw [taggedExecution_exponentials, physicalLabels_generators]

/-- Distinct field and bond tariffs, including the empty/single-site boundaries. -/
theorem ising_fourth_label_charge (n : ℕ) (t : ℝ) (r : ℕ)
    (cost : IsingLabel n → ℕ) :
    labelCharge cost (taggedExecution (physicalLabels n) 1 t r) =
      10*r*((∑ j : Fin n, cost (.inl j)) + ∑ e : Fin (n-1), cost (.inr e)) := by
  rw [taggedExecution_charge]
  simp only [physicalLabels, List.map_append, List.sum_append, List.map_ofFn,
    Function.comp_def, List.sum_ofFn, pow_one]
  ring

/-- An angle-sensitive fee is bounded only under a per-occurrence envelope. -/
theorem tag_fee_le_charge {α : Type} (xs : List (Tag α))
    (fee : Tag α → ℕ) (cost : α → ℕ)
    (hfee : ∀ z ∈ xs, fee z ≤ cost z.2) :
    (xs.map fee).sum ≤ labelCharge cost xs := by
  induction xs with
  | nil => simp [labelCharge]
  | cons z xs ih =>
    simp only [List.map_cons, List.sum_cons, labelCharge]
    exact Nat.add_le_add (hfee z (by simp))
      (ih (fun q hq => hfee q (by simp [hq])))

#print axioms scaleTags_charge
#print axioms taggedSuzuki_charge
#print axioms taggedExecution_charge
#print axioms evaluate_scaleTags
#print axioms evaluate_taggedSuzuki
#print axioms taggedExecution_exponentials
#print axioms physicalLabels_generators
#print axioms ising_execution_exponentials
#print axioms ising_fourth_label_charge
#print axioms tag_fee_le_charge
end TrotterConnectedIsingResearch.LabelLedger
