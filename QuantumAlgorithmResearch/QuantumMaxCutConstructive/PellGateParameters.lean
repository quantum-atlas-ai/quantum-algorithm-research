import QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.GCD
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Executable Pell parameters for the R05 finite gate mesh

The bounded search finds the first Pell denominator crossing an integer
threshold. Its arithmetic invariants, coprimality and size bounds come from
the actual recurrence. This does not yet select an SU(2) mesh point or certify
the numerical macro matrices or a classical machine implementation.
-/

set_option autoImplicit false
open scoped BigOperators

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGateParameters

/-- The same integer recurrence as the research compiler, starting at (1,1). -/
def pair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => let a := pair k; (a.1 + 2 * a.2, a.1 + a.2)

def numerator (k : ℕ) : ℕ := (pair k).1
def denominator (k : ℕ) : ℕ := (pair k).2

theorem numerator_succ (k : ℕ) : numerator (k + 1) = numerator k + 2 * denominator k := rfl
theorem denominator_succ (k : ℕ) : denominator (k + 1) = numerator k + denominator k := rfl

theorem positive_and_range (k : ℕ) : 0 < denominator k ∧ denominator k ≤ numerator k ∧
    numerator k < 2 * denominator k := by
  induction k with
  | zero => decide
  | succ k ih => rw [numerator_succ, denominator_succ]; omega

theorem denominator_growth (k : ℕ) :
    2 * denominator k ≤ denominator (k + 1) ∧ denominator (k + 1) < 3 * denominator k := by
  have h := positive_and_range k
  rw [denominator_succ]
  omega

theorem denominator_ge_index (k : ℕ) : k + 1 ≤ denominator k := by
  induction k with
  | zero => decide
  | succ k ih => have h := denominator_growth k; omega

theorem coprime (k : ℕ) : (numerator k).Coprime (denominator k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [numerator_succ, denominator_succ]
    have he : numerator k + 2 * denominator k = (numerator k + denominator k) + denominator k := by omega
    rw [he, Nat.coprime_self_add_left, Nat.coprime_add_self_right]
    exact ih.symm

theorem pell_identity (k : ℕ) :
    (numerator k : ℤ) ^ 2 + (-1 : ℤ) ^ k = 2 * (denominator k : ℤ) ^ 2 := by
  induction k with
  | zero => norm_num [numerator, denominator, pair]
  | succ k ih =>
    rw [numerator_succ, denominator_succ, show (-1 : ℤ) ^ (k + 1) = (-1 : ℤ) ^ k * (-1) from pow_succ _ _]
    push_cast
    nlinarith

theorem pell_abs_identity (k : ℕ) :
    |(numerator k : ℝ) ^ 2 - 2 * (denominator k : ℝ) ^ 2| = 1 := by
  have h := pell_identity k
  have hsign : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := neg_one_pow_eq_or ℤ k
  rcases hsign with hs | hs
  · rw [hs] at h
    have he : (numerator k : ℝ) ^ 2 - 2 * (denominator k : ℝ) ^ 2 = -1 := by
      have hc : (numerator k : ℝ) ^ 2 + 1 = 2 * (denominator k : ℝ) ^ 2 := by exact_mod_cast h
      linarith
    rw [he]; norm_num
  · rw [hs] at h
    have he : (numerator k : ℝ) ^ 2 - 2 * (denominator k : ℝ) ^ 2 = 1 := by
      have hc : (numerator k : ℝ) ^ 2 + -1 = 2 * (denominator k : ℝ) ^ 2 := by exact_mod_cast h
      linarith
    rw [he]; norm_num

/-- Search fuel is explicit and decreases on every step. -/
def search (threshold : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | fuel + 1, k => if threshold ≤ denominator k then k else search threshold fuel (k + 1)

theorem search_bounds (threshold fuel k : ℕ) :
    k ≤ search threshold fuel k ∧ search threshold fuel k ≤ k + fuel := by
  induction fuel generalizing k with
  | zero => simp [search]
  | succ fuel ih =>
    simp only [search]
    split_ifs
    · omega
    · have h := ih (k + 1); omega

theorem search_crosses (threshold fuel k : ℕ) (hbound : threshold ≤ denominator (k + fuel)) :
    threshold ≤ denominator (search threshold fuel k) := by
  induction fuel generalizing k with
  | zero => simpa [search] using hbound
  | succ fuel ih =>
    simp only [search]
    split_ifs with h
    · exact h
    · apply ih
      simpa only [Nat.add_right_comm k 1 fuel, Nat.add_assoc] using hbound

theorem search_first (threshold fuel k : ℕ) (hprior : ∀ j < k, denominator j < threshold) :
    ∀ j < search threshold fuel k, denominator j < threshold := by
  induction fuel generalizing k with
  | zero => exact hprior
  | succ fuel ih =>
    simp only [search]
    split_ifs with h
    · exact hprior
    · apply ih
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | hj
      · exact hprior j hj
      · subst j; omega

def firstIndex (threshold : ℕ) : ℕ := search threshold threshold 0

theorem firstIndex_le (threshold : ℕ) : firstIndex threshold ≤ threshold := by
  simpa only [firstIndex, Nat.zero_add] using (search_bounds threshold threshold 0).2

theorem firstIndex_crosses (threshold : ℕ) : threshold ≤ denominator (firstIndex threshold) := by
  apply search_crosses
  simpa using (Nat.le_succ threshold).trans (denominator_ge_index threshold)

theorem firstIndex_first (threshold : ℕ) : ∀ j < firstIndex threshold, denominator j < threshold :=
  search_first threshold threshold 0 (by omega)

theorem firstIndex_size (threshold : ℕ) (h : 0 < threshold) :
    threshold ≤ denominator (firstIndex threshold) ∧ denominator (firstIndex threshold) < 3 * threshold := by
  refine ⟨firstIndex_crosses threshold, ?_⟩
  cases hi : firstIndex threshold with
  | zero => simpa [denominator, pair] using (show 1 < 3 * threshold by omega)
  | succ k =>
    have hp := firstIndex_first threshold k (by omega)
    have hg := denominator_growth k
    omega

/-- All recurrence values reached before the first crossing remain small.
This is an integer-size statement, not a TM0 time or space theorem. -/
theorem visited_size (threshold : ℕ) (h : 0 < threshold) (j : ℕ) (hj : j ≤ firstIndex threshold) :
    denominator j < 3 * threshold ∧ numerator j < 6 * threshold := by
  have hq : denominator j < 3 * threshold := by
    rcases Nat.lt_or_eq_of_le hj with hj | hj
    · have hp := firstIndex_first threshold j hj
      omega
    · simpa only [hj] using (firstIndex_size threshold h).2
  have hp := (positive_and_range j).2.2
  constructor <;> omega

theorem sqrt_two_error (k : ℕ) :
    |Real.sqrt 2 - (numerator k : ℝ) / denominator k| < 1 / (denominator k : ℝ) ^ 2 := by
  have hr := positive_and_range k
  have hq : (0 : ℝ) < denominator k := by exact_mod_cast hr.1
  have hp : (0 : ℝ) ≤ numerator k := by positivity
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hf : (Real.sqrt 2 * denominator k - numerator k) *
      (Real.sqrt 2 * denominator k + numerator k) =
        2 * (denominator k : ℝ) ^ 2 - (numerator k : ℝ) ^ 2 := by nlinarith
  have hplus : 0 ≤ Real.sqrt 2 * denominator k + numerator k := by positivity
  have ha : |Real.sqrt 2 * denominator k - numerator k| *
      (Real.sqrt 2 * denominator k + numerator k) = 1 := by
    rw [← abs_of_nonneg hplus, ← abs_mul, hf, abs_sub_comm]
    exact pell_abs_identity k
  have hap : 0 < |Real.sqrt 2 * denominator k - numerator k| := by
    nlinarith [abs_nonneg (Real.sqrt 2 * denominator k - numerator k)]
  have hbig : (denominator k : ℝ) < Real.sqrt 2 * denominator k + numerator k := by nlinarith
  have hsmall : |Real.sqrt 2 * denominator k - numerator k| < 1 / (denominator k : ℝ) := by
    apply (lt_div_iff₀ hq).mpr
    nlinarith
  have he : Real.sqrt 2 - (numerator k : ℝ) / denominator k =
      (Real.sqrt 2 * denominator k - numerator k) / denominator k := by field_simp
  rw [he, abs_div, abs_of_pos hq]
  convert div_lt_div_of_pos_right hsmall hq using 1
  ring

/-- Exact rational target and executable finite search. -/
def precisionThreshold (ζ : ℚ) : ℕ := Nat.ceil (32 / ζ)
def precisionIndex (ζ : ℚ) : ℕ := firstIndex (precisionThreshold ζ)
def parameters (ζ : ℚ) : ℕ × ℕ := pair (precisionIndex ζ)

theorem precision_scale (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    32 ≤ (parameters ζ).2 * ζ ∧ (parameters ζ).2 * ζ < 96 := by
  let Q := precisionThreshold ζ
  have hQ : (32 / ζ : ℚ) ≤ Q := Nat.le_ceil _
  have hcross := firstIndex_crosses Q
  have hlower : 32 ≤ (denominator (firstIndex Q) : ℚ) * ζ := by
    have hcrossQ : (Q : ℚ) ≤ denominator (firstIndex Q) := by exact_mod_cast hcross
    exact (div_le_iff₀ hζ).mp (hQ.trans hcrossQ)
  have hupper : (denominator (firstIndex Q) : ℚ) * ζ < 96 := by
    cases hi : firstIndex Q with
    | zero => norm_num [denominator, pair]; linarith
    | succ k =>
      have hp := firstIndex_first Q k (by omega)
      have hpQ : (denominator k : ℚ) < 32 / ζ := (Nat.lt_ceil).mp hp
      have hpζ := (lt_div_iff₀ hζ).mp hpQ
      have hg : (denominator (k + 1) : ℚ) < 3 * denominator k := by
        exact_mod_cast (denominator_growth k).2
      have hm := mul_lt_mul_of_pos_right hg hζ
      nlinarith
  exact ⟨hlower, hupper⟩

theorem parameters_coprime (ζ : ℚ) : (parameters ζ).1.Coprime (parameters ζ).2 :=
  coprime (precisionIndex ζ)

theorem parameters_pell (ζ : ℚ) :
    |((parameters ζ).1 : ℝ) ^ 2 - 2 * ((parameters ζ).2 : ℝ) ^ 2| = 1 :=
  pell_abs_identity (precisionIndex ζ)

theorem parameters_sqrt_error (ζ : ℚ) :
    |Real.sqrt 2 - ((parameters ζ).1 : ℝ) / (parameters ζ).2| <
      1 / ((parameters ζ).2 : ℝ) ^ 2 := sqrt_two_error (precisionIndex ζ)

/-- Extended Euclid chooses a concrete residue; no choice of a modular
inverse is supplied as an input certificate. -/
def address (p q r : ℕ) : ℕ := ((Nat.gcdA p q * (r : ℤ)) % (q : ℤ)).toNat

def winding (p q r : ℕ) : ℤ :=
  -(Nat.gcdB p q * (r : ℤ) + (p : ℤ) * ((Nat.gcdA p q * (r : ℤ)) / (q : ℤ)))

theorem address_lt (p q r : ℕ) (hq : 0 < q) : address p q r < q := by
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold address
  rw [Int.toNat_lt (Int.emod_nonneg _ hqZ)]
  exact Int.emod_lt _ hqZ

theorem address_identity (p q r : ℕ) (hq : 0 < q) (hpq : p.Coprime q) :
    (address p q r : ℤ) * p = winding p q r * q + r := by
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hk : (address p q r : ℤ) = (Nat.gcdA p q * (r : ℤ)) % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ)
  have hdiv := Int.emod_add_mul_ediv (Nat.gcdA p q * (r : ℤ)) (q : ℤ)
  have hb := Nat.gcd_eq_gcd_ab p q
  change Nat.gcd p q = 1 at hpq
  rw [hpq] at hb
  rw [hk]
  unfold winding
  linear_combination (p : ℤ) * hdiv - (r : ℤ) * hb

def meshIndex (k r : ℕ) : ℕ := address (numerator k) (denominator k) r
def meshWinding (k r : ℕ) : ℤ := winding (numerator k) (denominator k) r

theorem meshIndex_lt (k r : ℕ) : meshIndex k r < denominator k :=
  address_lt _ _ _ (positive_and_range k).1

theorem mesh_identity (k r : ℕ) :
    (meshIndex k r : ℤ) * numerator k = meshWinding k r * denominator k + r :=
  address_identity _ _ _ (positive_and_range k).1 (coprime k)

/-- Actual modular addressing of every grid residue gives a small angular
residual for the same fixed irrational rotation. No mesh certificate is input. -/
theorem mesh_residual (k r : ℕ) :
    |(meshIndex k r : ℝ) * Real.sqrt 2 - (r : ℝ) / denominator k - (meshWinding k r : ℝ)| <
      1 / (denominator k : ℝ) := by
  have hq : (0 : ℝ) < denominator k := by exact_mod_cast (positive_and_range k).1
  have hm : (meshIndex k r : ℝ) ≤ denominator k := by exact_mod_cast (meshIndex_lt k r).le
  have hi : (meshIndex k r : ℝ) * numerator k =
      (meshWinding k r : ℝ) * denominator k + r := by exact_mod_cast mesh_identity k r
  have he : (meshIndex k r : ℝ) * Real.sqrt 2 - (r : ℝ) / denominator k - (meshWinding k r : ℝ) =
      (meshIndex k r : ℝ) * (Real.sqrt 2 - (numerator k : ℝ) / denominator k) := by
    field_simp
    nlinarith
  rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hle := mul_le_mul_of_nonneg_right hm
    (abs_nonneg (Real.sqrt 2 - (numerator k : ℝ) / denominator k))
  have hlt := mul_lt_mul_of_pos_left (sqrt_two_error k) hq
  convert hle.trans_lt hlt using 1
  field_simp

open FixedGateExecution LocalMacroCompiler

def yCodes (k : ℕ) : List OneQubitOpcode := List.replicate k .ry
def zCodes (k : ℕ) : List OneQubitOpcode := List.replicate k .rz

/-- Head-first order is right Z, middle Y, left Z. -/
def meshCodes (k r s t : ℕ) : List OneQubitOpcode :=
  zCodes (meshIndex k t) ++ yCodes (meshIndex k s) ++ zCodes (meshIndex k r)

theorem meshCodes_length (k r s t : ℕ) : (meshCodes k r s t).length < 3 * denominator k := by
  have hr := meshIndex_lt k r
  have hs := meshIndex_lt k s
  have ht := meshIndex_lt k t
  simp only [meshCodes, zCodes, yCodes, List.length_append, List.length_replicate]
  omega

theorem meshCodes_precision_length (ζ : ℚ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (r s t : ℕ) :
    ((meshCodes (precisionIndex ζ) r s t).length : ℚ) < 288 / ζ := by
  have hl : ((meshCodes (precisionIndex ζ) r s t).length : ℚ) <
      3 * (denominator (precisionIndex ζ) : ℚ) := by
    exact_mod_cast meshCodes_length (precisionIndex ζ) r s t
  have hp := (precision_scale ζ hζ hζ1).2
  change (denominator (precisionIndex ζ) : ℚ) * ζ < 96 at hp
  apply (lt_div_iff₀ hζ).mpr
  have hm := mul_lt_mul_of_pos_right hl hζ
  nlinarith

noncomputable section

theorem oneWordMatrix_append (a b : List OneQubitOpcode) :
    oneWordMatrix (a ++ b) = oneWordMatrix b * oneWordMatrix a := by
  induction a with
  | nil => simp [oneWordMatrix]
  | cons g rest ih => simp [oneWordMatrix, ih, Matrix.mul_assoc]

/-- The real angle is a semantic conclusion about actual repeated opcodes,
not an arbitrary-angle instruction inserted into the finite word. -/
theorem yCodes_matrix (k : ℕ) : oneWordMatrix (yCodes k) =
    relabelGate boolEquivFin2 (qubitEulerRotation (-(k : ℝ) * fixedAngle)) := by
  induction k with
  | zero => simp [yCodes, oneWordMatrix, qubitEulerRotation_zero, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]
  | succ k ih =>
    simp only [yCodes, List.replicate_succ, oneWordMatrix]
    change oneWordMatrix (yCodes k) * opcodeMatrix .ry = _
    rw [ih]
    change relabelGate boolEquivFin2 (qubitEulerRotation (-(k : ℝ) * fixedAngle)) *
      relabelGate boolEquivFin2 (qubitEulerRotation (-fixedAngle)) = _
    rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul, qubitEulerRotation_mul]
    congr 2
    push_cast
    ring

theorem zCodes_matrix (k : ℕ) : oneWordMatrix (zCodes k) =
    relabelGate boolEquivFin2 (qubitEulerPhase (-(k : ℝ) * fixedAngle)) := by
  induction k with
  | zero => simp [zCodes, oneWordMatrix, qubitEulerPhase_zero, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]
  | succ k ih =>
    simp only [zCodes, List.replicate_succ, oneWordMatrix]
    change oneWordMatrix (zCodes k) * opcodeMatrix .rz = _
    rw [ih]
    change relabelGate boolEquivFin2 (qubitEulerPhase (-(k : ℝ) * fixedAngle)) *
      relabelGate boolEquivFin2 (qubitEulerPhase (-fixedAngle)) = _
    rw [← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul, qubitEulerPhase_mul]
    congr 2
    push_cast
    ring

/-- Actual candidate matrix, with the compiler's chronological order and
the original fixed angle. No arbitrary-angle gate enters the emitted word. -/
theorem meshCodes_matrix (k r s t : ℕ) : oneWordMatrix (meshCodes k r s t) =
    relabelGate boolEquivFin2
      (qubitEulerPhase (-(meshIndex k r : ℝ) * fixedAngle) *
        qubitEulerRotation (-(meshIndex k s : ℝ) * fixedAngle) *
        qubitEulerPhase (-(meshIndex k t : ℝ) * fixedAngle)) := by
  rw [meshCodes, oneWordMatrix_append, oneWordMatrix_append,
    zCodes_matrix, yCodes_matrix, zCodes_matrix,
    ← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul, ← Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul]
  simp only [Matrix.mul_assoc]

theorem axis_codes_counts {n : ℕ} (w : Fin n) (g : OneQubitOpcode) (k : ℕ) :
    QueryCount (fixedCircuit (onWire w (List.replicate k g))) = 0 ∧
      GateCount (fixedCircuit (onWire w (List.replicate k g))) = k := by
  exact ⟨(fixedCircuit_counts _).1, by simpa [onWire] using (fixedCircuit_counts (onWire w (List.replicate k g))).2.1⟩

theorem yCodes_run {n : ℕ} (w : Fin n) (k : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) :
    Run 1 (fixedCircuit (onWire w (yCodes k))) ψ =
      ApplyGate (MatchingAugmentedSDP.embedOneQubit w
        (relabelGate boolEquivFin2 (qubitEulerRotation (-(k : ℝ) * fixedAngle)))) ψ := by
  rw [run_onWire, yCodes_matrix]

theorem zCodes_run {n : ℕ} (w : Fin n) (k : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) :
    Run 1 (fixedCircuit (onWire w (zCodes k))) ψ =
      ApplyGate (MatchingAugmentedSDP.embedOneQubit w
        (relabelGate boolEquivFin2 (qubitEulerPhase (-(k : ℝ) * fixedAngle)))) ψ := by
  rw [run_onWire, zCodes_matrix]

end

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellGateParameters
