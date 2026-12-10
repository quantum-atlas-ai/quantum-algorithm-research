module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.FourierOutcome
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The classical preparation program emits Hadamards and rational-parameter
rotation requests. A prefix of already prepared bits enables each
operation. Uniform initial states on padded non-power-of-two ranges need
only one recursive branch at each level.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.TreePreparation

open scoped BigOperators
open InverseFourier FourierOutcome

/-- A rotation request keeps the rational probability and direction. -/
inductive Gate
  | hadamard
  | rotation (weight : ℚ) (reverse : Bool)
  | tail (enabled : Option Bool) (operation : Gate)

/-- Start with the amplitudes of a prepared tree, using an entire Hadamard
    layer for a complete subtree and the zero address for an empty tail. -/
inductive Tree : ℕ → Type
  | zero (bits : ℕ) : Tree bits
  | full (bits : ℕ) : Tree bits
  | split {bits : ℕ} (weight : ℚ) (lower upper : Tree bits) : Tree (bits+1)

/-- A Hadamard at each successive wire. -/
def fullWord : ℕ → List Gate
  | 0 => []
  | k+1 => .hadamard :: (fullWord k).map (.tail none)

/-- The two address branches are processed conditionally on the leading
    bit, after that bit has been rotated. -/
def emit : {k : ℕ} → Tree k → List Gate
  | _, .zero _ => []
  | _, .full k => fullWord k
  | _, .split q l u =>
    .rotation q false :: ((emit l).map (.tail (some false)) ++ (emit u).map (.tail (some true)))

/-- Uniform preparation on the first `n` addresses, in big-endian
    register order. The two base cases also give a total generator. -/
def rangeTree : (k n : ℕ) → Tree k
  | 0, _ => .zero 0
  | k+1, n =>
    if n ≤ 2^k then .split 0 (rangeTree k n) (.zero k)
    else .split ((n - 2^k : ℕ) / (n : ℚ)) (.full k) (rangeTree k (n - 2^k))

/-- The adjoint word is formed by reversing the list of inverse gates. -/
def Gate.adjoint : Gate → Gate
  | .hadamard => .hadamard
  | .rotation q rev => .rotation q (!rev)
  | .tail enabled op => .tail enabled op.adjoint

/-- Build a balanced preparation tree and its mass together. Reading
    each leaf once is sufficient for the fixed eight-label selector. -/
noncomputable def weighted : (k : ℕ) → (Bits k → ℚ) → ℚ × Tree k
  | 0, w => (w (), .zero 0)
  | k+1, w =>
    let l := weighted k (fun r => w (false,r))
    let u := weighted k (fun r => w (true,r))
    (l.1+u.1, .split (u.1/(l.1+u.1)) l.2 u.2)

/-- Build the same balanced tree from an indexed table. Each recursive
    call passes a new offset and the original table function. -/
def weightedAt (weight : ℕ → ℚ) : (k : ℕ) → ℕ → ℚ × Tree k
  | 0, offset => (weight offset,.zero 0)
  | k+1, offset =>
    let l := weightedAt weight k offset
    let u := weightedAt weight k (offset+2^k)
    (l.1+u.1,.split (u.1/(l.1+u.1)) l.2 u.2)

/-- Indexed weight reads recover the same bit-prefix tree. -/
theorem weightedAt_eq (weight : ℕ → ℚ) (k offset : ℕ) :
    weightedAt weight k offset = weighted k (fun r => weight (offset+(outputIndex k r).val)) := by
  induction k generalizing offset with
  | zero => simp [weightedAt,weighted,outputIndex,finOneEquiv]
  | succ k ih =>
    simp only [weightedAt,weighted,ih]
    have h₀ : (fun r : Bits k => weight (offset+(outputIndex (k+1) (false,r)).val)) =
        fun r => weight (offset+(outputIndex k r).val) := by
      funext r
      rw [outputIndex_succ]
      simp [bit]
    have h₁ : (fun r : Bits k => weight (offset+(outputIndex (k+1) (true,r)).val)) =
        fun r => weight ((offset+2^k)+(outputIndex k r).val) := by
      funext r
      rw [outputIndex_succ]
      simp only [bit,ite_true,mul_one]
      congr 1
      omega
    rw [h₀,h₁]

/-- All requested rotation probabilities must lie in the unit interval. -/
def Gate.valid : Gate → Prop
  | .hadamard => True
  | .rotation q _ => 0 ≤ q ∧ q ≤ 1
  | .tail _ g => g.valid

/-- Validity of the rotation probabilities in a preparation tree. -/
def Tree.valid : {k : ℕ} → Tree k → Prop
  | _, .zero _ | _, .full _ => True
  | _, .split q l u => (0 ≤ q ∧ q ≤ 1) ∧ l.valid ∧ u.valid

private theorem full_valid (k : ℕ) (g : Gate) (hg : g ∈ fullWord k) : g.valid := by
  induction k generalizing g with
  | zero => simp [fullWord] at hg
  | succ k ih =>
    simp only [fullWord, List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | ⟨op,hop,rfl⟩
    · trivial
    · exact ih op hop

/-- The emitted gates inherit the tree's probability bounds. -/
theorem emit_valid {k : ℕ} (t : Tree k) (ht : t.valid) (g : Gate) (hg : g ∈ emit t) : g.valid := by
  induction t generalizing g with
  | zero k => simp [emit] at hg
  | full k => exact full_valid k g hg
  | @split k q l u hl hu =>
    obtain ⟨hq,hlv,huv⟩ := ht
    simp only [emit, List.mem_cons, List.mem_append, List.mem_map] at hg
    rcases hg with rfl | ⟨op,hop,rfl⟩ | ⟨op,hop,rfl⟩
    · exact hq
    · exact hl hlv op hop
    · exact hu huv op hop

/-- The mass used at an internal node is the exact sum of its leaves. -/
theorem weighted_mass (k : ℕ) (w : Bits k → ℚ) : (weighted k w).1 = ∑ r, w r := by
  induction k with
  | zero => simp [weighted]
  | succ k ih =>
    change ((weighted k (fun r => w (false,r))).1 +
      (weighted k (fun r => w (true,r))).1) = ∑ r : Bool × Bits k, w r
    rw [ih, ih, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

private theorem probability_div (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ b/(a+b) ∧ b/(a+b) ≤ 1 := by
  refine ⟨div_nonneg hb (add_nonneg ha hb), ?_⟩
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · simp [← h]
  · exact (div_le_one h).mpr (by linarith)

/-- Nonnegative leaf weights give valid rotation requests, including
    when an entire subtree has zero weight. -/
theorem weighted_valid (k : ℕ) (w : Bits k → ℚ) (hw : ∀ r, 0 ≤ w r) :
    (weighted k w).2.valid := by
  induction k with
  | zero => trivial
  | succ k ih =>
    have hh (b : Bool) : 0 ≤ (weighted k (fun r => w (b,r))).1 := by
      rw [weighted_mass]
      exact Finset.sum_nonneg fun r _ => hw (b,r)
    exact ⟨probability_div _ _ (hh false) (hh true), ih _ (fun r => hw (false,r)),
      ih _ (fun r => hw (true,r))⟩

/-- Every branch of the range generator has a valid rational weight,
    including empty or wholly padded branches. -/
theorem range_valid (k n : ℕ) : (rangeTree k n).valid := by
  induction k generalizing n with
  | zero => trivial
  | succ k ih =>
    unfold rangeTree
    split
    · exact ⟨by norm_num, ih n, trivial⟩
    · rename_i hn
      refine ⟨⟨by positivity, ?_⟩, trivial, ih _⟩
      have hn : 0 < n := Nat.zero_lt_of_lt (Nat.lt_of_not_ge hn)
      rw [div_le_one (by exact_mod_cast hn : (0 : ℚ) < n)]
      exact_mod_cast Nat.sub_le n (2^k)

/-- The selector uses one rotation request per internal node. -/
theorem weighted_length (k : ℕ) (w : Bits k → ℚ) :
    (emit (weighted k w).2).length + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((.rotation _ false ::
      ((emit (weighted k (fun r => w (false,r))).2).map (.tail (some false)) ++
      (emit (weighted k (fun r => w (true,r))).2).map (.tail (some true)))) : List Gate).length + 1 = _
    simp only [List.length_cons, List.length_append, List.length_map, pow_succ]
    have hl := ih (fun r => w (false,r))
    have hu := ih (fun r => w (true,r))
    omega

noncomputable section

def c (q : ℚ) : ℂ := (Real.sqrt (1 - (q : ℝ)) : ℂ)
def s (q : ℚ) : ℂ := (Real.sqrt (q : ℝ) : ℂ)
def h : ℂ := (↑((1 : ℝ)/Real.sqrt 2) : ℂ)

/-- Interpret the emitted requests on the addressed clock bit layout. -/
def Gate.apply : (k : ℕ) → Gate → (Bits k → ℂ) → Bits k → ℂ
  | 0, _, f => f
  | _+1, .hadamard, f => fun (bit,r) =>
    (f (false,r) + Device.sign bit * f (true,r)) * h
  | _+1, .rotation q rev, f => fun (bit,r) =>
    let t := if rev then -s q else s q
    if bit then t * f (false,r) + c q * f (true,r)
    else c q * f (false,r) - t * f (true,r)
  | k+1, .tail enabled op, f => fun (bit,r) =>
    if enabled = none ∨ enabled = some bit then op.apply k (fun a => f (bit,a)) r else f (bit,r)

/-- Sequential application of the actual gate requests. -/
def execute {k : ℕ} (word : List Gate) (f : Bits k → ℂ) : Bits k → ℂ :=
  word.foldl (fun state gate => gate.apply k state) f

private theorem execute_append {k : ℕ} (word after : List Gate) (f : Bits k → ℂ) :
    execute (word++after) f = execute after (execute word f) :=
  List.foldl_append

private theorem apply_mul {k : ℕ} (g : Gate) (a : ℂ) (f : Bits k → ℂ) (r : Bits k) :
    g.apply k (fun v => a * f v) r = a * g.apply k f r := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    obtain ⟨b,r⟩ := r
    cases g with
    | hadamard => simp only [Gate.apply]; ring
    | rotation q inv => cases b <;> simp only [Gate.apply, ite_true, Bool.false_eq_true, ite_false] <;> ring
    | tail tag op =>
      simp only [Gate.apply]
      split <;> simp [ih]

/-- Execution commutes with applying a scalar to the whole register. -/
theorem execute_mul {k : ℕ} (word : List Gate) (a : ℂ) (f : Bits k → ℂ) :
    execute word (fun v => a*f v) = fun v => a*execute word f v := by
  induction word generalizing f with
  | nil => rfl
  | cons g word ih =>
    change execute word (g.apply k (fun v => a*f v)) = fun v => a*execute word (g.apply k f) v
    rw [show g.apply k (fun v => a*f v) = fun r => a*g.apply k f r from funext (apply_mul g a f), ih]

private theorem apply_add {k : ℕ} (g : Gate) (f u : Bits k → ℂ) (r : Bits k) :
    g.apply k (f+u) r = g.apply k f r + g.apply k u r := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    obtain ⟨b,r⟩ := r
    cases g with
    | hadamard => simp only [Gate.apply, Pi.add_apply]; ring
    | rotation q inv => cases b <;>
        simp only [Gate.apply, ite_true, Bool.false_eq_true, ite_false, Pi.add_apply] <;> ring
    | tail tag op =>
      simp only [Gate.apply]
      split
      · exact ih op (fun a => f (b,a)) (fun a => u (b,a)) r
      · rfl

/-- The gate fold is linear in the input amplitudes. -/
theorem execute_add {k : ℕ} (word : List Gate) (f u : Bits k → ℂ) :
    execute word (f+u) = execute word f + execute word u := by
  induction word generalizing f u with
  | nil => rfl
  | cons g word ih =>
    change execute word (g.apply k (f+u)) = execute word (g.apply k f) + execute word (g.apply k u)
    rw [show g.apply k (f+u) = g.apply k f + g.apply k u from funext (apply_add g f u), ih]

private theorem execute_tail {k : ℕ} (word : List Gate) (tag : Option Bool)
    (f : Bits (k+1) → ℂ) (b : Bool) :
    (fun r => execute (word.map (.tail tag)) f (b,r)) =
      if tag = none ∨ tag = some b then execute word (fun r => f (b,r)) else fun r => f (b,r) := by
  by_cases ht : tag = none ∨ tag = some b
  · rw [ite_eq_left ht]
    induction word generalizing f with
    | nil => rfl
    | cons g word ih =>
      change (fun r => execute (word.map (.tail tag)) ((Gate.tail tag g).apply (k+1) f) (b,r)) =
        execute word (g.apply k (fun r => f (b,r)))
      rw [ih]
      simp [Gate.apply, ht]
  · rw [ite_eq_right ht]
    induction word generalizing f with
    | nil => rfl
    | cons g word ih =>
      change (fun r => execute (word.map (.tail tag)) ((Gate.tail tag g).apply (k+1) f) (b,r)) = _
      rw [ih]
      simp [Gate.apply, ht]

private theorem full_execute (k : ℕ) (r : Bits k) :
    execute (fullWord k) (zeroAmplitude k) r = h^k := by
  induction k with
  | zero => cases r; simp [execute, fullWord, zeroAmplitude]
  | succ k ih =>
    obtain ⟨b,r⟩ := r
    change execute ((fullWord k).map (.tail none))
      (Gate.hadamard.apply (k+1) (zeroAmplitude (k+1))) (b,r) = _
    have ht := congrFun (execute_tail (fullWord k) none
      (Gate.hadamard.apply (k+1) (zeroAmplitude (k+1))) b) r
    simp only [true_or, ite_true] at ht
    rw [ht]
    have hz (z : Bits k) : Gate.hadamard.apply (k+1) (zeroAmplitude (k+1)) (b,z) =
        h * zeroAmplitude k z := by simp [Gate.apply, zeroAmplitude, mul_comm]
    simp_rw [hz]
    rw [execute_mul]
    change h * execute (fullWord k) (zeroAmplitude k) r = _
    rw [ih, pow_succ, mul_comm]

/-- The specified amplitudes of each branch, with the preparation
    coefficients independent of the seed or the hidden device. -/
def amplitude : {k : ℕ} → Tree k → Bits k → ℂ
  | _, .zero k, r => zeroAmplitude k r
  | _, .full k, _ => h^k
  | _, .split q l u, (b,r) => if b then s q * amplitude u r else c q * amplitude l r

/-- The emitted word prepares the designated tree from the zero address. -/
theorem execute_zero {k : ℕ} (t : Tree k) (r : Bits k) :
    execute (emit t) (zeroAmplitude k) r = amplitude t r := by
  induction t with
  | zero k => rfl
  | full k => exact full_execute k r
  | @split k q l u hl hu =>
    obtain ⟨b,r⟩ := r
    let f := (Gate.rotation q false).apply (k+1) (zeroAmplitude (k+1))
    change execute ((emit l).map (.tail (some false)) ++ (emit u).map (.tail (some true))) f (b,r) =
      amplitude (.split q l u) (b,r)
    rw [execute_append]
    have hfirst := execute_tail (emit l) (some false) f b
    have hlast := congrFun (execute_tail (emit u) (some true)
      (execute ((emit l).map (.tail (some false))) f) b) r
    rw [hlast, hfirst]
    have hf (z : Bits k) : f (b,z) = (if b then s q else c q)*zeroAmplitude k z := by
      cases b <;> simp [f, Gate.apply, zeroAmplitude]
    cases b
    · simp [amplitude, hf, execute_mul, hl]
    · simp [amplitude, hf, execute_mul, hu]

private theorem full_length (k : ℕ) : (fullWord k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fullWord, ih]

/-- The preparation requests have at most quadratic length in width,
    uniformly in the nonempty interval size. -/
theorem range_length (k n : ℕ) :
    2*(emit (rangeTree k n)).length ≤ k*(k+1) := by
  induction k generalizing n with
  | zero => simp [rangeTree, emit]
  | succ k ih =>
    unfold rangeTree
    split
    · simp only [emit, List.length_cons, List.length_append, List.length_map, List.length_nil,
        Nat.add_zero]
      have hh := ih n
      have hh' : (k+1)*(k+1+1) = k*(k+1)+2*(k+1) := by ring
      omega
    · simp only [emit, List.length_cons, List.length_append, List.length_map, full_length]
      have hh := ih (n-2^k)
      have hh' : (k+1)*(k+1+1) = k*(k+1)+2*(k+1) := by ring
      omega

private theorem full_coeff (k : ℕ) :
    h^k = (↑((1 : ℝ)/Real.sqrt ((2 : ℝ)^k)) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ h, ih, pow_succ (2 : ℝ), Real.sqrt_mul (by positivity), h,
      ← Complex.ofReal_mul, one_div_mul_one_div]

private theorem sqrt_ratio (a n : ℝ) (ha : 0 < a) (hn : 0 < n) :
    Real.sqrt (a/n) * (1/Real.sqrt a) = 1/Real.sqrt n := by
  rw [Real.sqrt_div ha.le]
  field_simp [ne_of_gt (Real.sqrt_pos.2 ha), ne_of_gt (Real.sqrt_pos.2 hn)]

/-- The emitted prefix circuit prepares the exact non-power-of-two
    uniform state, with zero amplitude at every padded address. -/
theorem range_amplitude (k n : ℕ) (hn : 0 < n) (hb : n ≤ 2^k) (r : Bits k) :
    amplitude (rangeTree k n) r =
      if (outputIndex k r).val < n then (↑((1 : ℝ)/Real.sqrt (n : ℝ)) : ℂ) else 0 := by
  induction k generalizing n with
  | zero =>
    cases r
    have h₁ : n = 1 := by simp at hb; omega
    subst n
    simp [rangeTree, amplitude, zeroAmplitude, outputIndex, finOneEquiv]
  | succ k ih =>
    obtain ⟨b,r⟩ := r
    have hpow : (0 : ℕ) < 2^k := by positivity
    have hi := (outputIndex k r).isLt
    rw [outputIndex_succ]
    by_cases hsmall : n ≤ 2^k
    · rw [rangeTree, ite_eq_left hsmall]
      cases b
      · simp [amplitude, c, ih _ hn hsmall, bit]
      · have hlarge : ¬(outputIndex k r).val + 2^k < n := by omega
        simp [amplitude, s, bit, hlarge]
    · rw [rangeTree, ite_eq_right hsmall]
      have hu : 0 < n-2^k := by omega
      have hcap : n-2^k ≤ 2^k := by rw [pow_succ] at hb; omega
      let q : ℚ := ((n-2^k : ℕ) / (n : ℚ))
      have hq : (q : ℝ) = ((n-2^k : ℕ) : ℝ)/(n : ℝ) := by
        simp [q]
      have hq' : 1-(q : ℝ) = (2 : ℝ)^k/(n : ℝ) := by
        rw [hq, Nat.cast_sub (by omega)]
        push_cast
        field_simp
        ring
      cases b
      · have hl : (outputIndex k r).val < n := by omega
        simp only [amplitude, Bool.false_eq_true, ite_false, bit, Nat.mul_zero, Nat.add_zero,
          ite_eq_left hl]
        rw [full_coeff, c, ← Complex.ofReal_mul]
        change (↑(Real.sqrt (1-(q : ℝ)) * _) : ℂ) = _
        rw [hq', sqrt_ratio _ _ (by positivity) (by positivity)]
      · have hp : ((outputIndex k r).val + 2^k < n) ↔ (outputIndex k r).val < n-2^k := by omega
        simp only [amplitude, ite_true, bit, Nat.mul_one, hp, ih _ hu hcap, mul_ite, mul_zero]
        split <;> try rfl
        rw [s, ← Complex.ofReal_mul]
        change (↑(Real.sqrt (q : ℝ) * _) : ℂ) = _
        rw [hq, sqrt_ratio _ _ (by positivity) (by positivity)]

private theorem sqrt_branch (q a m : ℝ) (ha : 0 < a) (hm : 0 < m) :
    Real.sqrt (a/m) * Real.sqrt (q/a) = Real.sqrt (q/m) := by
  rw [← Real.sqrt_mul (div_nonneg ha.le hm.le)]
  congr 1
  field_simp

/-- For positive total mass, the normalized square roots of the input
    weights are the actual amplitudes of the emitted preparation. -/
theorem weighted_amplitude (k : ℕ) (w : Bits k → ℚ) (hw : ∀ r, 0 ≤ w r)
    (hm : 0 < (weighted k w).1) (r : Bits k) :
    amplitude (weighted k w).2 r =
      (↑(Real.sqrt ((w r : ℝ)/((weighted k w).1 : ℝ))) : ℂ) := by
  induction k with
  | zero =>
    cases r
    have hp : (w () : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm
    simp [weighted, amplitude, zeroAmplitude, hp]
  | succ k ih =>
    obtain ⟨b,r⟩ := r
    let W (b : Bool) : ℚ := (weighted k (fun t => w (b,t))).1
    have hm' : 0 < W false + W true := hm
    have hmr : (0 : ℝ) < (W false : ℝ)+(W true : ℝ) := by exact_mod_cast hm'
    have hw' (b : Bool) : 0 ≤ W b := by
      dsimp only [W]
      rw [weighted_mass]
      exact Finset.sum_nonneg fun r _ => hw (b,r)
    have hle (b : Bool) : w (b,r) ≤ W b := by
      dsimp only [W]
      rw [weighted_mass]
      exact Finset.single_le_sum (fun t _ => hw (b,t)) (Finset.mem_univ r)
    let mass : ℝ := (W false : ℝ)+(W true : ℝ)
    have hmzero : mass ≠ 0 := ne_of_gt hmr
    have hratio : 1 - (W true : ℝ)/mass = (W false : ℝ)/mass := by
      field_simp
      simp [mass]
    have hbranch (j : Bool) :
        (↑(Real.sqrt ((W j : ℝ)/mass)) : ℂ) * amplitude (weighted k (fun t => w (j,t))).2 r =
          (↑(Real.sqrt ((w (j,r) : ℝ)/mass)) : ℂ) := by
      by_cases hz : W j = 0
      · have hwz : w (j,r) = 0 := by linarith [hw (j,r), hle j]
        simp [hz, hwz]
      · have hpp : 0 < W j := lt_of_le_of_ne (hw' j) (Ne.symm hz)
        rw [ih _ (fun t => hw (j,t)) hpp, ← Complex.ofReal_mul]
        rw [sqrt_branch _ _ _ (by exact_mod_cast hpp) hmr]
    cases b
    · change c (W true/(W false+W true)) *
        amplitude (weighted k (fun t => w (false,t))).2 r =
        (↑(Real.sqrt ((w (false,r) : ℝ)/((W false+W true : ℚ) : ℝ))) : ℂ)
      simp only [c, Rat.cast_div, Rat.cast_add]
      change (↑(Real.sqrt (1-(W true : ℝ)/mass)) : ℂ) *
        amplitude (weighted k (fun t => w (false,t))).2 r = _
      rw [hratio]
      exact hbranch false
    · change s (W true/(W false+W true)) *
        amplitude (weighted k (fun t => w (true,t))).2 r =
        (↑(Real.sqrt ((w (true,r) : ℝ)/((W false+W true : ℚ) : ℝ))) : ℂ)
      simp only [s, Rat.cast_div, Rat.cast_add]
      exact hbranch true

open scoped ComplexConjugate

/-- The unitary inner product on a preparation register. -/
def inner {k : ℕ} (u v : Bits k → ℂ) : ℂ :=
  ∑ r, conj (u r) * v r

private theorem rotation_circle (q : ℚ) (hq : 0 ≤ q ∧ q ≤ 1) : c q ^ 2 + s q ^ 2 = 1 := by
  have hl : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
  have hu : (q : ℝ) ≤ 1 := by exact_mod_cast hq.2
  rw [c,s, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hu),
    Real.sq_sqrt hl, ← Complex.ofReal_add]
  simp

private theorem hadamard_square : h^2 = 1/2 := by
  rw [h, ← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem apply_inner {k : ℕ} (g : Gate) (hg : g.valid) (f u : Bits k → ℂ) :
    inner (g.apply k f) (g.apply k u) = inner f u := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    cases g with
    | hadamard =>
      unfold inner
      change (∑ r : Bool × Bits k, conj (Gate.hadamard.apply (k+1) f r) *
        Gate.hadamard.apply (k+1) u r) = ∑ r : Bool × Bits k, conj (f r) * u r
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_bool, Fintype.sum_bool]
      have hc : conj h = h := Complex.conj_ofReal _
      simp only [Gate.apply, Device.sign, ite_true, Bool.false_eq_true, ite_false,
        neg_one_mul, one_mul, map_mul, map_add, map_neg, hc]
      linear_combination
        (2*conj (f (false,r))*u (false,r) + 2*conj (f (true,r))*u (true,r)) *
          hadamard_square
    | rotation q rev =>
      unfold inner
      change (∑ r : Bool × Bits k, conj ((Gate.rotation q rev).apply (k+1) f r) *
        (Gate.rotation q rev).apply (k+1) u r) = ∑ r : Bool × Bits k, conj (f r) * u r
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_bool, Fintype.sum_bool]
      have hconjc : conj (c q) = c q := Complex.conj_ofReal _
      have hconjs : conj (s q) = s q := Complex.conj_ofReal _
      cases rev <;> simp only [Gate.apply, ite_true, Bool.false_eq_true, ite_false, map_mul,
        map_add, map_sub, map_neg, hconjc, hconjs] <;>
        linear_combination (conj (f (false,r))*u (false,r) + conj (f (true,r))*u (true,r)) *
          rotation_circle q hg
    | tail e g =>
      unfold inner
      change (∑ r : Bool × Bits k, conj ((Gate.tail e g).apply (k+1) f r) *
        (Gate.tail e g).apply (k+1) u r) = ∑ r : Bool × Bits k, conj (f r) * u r
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : e = none ∨ e = some b
      · simpa only [Gate.apply, ite_eq_left hb, inner] using
          ih g hg (fun r => f (b,r)) (fun r => u (b,r))
      · simp [Gate.apply, hb]

/-- Every valid emitted word preserves the exact inner product on all
    inputs, including states away from the prepared coordinate. -/
theorem execute_inner {k : ℕ} (l : List Gate) (hl : ∀ g ∈ l, g.valid) (f u : Bits k → ℂ) :
    inner (execute l f) (execute l u) = inner f u := by
  induction l generalizing f u with
  | nil => rfl
  | cons g l ih =>
    change inner (execute l (g.apply k f)) (execute l (g.apply k u)) = _
    rw [ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)), apply_inner g (hl g (by simp))]

private theorem apply_inverse {k : ℕ} (g : Gate) (hg : g.valid) (f : Bits k → ℂ) :
    g.adjoint.apply k (g.apply k f) = f := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    funext br
    obtain ⟨b,r⟩ := br
    cases g with
    | hadamard =>
      cases b <;> simp only [Gate.adjoint, Gate.apply, Device.sign, ite_true, Bool.false_eq_true,
        ite_false, one_mul, neg_one_mul]
      · linear_combination (2 * f (false,r)) * hadamard_square
      · linear_combination (2 * f (true,r)) * hadamard_square
    | rotation q rev =>
      cases b <;> cases rev <;>
        simp only [Gate.adjoint, Gate.apply, ite_true, Bool.false_eq_true, ite_false,
          Bool.not_true, Bool.not_false]
      · linear_combination f (false,r) * rotation_circle q hg
      · linear_combination f (false,r) * rotation_circle q hg
      · linear_combination f (true,r) * rotation_circle q hg
      · linear_combination f (true,r) * rotation_circle q hg
    | tail e g =>
      by_cases he : e = none ∨ e = some b
      · simpa only [Gate.adjoint, Gate.apply, ite_eq_left he] using
          congrFun (ih g hg (fun a => f (b,a))) r
      · simp [Gate.adjoint, Gate.apply, he]

private theorem adjoint_involutive (g : Gate) : g.adjoint.adjoint = g := by
  induction g with
  | hadamard => rfl
  | rotation q d => cases d <;> rfl
  | tail e g ih => simp [Gate.adjoint, ih]

private theorem adjoint_valid (g : Gate) : g.adjoint.valid ↔ g.valid := by
  induction g with
  | hadamard | rotation => rfl
  | tail e g ih => exact ih

/-- The reverse-adjoint word implements the inverse on all states. -/
theorem execute_inverse {k : ℕ} (l : List Gate) (hl : ∀ g ∈ l, g.valid) (f : Bits k → ℂ) :
    execute (l.reverse.map Gate.adjoint) (execute l f) = f := by
  induction l generalizing f with
  | nil => rfl
  | cons g l ih =>
    rw [List.reverse_cons, List.map_append, execute_append]
    change g.adjoint.apply k (execute (l.reverse.map Gate.adjoint) (execute l (g.apply k f))) = _
    rw [ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)), apply_inverse g (hl g (by simp))]

/-- Either order of the word and its adjoint cancels exactly. -/
theorem execute_inverse_right {k : ℕ} (l : List Gate) (hl : ∀ g ∈ l, g.valid) (f : Bits k → ℂ) :
    execute l (execute (l.reverse.map Gate.adjoint) f) = f := by
  have ha : ∀ g ∈ l.reverse.map Gate.adjoint, g.valid := by
    intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    exact (adjoint_valid j).mpr (hl j (List.mem_reverse.mp hj))
  have hi := execute_inverse (l.reverse.map Gate.adjoint) ha f
  have hf : Gate.adjoint ∘ Gate.adjoint = id := funext adjoint_involutive
  rw [← List.map_reverse, List.reverse_reverse, List.map_map, hf, List.map_id] at hi
  exact hi

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.TreePreparation
