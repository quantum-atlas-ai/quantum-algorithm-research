module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PhaseEstimation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The inverse Fourier stage is a radix-two circuit. Its input is addressed
least-significant wire first and its output is read in the opposite order.
This convention implements the usual output reversal in the measured index.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.InverseFourier

open scoped BigOperators ComplexConjugate
open Real PhaseEstimation

/-- Explicit Boolean wires, starting with the physical first wire. -/
abbrev Bits : ℕ → Type
  | 0 => Unit
  | k+1 => Bool × Bits k

instance bitsFintype (k : ℕ) : Fintype (Bits k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih =>
    letI : Fintype (Bits k) := ih
    exact inferInstanceAs (Fintype (Bool × Bits k))

/-- The Boolean weight in an unsigned register. -/
def bit (b : Bool) : ℕ := if b then 1 else 0

theorem ofBool_val (b : Bool) : ((finTwoEquiv.symm b).val) = bit b := by
  cases b <;> rfl

/-- Computational input labels, in physical ascending-wire order. -/
def inputIndex : (k : ℕ) → Bits k ≃ Fin (2^k)
  | 0 => finOneEquiv.symm
  | k+1 =>
    (Equiv.prodComm Bool (Bits k)).trans <|
      (Equiv.prodCongr (inputIndex k) finTwoEquiv.symm).trans finProdFinEquiv

/-- Measured Fourier bins, in reversed wire order. -/
def outputIndex : (k : ℕ) → Bits k ≃ Fin (2^k)
  | 0 => finOneEquiv.symm
  | k+1 =>
    (Equiv.prodCongr finTwoEquiv.symm (outputIndex k)).trans <|
      finProdFinEquiv.trans <| finCongr (by rw [pow_succ, Nat.mul_comm])

theorem inputIndex_succ (k : ℕ) (b : Bool) (a : Bits k) :
    (inputIndex (k+1) (b,a)).val = bit b+2*(inputIndex k a).val := by
  change (finTwoEquiv.symm b).val + 2*(inputIndex k a).val = _
  rw [ofBool_val]

theorem outputIndex_succ (k : ℕ) (b : Bool) (a : Bits k) :
    (outputIndex (k+1) (b,a)).val = (outputIndex k a).val + 2^k*bit b := by
  simp [outputIndex, finProdFinEquiv, ofBool_val]

noncomputable section

theorem phasor_add (a b : ℝ) : phasor (a+b) = phasor a * phasor b := by
  unfold phasor
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phasor_zero : phasor 0 = 1 := by simp [phasor]

theorem phasor_nat (n : ℕ) : phasor (n : ℝ) = 1 := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using phasor_zero
  | succ n ih => rw [Nat.cast_succ, phasor_add_one, ih]

theorem phasor_mul_nat (n : ℕ) (a : ℝ) : phasor ((n : ℝ)*a) = phasor a^n := by
  induction n with
  | zero => simp [phasor_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, phasor_add, ih, pow_succ]

theorem phasor_neg_nat (n : ℕ) : phasor (-(n : ℝ)) = 1 := by
  rw [phasor_neg, phasor_nat, map_one]

theorem phasor_half : phasor (1/2) = -1 := by
  rw [phasor]
  convert Complex.exp_pi_mul_I using 2
  push_cast
  ring

theorem phasor_neg_half : phasor (-(1/2)) = -1 := by
  rw [phasor_neg, phasor_half, map_neg, map_one]

/-- The product of controlled phases on distinct target wires of the tail
    register. Each factor acts on one target and the single leading wire. -/
def twiddle (precision : ℕ) (control : Bool) : (k : ℕ) → Bits k → ℂ
  | 0, _ => 1
  | k+1, (b,r) =>
    phasor (-((bit control : ℝ)*(bit b : ℝ)*(2 : ℝ)^k)/(2 : ℝ)^precision) *
      twiddle precision control k r

theorem twiddle_eq (precision : ℕ) (control : Bool) (k : ℕ) (r : Bits k) :
    twiddle precision control k r =
      phasor (-((bit control : ℝ)*(outputIndex k r).val)/(2 : ℝ)^precision) := by
  induction k with
  | zero => cases r; simp [twiddle, outputIndex, finOneEquiv, phasor_zero]
  | succ k ih =>
    obtain ⟨b,r⟩ := r
    change phasor _ * twiddle precision control k r =
      phasor (-((bit control : ℝ)*(outputIndex (k+1) (b,r)).val)/(2 : ℝ)^precision)
    rw [ih, ← phasor_add, outputIndex_succ]
    push_cast
    congr 1
    ring

/-- One Hadamard per leading wire, tensored with the already executed tail
    circuit. The preceding controlled phase factors are executed individually. -/
def inverse : (k : ℕ) → (Bits k → ℂ) → Bits k → ℂ
  | 0, f => f
  | k+1, f => fun (b,r) =>
      (inverse k (fun a => f (false,a)) r +
        sign b * twiddle (k+1) true k r * inverse k (fun a => f (true,a)) r) *
        (↑((1 : ℝ)/√2) : ℂ)

def kernel (k : ℕ) (i r : Bits k) : ℂ :=
  phasor (-(((inputIndex k i).val : ℝ)*(outputIndex k r).val)/(2 : ℝ)^k)

private theorem kernel_radix (k : ℕ) (b c : Bool) (i r : Bits k) :
    kernel (k+1) (b,i) (c,r) =
      (if b then sign c * twiddle (k+1) true k r else 1) * kernel k i r := by
  unfold kernel
  rw [inputIndex_succ, outputIndex_succ, twiddle_eq]
  push_cast
  have harg :
      -(((bit b : ℝ)+2*(inputIndex k i).val) *
        ((outputIndex k r).val+(2 : ℝ)^k*(bit c : ℝ)))/(2 : ℝ)^(k+1) =
      -((inputIndex k i).val*(outputIndex k r).val : ℝ)/(2 : ℝ)^k +
      (-((bit b : ℝ)*(outputIndex k r).val)/(2 : ℝ)^(k+1)) +
      (-((bit b : ℝ)*(bit c : ℝ))/2) +
      (-(((inputIndex k i).val * bit c : ℕ) : ℝ)) := by
    rw [pow_succ (2 : ℝ)]
    push_cast
    field_simp
    ring
  rw [harg, phasor_add, phasor_neg_nat, mul_one, phasor_add, phasor_add]
  have hh : phasor ((-1 : ℝ)/2) = -1 := by
    simpa only [neg_div] using phasor_neg_half
  cases b <;> cases c <;> simp [bit, sign, phasor_zero, hh] <;> ring

/-- Exact matrix kernel of the emitted radix-two circuit at every input and
    every Fourier bin. -/
theorem inverse_eq (k : ℕ) (f : Bits k → ℂ) (r : Bits k) :
    inverse k f r =
      (↑((1 : ℝ)/√2) : ℂ)^k * ∑ i, kernel k i r * f i := by
  induction k with
  | zero =>
    cases r
    change f () = (↑((1 : ℝ)/√2) : ℂ)^0 * ∑ i : Unit, kernel 0 i () * f i
    simp [kernel, inputIndex, outputIndex, finOneEquiv, phasor_zero]
  | succ k ih =>
    obtain ⟨c,r⟩ := r
    change (inverse k (fun a => f (false,a)) r +
      sign c * twiddle (k+1) true k r * inverse k (fun a => f (true,a)) r) *
      (↑((1 : ℝ)/√2) : ℂ) = _ * ∑ i : Bool × Bits k, kernel (k+1) i (c,r) * f i
    rw [ih, ih, pow_succ, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [kernel_radix, Bool.false_eq_true, ite_false, ite_true, one_mul, mul_assoc,
      ← Finset.mul_sum]
    ring

/-- The actual conditional phase state produced from uniform amplitudes in
    an eigenphase sector of the controlled device powers. -/
def phaseInput (k : ℕ) (θ : ℝ) (i : Bits k) : ℂ :=
  (↑((1 : ℝ)/√2) : ℂ)^k * phasor ((inputIndex k i).val*θ)

/-- The exact QPE amplitude follows from the circuit kernel and the `Fin`
    encodings, using the same bin values as the public tail bound. -/
theorem inverse_phaseInput (k : ℕ) (θ : ℝ) (r : Bits k) :
    inverse k (phaseInput k θ) r =
      amplitude (2^k) (θ-((outputIndex k r).val : ℝ)/(2 : ℝ)^k) := by
  rw [inverse_eq]
  have hnorm : (↑((1 : ℝ)/√2) : ℂ)^k * (↑((1 : ℝ)/√2) : ℂ)^k =
      1/((2 : ℂ)^k) := by
    rw [← mul_pow, ← Complex.ofReal_mul, ← pow_two, div_pow, one_pow,
      sq_sqrt (by norm_num), Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, div_pow, one_pow]
  have ht (i : Bits k) : kernel k i r * phaseInput k θ i =
      (↑((1 : ℝ)/√2) : ℂ)^k *
        phasor ((inputIndex k i).val*(θ-(outputIndex k r).val/(2 : ℝ)^k)) := by
    rw [kernel, phaseInput, ← mul_assoc, mul_comm _ ((↑((1 : ℝ)/√2) : ℂ)^k),
      mul_assoc, ← phasor_add]
    congr 2
    ring
  rw [Finset.sum_congr rfl (fun i _ => ht i), ← Finset.mul_sum, ← mul_assoc, hnorm]
  rw [Equiv.sum_comp (inputIndex k) (fun i : Fin (2^k) =>
    phasor ((i.val : ℝ)*(θ-(outputIndex k r).val/(2 : ℝ)^k)))]
  unfold amplitude
  rw [Fin.sum_univ_eq_sum_range
    (fun j => phasor ((j : ℝ)*(θ-(outputIndex k r).val/(2 : ℝ)^k)))]
  simp_rw [phasor_mul_nat]
  push_cast
  ring

end

/-- Single-qubit Hadamard and a two-qubit controlled dyadic phase. -/
inductive Gate
  | hadamard (wire : ℕ)
  | controlledPhase (control target logDenominator : ℕ)
  deriving DecidableEq

def Gate.shift : Gate → Gate
  | .hadamard i => .hadamard (i+1)
  | .controlledPhase i j d => .controlledPhase (i+1) (j+1) d

/-- The first wire controls one phase on each following wire. -/
def phaseTape (k : ℕ) : List Gate :=
  (List.range k).map (fun i => .controlledPhase 0 (i+1) (i+2))

/-- Compiled tape in the order used by `inverse`. Output reversal is included
    in `outputIndex` and costs no quantum gates when the register is measured. -/
def tape : ℕ → List Gate
  | 0 => []
  | k+1 => (tape k).map Gate.shift ++ phaseTape k ++ [.hadamard 0]

theorem tape_length (k : ℕ) : 2*(tape k).length = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tape, List.length_append, List.length_map, phaseTape, List.length_range,
      List.length_cons, List.length_nil]
    calc
      _ = 2*(tape k).length + 2*(k+1) := by omega
      _ = _ := by rw [ih]; ring

/-- The addressed bit, with false on padding beyond the register. -/
def readBit : (k : ℕ) → Bits k → ℕ → Bool
  | 0, _, _ => false
  | _+1, r, 0 => r.1
  | k+1, r, i+1 => readBit k r.2 i

/-- Update one coordinate of a basis label. -/
def setBit : (k : ℕ) → Bits k → ℕ → Bool → Bits k
  | 0, r, _, _ => r
  | _+1, r, 0, b => (b,r.2)
  | k+1, r, i+1, b => (r.1,setBit k r.2 i b)

noncomputable section

/-- Semantics of each emitted one- or two-wire gate on the full row state. -/
def Gate.apply {k : ℕ} (gate : Gate) (f : Bits k → ℂ) (r : Bits k) : ℂ :=
  match gate with
  | .hadamard i =>
    (f (setBit k r i false) + sign (readBit k r i) * f (setBit k r i true)) *
      (↑((1 : ℝ)/√2) : ℂ)
  | .controlledPhase i j d =>
    phasor (-((bit (readBit k r i) : ℝ)*(bit (readBit k r j) : ℝ))/(2 : ℝ)^d) * f r

/-- Execute the actual list from left to right. -/
def execute {k : ℕ} (program : List Gate) (f : Bits k → ℂ) : Bits k → ℂ :=
  program.foldl (fun g gate => gate.apply g) f

theorem execute_append {k : ℕ} (a b : List Gate) (f : Bits k → ℂ) :
    execute (a++b) f = execute b (execute a f) :=
  List.foldl_append

theorem execute_shift {k : ℕ} (program : List Gate) (f : Bits (k+1) → ℂ)
    (b : Bool) (r : Bits k) :
    execute (program.map Gate.shift) f (b,r) = execute program (fun a => f (b,a)) r := by
  induction program generalizing f with
  | nil => rfl
  | cons g gs ih =>
    change execute (gs.map Gate.shift) (g.shift.apply f) (b,r) =
      execute gs (g.apply (fun a => f (b,a))) r
    rw [ih]
    have hfun : (fun a => g.shift.apply f (b,a)) =
        g.apply (fun a => f (b,a)) := by
      cases g <;> rfl
    rw [hfun]

/-- Each controlled phase's address and denominator advance together. -/
def phaseTapeFrom (target den : ℕ) : ℕ → List Gate
  | 0 => []
  | m+1 => .controlledPhase 0 target den :: phaseTapeFrom (target+1) (den+1) m

theorem phaseTapeFrom_eq (target den m : ℕ) :
    phaseTapeFrom target den m =
      (List.range m).map (fun i => .controlledPhase 0 (target+i) (den+i)) := by
  induction m generalizing target den with
  | zero => rfl
  | succ m ih =>
    simp only [phaseTapeFrom, List.range_succ_eq_map, List.map_cons, List.map_map, ih,
      Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    congr 1 <;> omega

/-- The product of the concrete phase gates on a tail of the addressed state. -/
theorem phaseTapeFrom_action {k : ℕ} (m target d : ℕ) (tail : Bits m)
    (f : Bits k → ℂ) (r : Bits k)
    (reads : ∀ i < m, readBit k r (target+i) = readBit m tail i) :
    execute (phaseTapeFrom target (d+1) m) f r =
      twiddle (d+m) (readBit k r 0) m tail * f r := by
  induction m generalizing target d f with
  | zero => simp [phaseTapeFrom, execute, twiddle]
  | succ m ih =>
    obtain ⟨b,tail⟩ := tail
    change execute (phaseTapeFrom (target+1) (d+1+1) m)
      ((Gate.controlledPhase 0 target (d+1)).apply f) r = _
    have next (i : ℕ) (hi : i < m) :
        readBit k r (target+1+i) = readBit m tail i := by
      have h := reads (i+1) (by omega)
      rw [show target+1+i = target+(i+1) by omega]
      exact h
    have head : readBit k r target = b := by simpa [readBit] using reads 0 (by omega)
    rw [ih _ _ _ _ next]
    change twiddle (d+1+m) (readBit k r 0) m tail *
      (phasor (-((bit (readBit k r 0) : ℝ)*(bit (readBit k r target) : ℝ))/(2 : ℝ)^(d+1)) * f r) =
      (phasor (-((bit (readBit k r 0) : ℝ)*(bit b : ℝ)*(2 : ℝ)^m)/(2 : ℝ)^(d+(m+1))) *
        twiddle (d+(m+1)) (readBit k r 0) m tail) * f r
    rw [head, show d+1+m = d+(m+1) by omega]
    have hangle : -((bit (readBit k r 0) : ℝ)*(bit b : ℝ))/(2 : ℝ)^(d+1) =
        -((bit (readBit k r 0) : ℝ)*(bit b : ℝ)*(2 : ℝ)^m)/(2 : ℝ)^(d+(m+1)) := by
      rw [show d+(m+1) = d+1+m by omega]
      simp only [pow_add, pow_one]
      field_simp
    rw [hangle]
    ring

theorem phaseTape_action {k : ℕ} (f : Bits (k+1) → ℂ) (b : Bool) (r : Bits k) :
    execute (phaseTape k) f (b,r) = twiddle (k+1) b k r * f (b,r) := by
  have h := phaseTapeFrom_action k 1 1 r f (b,r) (by
    intro i _
    rw [show 1+i = i+1 by omega]
    rfl)
  rw [phaseTapeFrom_eq] at h
  simpa [phaseTape, readBit, Nat.add_comm] using h

/-- The exact inverse Fourier amplitude is the actual fold of the elementary
    Hadamard and two-wire phase instructions. -/
theorem execute_tape {k : ℕ} (f : Bits k → ℂ) (r : Bits k) :
    execute (tape k) f r = inverse k f r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨b,r⟩ := r
    rw [tape, execute_append, execute_append]
    change (execute (phaseTape k) (execute ((tape k).map Gate.shift) f) (false,r) +
      sign b * execute (phaseTape k) (execute ((tape k).map Gate.shift) f) (true,r)) *
      (↑((1 : ℝ)/√2) : ℂ) = _
    rw [phaseTape_action, phaseTape_action, execute_shift, execute_shift, ih, ih]
    have hfalse : twiddle (k+1) false k r = 1 := by
      rw [twiddle_eq]
      simp [bit, phasor_zero]
    rw [hfalse, one_mul, ← mul_assoc]
    rfl

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.InverseFourier
