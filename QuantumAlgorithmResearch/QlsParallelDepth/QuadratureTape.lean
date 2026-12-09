module

public import QuantumAlgorithmResearch.QlsParallelDepth.PatternTape
public import QuantumAlgorithmResearch.QlsParallelDepth.DyadicValue

/-!

A tagged shared key acquires its signed real or imaginary phase on the
actual physical gate word. The tag and phase controls are uncomputed.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.QuadratureTape

open PhysicalTape FixedGates

/-- Compute one enable product into a clean wire, apply a fixed T
power, and undo the product. -/
def power {n : ℕ} (c t a : Fin n) (k : ℕ) : List (Gate n) :=
  toffoli c t a ++ List.replicate k (.t a) ++ toffoli c t a

noncomputable def phaseUnit : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)

private theorem one_t {n : ℕ} (a : Fin n) (x : Reg n) :
    FixedGates.run [Gate.t a] (Ket x) = (if x a then phaseUnit else 1) • Ket x := by
  have upd (b : Bool) (hb : x a = b) : Function.update x a b = x := by
    rw [← hb, Function.update_eq_self]
  change ApplyGate (wireGate n a tGate) (Ket x) = _
  rw [applyGate_wireGate_ket]
  cases h : x a <;> simp [tGate, Rz, phaseUnit, upd _ h]

private theorem run_smul {n : ℕ} (g : List (Gate n)) (c : ℂ)
    (ψ : QState (Reg n)) : FixedGates.run g (c • ψ) = c • FixedGates.run g ψ :=
  run_reflectionCompile_smul _ _ _

private theorem many_t {n : ℕ} (a : Fin n) (x : Reg n) (k : ℕ) :
    FixedGates.run (List.replicate k (.t a)) (Ket x) =
      (if x a then phaseUnit else 1) ^ k • Ket x := by
  induction k with
  | zero => simp [FixedGates.run, reflectionCompile]
  | succ k ih =>
    change FixedGates.run ([Gate.t a] ++ List.replicate k (.t a)) (Ket x) = _
    rw [FixedGates.run_append, one_t, run_smul, ih, smul_smul, pow_succ']

theorem power_correct {n : ℕ} (c t a : Fin n) (k : ℕ)
    (hct : c ≠ t) (hca : c ≠ a) (hta : t ≠ a) (x : Reg n) (hz : x a = false) :
    FixedGates.run (power c t a k) (Ket x) =
      (if x c && x t then phaseUnit ^ k else 1) • Ket x := by
  let y := Function.update x a (x c && x t)
  have h₁ : Function.update x a (x a ^^ (x c && x t)) = y := by simp [hz, y]
  have h₂ : Function.update y a (y a ^^ (y c && y t)) = x := by
    have hc : y c = x c := Function.update_of_ne hca _ _
    have ht : y t = x t := Function.update_of_ne hta _ _
    have ha : y a = (x c && x t) := Function.update_self a _ _
    rw [hc, ht, ha, Bool.xor_self]
    change Function.update (Function.update x a _) a false = _
    rw [Function.update_idem, ← hz, Function.update_eq_self]
  rw [power, FixedGates.run_append, FixedGates.run_append,
    PatternTape.toffoli_action c t a hct hca hta, h₁, many_t, run_smul,
    PatternTape.toffoli_action c t a hct hca hta, h₂]
  by_cases h : x c && x t <;> simp [y, h]

private theorem phase_sq : phaseUnit ^ 2 = Complex.I := by
  rw [phaseUnit, ← Complex.exp_nsmul]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

private theorem phase_four : phaseUnit ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, phase_sq, Complex.I_sq]

/-- Two binary quadrature bits encode the four original phases. -/
def bitsPhase (negative imag : Bool) : ℂ :=
  (if negative then -1 else 1) * (if imag then Complex.I else 1)

theorem phase_channel (c : Fin 4) :
    bitsPhase (DyadicValue.negativeChannel c) (DyadicValue.imagChannel c) =
      SparsePointWalk.channelPhase c := by
  fin_cases c <;> norm_num [bitsPhase, DyadicValue.negativeChannel, DyadicValue.imagChannel,
    SparsePointWalk.channelPhase]

/-- The sign and imaginary bits receive controlled Z and S from
the same fixed alphabet. -/
def guarded {n : ℕ} (c s i a : Fin n) : List (Gate n) :=
  power c s a 4 ++ power c i a 2

theorem guarded_correct {n : ℕ} (c s i a : Fin n)
    (hcs : c ≠ s) (hci : c ≠ i) (hca : c ≠ a) (hsa : s ≠ a) (hia : i ≠ a)
    (x : Reg n) (hz : x a = false) :
    FixedGates.run (guarded c s i a) (Ket x) =
      (if x c then bitsPhase (x s) (x i) else 1) • Ket x := by
  rw [guarded, FixedGates.run_append, power_correct c s a 4 hcs hca hsa _ hz, run_smul,
    power_correct c i a 2 hci hca hia _ hz, smul_smul, phase_sq, phase_four]
  cases x c <;> simp [bitsPhase]

/-- Test the tag, apply its quadrature phase, and clear the enable
flag and all carries. The emitted gates are independent of the tag
value in the input state. -/
def tagged {n k : ℕ} (tag : Register n k) (work : Register n (k + 1))
    (key : BitVec k) (c s i a : Fin n) : List (Gate n) :=
  let check := PatternTape.word tag work key c
  check ++ guarded c s i a ++ check

theorem tagged_correct {n k : ℕ} (tag : Register n k) (work : Register n (k + 1))
    (key : BitVec k) (c s i a : Fin n)
    (hd : Disjoint (Set.range tag) (Set.range work))
    (hct : c ∉ Set.range tag) (hcw : c ∉ Set.range work)
    (hcs : c ≠ s) (hci : c ≠ i) (hca : c ≠ a) (hsa : s ≠ a) (hia : i ≠ a)
    (x : Reg n) (hz : ∀ j, x (work j) = false) (hc : x c = false) (ha : x a = false) :
    FixedGates.run (tagged tag work key c s i a) (Ket x) =
      (if PatternTape.matchesBefore tag key x k then bitsPhase (x s) (x i) else 1) • Ket x := by
  let z := Function.update x c (decide (PatternTape.matchesBefore tag key x k))
  have hc' : z c = decide (PatternTape.matchesBefore tag key x k) := Function.update_self _ _ _
  have hs' : z s = x s := Function.update_of_ne hcs.symm _ _
  have hi' : z i = x i := Function.update_of_ne hci.symm _ _
  have ha' : z a = false := (Function.update_of_ne hca.symm _ _).trans ha
  have hz' (j : Fin (k + 1)) : z (work j) = false :=
    (Function.update_of_ne (show work j ≠ c from fun he => hcw ⟨j, he⟩) _ _).trans (hz j)
  have hp : PatternTape.matchesBefore tag key z k ↔ PatternTape.matchesBefore tag key x k := by
    have he (j : Fin k) : z (tag j) = x (tag j) :=
      Function.update_of_ne (fun he => hct ⟨j, he⟩) _ _
    simp only [PatternTape.matchesBefore, he]
  have hreset : Function.update z c (z c ^^ decide (PatternTape.matchesBefore tag key z k)) = x := by
    rw [hp, hc', Bool.xor_self]
    change Function.update (Function.update x c _) c false = x
    rw [Function.update_idem, ← hc, Function.update_eq_self]
  rw [tagged, FixedGates.run_append, FixedGates.run_append,
    PatternTape.word_correct tag work hd key c hct hcw x hz, hc, Bool.false_xor]
  change FixedGates.run (PatternTape.word tag work key c)
    (FixedGates.run (guarded c s i a) (Ket z)) = _
  rw [guarded_correct c s i a hcs hci hca hsa hia z ha', run_smul,
    PatternTape.word_correct tag work hd key c hct hcw z hz', hreset, hc', hs', hi']
  by_cases hh : PatternTape.matchesBefore tag key x k <;> simp [hh]

/-- Two tag tests and the constant-cost phase word. -/
theorem tagged_length {n k : ℕ} (tag : Register n k) (work : Register n (k + 1))
    (key : BitVec k) (c s i a : Fin n) (hd : Disjoint (Set.range tag) (Set.range work)) :
    (tagged tag work key c s i a).length ≤ 68 * k + 72 := by
  have hh := PatternTape.word_length tag work key c hd
  simp only [tagged, List.length_append]
  have ht : (guarded c s i a).length = 66 := rfl
  omega

end QuantumAlgorithmResearch.QlsParallelDepth.QuadratureTape
