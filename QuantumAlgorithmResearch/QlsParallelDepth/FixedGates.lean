module

public import Qatlib.Concepts.GateVocabulary.LocalReflectionGates

/-!

The emitted alphabet contains only the fixed one-qubit gates and CNOT.
The unsigned borrow cell used by a constant clock or ticket threshold
has a literal elementary word and a basis action on dirty targets.
-/

@[expose] public section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.QlsParallelDepth.FixedGates

/-- A concrete one- or two-wire instruction. In particular the IR
cannot hide an arbitrary complex matrix inside a gate opcode. -/
inductive Gate (n : ℕ)
  | h : Fin n → Gate n
  | x : Fin n → Gate n
  | t : Fin n → Gate n
  | tInv : Fin n → Gate n
  | cx : Fin n → Fin n → Gate n
  deriving Repr, DecidableEq

/-- The matrix-valued interpretation is separate from the compiler's
executable gate syntax. -/
noncomputable def denote {n : ℕ} : Gate n → ReflectionGate n
  | .h w => .inl (w, Hadamard)
  | .x w => .inl (w, PauliX)
  | .t w => .inl (w, tGate)
  | .tInv w => .inl (w, tGateAdj)
  | .cx c t => .inr (c, t)

/-- Inverting a physical gate stays in the same fixed alphabet. -/
def inverse {n : ℕ} : Gate n → Gate n
  | .t w => .tInv w
  | .tInv w => .t w
  | g => g

/-- Reverse an executable word and invert each emitted instruction. -/
def adjoint {n : ℕ} (word : List (Gate n)) : List (Gate n) :=
  word.reverse.map inverse

/-- Implement one Toffoli exactly with fifteen fixed gates. -/
def toffoli {n : ℕ} (a b t : Fin n) : List (Gate n) :=
  [.h t, .cx b t, .tInv t, .cx a t, .t t, .cx b t, .tInv t,
    .cx a t, .t b, .t t, .h t, .cx a b, .t a, .tInv b, .cx a b]

theorem toffoli_denote {n : ℕ} (a b t : Fin n) :
    (toffoli a b t).map denote = toffoliLocalSteps a b t := rfl

/-- Compute the next borrow against a known constant bit. -/
def borrow (x previous bound : Bool) : Bool :=
  (!x && (bound || previous)) || (bound && previous)

/-- Toggle the target by the borrow. The target and both controls are
three distinct wires. -/
def borrowWord {n : ℕ} (x c t : Fin n) (bound : Bool) : List (Gate n) :=
  if bound then [.x t, .cx x t] ++ toffoli x c t
  else [.cx c t] ++ toffoli x c t

private theorem run_bit {n : ℕ} (x c t : Fin n) (hxc : x ≠ c) (hxt : x ≠ t) (hct : c ≠ t)
    (bound : Bool) (a : Reg n) :
    Run (1 : Matrix (Reg n) (Reg n) ℂ) (reflectionCompile ((borrowWord x c t bound).map denote))
        (Ket a) =
      Ket (Function.update a t (a t ^^ borrow (a x) (a c) bound)) := by
  have hT := (local_toffoli_fifteen_exact n x c t hxc hxt hct).2.2
  have hC : ∀ src, src ≠ t → ∀ y : Reg n,
      Run (1 : Matrix (Reg n) (Reg n) ℂ) (reflectionCompile [Sum.inr (src, t)]) (Ket y) =
        Ket (Function.update y t (y t ^^ y src)) := by
    intro src hn y
    exact applyGate_cnotGate_ket n src t hn y
  have hX :
      Run (1 : Matrix (Reg n) (Reg n) ℂ) (reflectionCompile [Sum.inl (t, PauliX)]) (Ket a) =
        Ket (Function.update a t (!a t)) := by
    change ApplyGate (wireGate n t PauliX) (Ket a) = _
    rw [applyGate_wireGate_ket]
    cases a t <;> simp [PauliX, permMatrix]
  cases bound with
  | false =>
    change Run (1 : Matrix (Reg n) (Reg n) ℂ)
      (reflectionCompile ([Sum.inr (c, t)] ++ (toffoli x c t).map denote)) (Ket a) = _
    rw [toffoli_denote, reflectionCompile_append, run_append, hC _ hct, hT]
    congr 1
    ext i
    by_cases hi : i = t
    · subst i
      simp only [Function.update_self, Function.update_of_ne hxt, Function.update_of_ne hct]
      cases a t <;> cases a x <;> cases a c <;> rfl
    · simp [Function.update_of_ne hi]
  | true =>
    change Run (1 : Matrix (Reg n) (Reg n) ℂ)
      (reflectionCompile ([Sum.inl (t, PauliX)] ++
        ([Sum.inr (x, t)] ++ (toffoli x c t).map denote))) (Ket a) = _
    rw [toffoli_denote, reflectionCompile_append, run_append, hX, reflectionCompile_append,
      run_append, hC _ hxt, hT]
    congr 1
    ext i
    by_cases hi : i = t
    · subst i
      simp only [Function.update_self, Function.update_of_ne hxt, Function.update_of_ne hct]
      cases a t <;> cases a x <;> cases a c <;> rfl
    · simp [Function.update_of_ne hi]

/-- Both values of the known bound bit execute a local word with no
oracles, preserve the control wires, and have the indicated actual
gate count and serial depth. -/
theorem borrow_correct {n : ℕ} (x c t : Fin n) (hxc : x ≠ c) (hxt : x ≠ t) (hct : c ≠ t)
    (bound : Bool) (a : Reg n) :
    let word := borrowWord x c t bound
    let tape := reflectionCompile (word.map denote)
    reflectionLegal (word.map denote) ∧ GateCount tape = (if bound then 17 else 16) ∧
      QueryCount tape = 0 ∧
      Run (1 : Matrix (Reg n) (Reg n) ℂ) tape (Ket a) =
        Ket (Function.update a t (a t ^^ borrow (a x) (a c) bound)) := by
  refine ⟨?_, ?_, queryCount_reflectionCompile _, run_bit x c t hxc hxt hct bound a⟩
  · have ht := toffoliLocalSteps_legal x c t hxc hxt hct
    cases bound
    · change reflectionLegal ([Sum.inr (c, t)] ++ (toffoli x c t).map denote)
      rw [toffoli_denote, reflectionLegal_append]
      exact ⟨by simp [reflectionLegal, reflectionGateLegal, hct], ht⟩
    · change reflectionLegal ([Sum.inl (t, PauliX), Sum.inr (x, t)] ++ (toffoli x c t).map denote)
      rw [toffoli_denote, reflectionLegal_append]
      exact ⟨by simp [reflectionLegal, reflectionGateLegal, hxt, pauliX_unitary], ht⟩
  · rw [gateCount_reflectionCompile, List.length_map]
    cases bound <;> rfl

private theorem rz_adjoint (θ : ℝ) : (Rz θ)ᴴ = Rz (-θ) := by
  rw [Rz, Matrix.diagonal_conjTranspose, Rz]
  congr 1
  funext b
  cases b
  · simp
  · change star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp ((-θ : ℝ) * Complex.I)
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp

/-- The concrete adjoint decoding is the mathematical adjoint of the
decoded program. -/
theorem adjoint_denote {n : ℕ} (word : List (Gate n)) :
    (adjoint word).map denote = reflectionAdjoint (word.map denote) := by
  have h (g : Gate n) : denote (inverse g) = reflectionGateAdjoint (denote g) := by
    cases g with
    | h w => exact congrArg (fun U => (Sum.inl (w, U) : ReflectionGate n)) hadamard_conjTranspose.symm
    | x w => exact congrArg (fun U => (Sum.inl (w, U) : ReflectionGate n)) (permMatrix_conjTranspose Bool.not_not).symm
    | t w => exact congrArg (fun U => (Sum.inl (w, U) : ReflectionGate n)) (rz_adjoint (Real.pi / 4)).symm
    | tInv w =>
        have hrev := rz_adjoint (-(Real.pi / 4))
        rw [neg_neg] at hrev
        exact congrArg (fun U => (Sum.inl (w, U) : ReflectionGate n)) hrev.symm
    | cx c t => rfl
  simp only [adjoint, reflectionAdjoint, ← List.map_reverse, List.map_map]
  exact List.map_congr_left (fun g _ => h g)

/-- Matrix execution of a compiler output word. No calls to an oracle
are hidden in its elementary instructions. -/
noncomputable def run {n : ℕ} (word : List (Gate n)) (ψ : QState (Reg n)) : QState (Reg n) :=
  Run (1 : Matrix (Reg n) (Reg n) ℂ) (reflectionCompile (word.map denote)) ψ

theorem run_append {n : ℕ} (g h : List (Gate n)) (ψ : QState (Reg n)) :
    run (g ++ h) ψ = run h (run g ψ) := by
  rw [run, List.map_append, reflectionCompile_append, Qatlib.Foundations.QueryWordCore.Circuit.run_append]
  rfl

/-- Executing the physical inverse word restores every input. -/
theorem run_adjoint {n : ℕ} (g : List (Gate n)) (hg : reflectionLegal (g.map denote))
    (ψ : QState (Reg n)) : run (adjoint g) (run g ψ) = ψ := by
  unfold run
  rw [adjoint_denote, run_reflectionCompile, run_reflectionCompile, reflectionAdjoint_matrix _ hg]
  have hU := Matrix.mem_unitaryGroup_iff'.mp (reflectionProgramMatrix_unitary _ hg)
  change (reflectionProgramMatrix (g.map denote))ᴴ *
    reflectionProgramMatrix (g.map denote) = 1 at hU
  change (reflectionProgramMatrix (g.map denote))ᴴ *ᵥ
    (reflectionProgramMatrix (g.map denote) *ᵥ ψ) = ψ
  rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

end QuantumAlgorithmResearch.QlsParallelDepth.FixedGates
