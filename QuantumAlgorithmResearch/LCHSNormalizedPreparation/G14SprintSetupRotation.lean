module

public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteGatePhaseBoundary
public import Qatlib.Concepts.BlockEncoding.LCU
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Equiv.Fin.Basic
import Qatlib.Concepts.CopyEvolution.Discriminate.ParallelQSVT
import Qatlib.Concepts.UnbiasedBases.ThreeBasis.GroupCommutator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Phase-correct lowering of a controlled real rotation

A finite word for the half-angle runs on an uncontrolled target wire.
Two CNOTs and the literal adjoint cancel its phase on every control branch.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

/-- The four addressed one-wire letters used in a rotation core. -/
inductive CoreGate
  | h | x | t | tdg
  deriving DecidableEq, Repr

/-- Address an uncontrolled core letter on a particular wire. -/
def CoreGate.address (w : ℕ) : CoreGate → FiniteGateCode
  | .h => .h w
  | .x => .x w
  | .t => .t w
  | .tdg => .tdg w

/-- The positive-control word, in execution order, uses the very same core in both directions. -/
def pairedWord (c t : ℕ) (w : List CoreGate) : List FiniteGateCode :=
  let core := w.map (CoreGate.address t)
  let toggle := FiniteGateCode.cx c t
  List.singleton toggle ++ finiteWordAdjoint core ++ List.singleton toggle ++ core

/-- The inverse reverses the actual word and replaces every letter by its adjoint. -/
def pairedInverse (c t : ℕ) (w : List CoreGate) : List FiniteGateCode :=
  finiteWordAdjoint (pairedWord c t w)

/-- The core contributes two copies of each letter and the control contributes two gates. -/
theorem paired_word_length (c t : ℕ) (w : List CoreGate) :
    (pairedWord c t w).length = 2 * w.length + 2 := by
  simp [pairedWord, finiteWordAdjoint, List.singleton]
  omega

/-- The addressed core word is legal on any register containing its target wire. -/
private theorem core_legal (n t : ℕ) (w : List CoreGate) (ht : t < n) :
    finiteWordLegal n (w.map (CoreGate.address t)) = true := by
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  cases a <;> simp [CoreGate.address, finiteCodeLegal, ht]

/-- The pair is legal whenever its two wires exist and are distinct. -/
theorem paired_word_legal (n c t : ℕ) (w : List CoreGate)
    (hc : c < n) (ht : t < n) (hd : c ≠ t) :
    finiteWordLegal n (pairedWord c t w) = true := by
  have hw := core_legal n t w ht
  have hInv := (finite_gate_word_paid_adjoint_semantics n _ 0 hw).1
  simp only [finiteWordLegal] at hw hInv ⊢
  simp [pairedWord, finiteCodeLegal, List.singleton, hc, ht, hd, hw, hInv]

/-- A legal finite word followed by its literal adjoint word executes the identity. -/
theorem paired_word_inverse_run (n c t : ℕ) (w : List CoreGate)
    (hc : c < n) (ht : t < n) (hd : c ≠ t) (ψ : QState (Reg n)) :
    finiteWordLegal n (pairedInverse c t w) = true ∧
      (pairedInverse c t w).length = (pairedWord c t w).length ∧
      Qatlib.Foundations.QueryWordCore.Circuit.Run 1
        (finiteCodeCircuit n (pairedWord c t w ++ pairedInverse c t w)) ψ = ψ := by
  obtain ⟨hlegal, hlen, hrun, _⟩ :=
    finite_gate_word_paid_adjoint_semantics n _ ψ (paired_word_legal n c t w hc ht hd)
  exact ⟨hlegal, hlen, hrun⟩

/-- Appending a chronological segment multiplies its matrix on the left. -/
private theorem word_matrix_append (n : ℕ) (u v : List FiniteGateCode) :
    finiteCodeWordMatrix n (u ++ v) = finiteCodeWordMatrix n v * finiteCodeWordMatrix n u := by
  unfold finiteCodeWordMatrix
  rw [List.foldl_append, finite_phase_fold_acc]
  rfl

/-- A singleton has exactly the addressed gate's matrix. -/
private theorem word_matrix_singleton (n : ℕ) (g : FiniteGateCode) :
    finiteCodeWordMatrix n [g] = finiteCodeMatrix n g := by
  simp [finiteCodeWordMatrix]

/-- For legal words the matrix of the literal adjoint is the conjugate transpose. -/
theorem word_adjoint_matrix (n : ℕ) (u : List FiniteGateCode) (hu : finiteWordLegal n u = true) :
    finiteCodeWordMatrix n (finiteWordAdjoint u) = (finiteCodeWordMatrix n u)ᴴ := by
  induction u with
  | nil => simp [finiteWordAdjoint, finiteCodeWordMatrix]
  | cons g u ih =>
    have h : finiteCodeLegal n g = true ∧ finiteWordLegal n u = true := by
      simpa [finiteWordLegal] using hu
    rw [show finiteWordAdjoint (g :: u) = finiteWordAdjoint u ++ [finiteCodeAdjoint g] by
      simp [finiteWordAdjoint], word_matrix_append, word_matrix_singleton,
      (finiteCodeAdjoint_spec n g h.1).2, ih h.2, finite_phase_word_cons,
      Matrix.conjTranspose_mul]

/-- The one-qubit matrix of an uncontrolled core letter. -/
noncomputable def CoreGate.matrix : CoreGate → Matrix Bool Bool ℂ
  | .h => Hadamard
  | .x => PauliX
  | .t => tGate
  | .tdg => tGateAdj

/-- The actual chronological matrix of the local core. -/
noncomputable def coreMatrix (w : List CoreGate) : Matrix Bool Bool ℂ :=
  (w.map CoreGate.matrix).reverse.prod

/-- The one-qubit core always has a unitary matrix. -/
theorem core_matrix_unitary (w : List CoreGate) : coreMatrix w ∈ Matrix.unitaryGroup Bool ℂ := by
  induction w with
  | nil => simp [coreMatrix]
  | cons g w ih =>
    have hg : g.matrix ∈ Matrix.unitaryGroup Bool ℂ := by
      cases g
      · exact hadamard_unitary
      · exact pauliX_unitary
      · exact tGate_mem_unitary
      · exact tGateAdj_mem_unitary
    simpa [coreMatrix, List.reverse_cons, List.prod_append] using mul_mem ih hg

/-- On any legal target address the core is exactly a lift of the one-qubit matrix. -/
theorem core_matrix_addressed (n : ℕ) (t : Fin n) (w : List CoreGate) :
    finiteCodeWordMatrix n (w.map (CoreGate.address t.val)) = wireGate n t (coreMatrix w) := by
  induction w with
  | nil => simp [finiteCodeWordMatrix, coreMatrix, wireGate_one]
  | cons g w ih =>
    have hg : finiteCodeMatrix n (g.address t.val) = wireGate n t g.matrix := by
      cases g <;> simp [CoreGate.address, CoreGate.matrix, finiteCodeMatrix, t.isLt]
    rw [List.map_cons, finite_phase_word_cons, ih, hg, wireGate_mul]
    simp [coreMatrix, List.reverse_cons, List.prod_append]

/-- The full finite-code matrix is an addressed controlled commutator of the core. -/
theorem paired_word_matrix (n : ℕ) (c t : Fin n) (hd : c ≠ t) (w : List CoreGate) :
    finiteCodeWordMatrix n (pairedWord c.val t.val w) =
      wireGate n t (coreMatrix w) * cnotGate n c t *
        wireGate n t (coreMatrix w)ᴴ * cnotGate n c t := by
  have hct : c.val ≠ t.val := fun e => hd (Fin.ext e)
  have hc : finiteCodeMatrix n (.cx c.val t.val) = cnotGate n c t := by
    simp [finiteCodeMatrix, c.isLt, t.isLt, hct]
  simp only [pairedWord, List.singleton, word_matrix_append, word_matrix_singleton,
    word_adjoint_matrix n _ (core_legal n t.val w t.isLt), core_matrix_addressed,
    wireGate_conjTranspose, hc, mul_assoc]

/-- Real rotations in computational basis order. -/
noncomputable def rotation (a b : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun x y => if x = y then (a : ℂ) else if x then (b : ℂ) else -(b : ℂ)

/-- Squaring a real rotation doubles its angle in Cartesian coordinates. -/
private theorem rotation_square (a b : ℝ) :
    rotation a b * rotation a b = rotation (a ^ 2 - b ^ 2) (2 * a * b) := by
  ext x y
  cases x <;> cases y <;>
    simp [rotation, Matrix.mul_apply, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_pow] <;> ring

/-- X on both sides converts the adjoint of a real rotation into the rotation itself. -/
private theorem rotation_flip (a b : ℝ) :
    PauliX * (rotation a b)ᴴ * PauliX = rotation a b := by
  ext x y
  cases x <;> cases y <;>
    simp [rotation, PauliX, permMatrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.conj_ofReal]

/-- The two nonnegative square roots recover the full cosine and sine without dividing by
either trigonometric component. -/
theorem half_angle (c s : ℝ) (hc : -1 ≤ c) (hu : c ≤ 1) (hs : 0 ≤ s)
    (h : c ^ 2 + s ^ 2 = 1) :
    let a := Real.sqrt ((1 + c) / 2)
    let b := Real.sqrt ((1 - c) / 2)
    a ^ 2 + b ^ 2 = 1 ∧ a ^ 2 - b ^ 2 = c ∧ 2 * a * b = s := by
  dsimp only
  let a := Real.sqrt ((1 + c) / 2)
  let b := Real.sqrt ((1 - c) / 2)
  have ha : a ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
  have hb : b ^ 2 = (1 - c) / 2 := Real.sq_sqrt (by linarith)
  have hm : (2 * a * b) ^ 2 = s ^ 2 := by
    calc
      (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
      _ = s ^ 2 := by rw [ha, hb]; nlinarith
  have hn : 0 ≤ 2 * a * b :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  exact ⟨by linarith, by linarith, (sq_eq_sq₀ hn hs).mp hm⟩

/-- The matrix on the active control branch is a single-qubit commutator. -/
noncomputable def activeRotation (V : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  V * PauliX * Vᴴ * PauliX

/-- In two-wire coordinates, the addressed target gate is the same gate on both control branches. -/
private theorem two_wire_target (U : Matrix Bool Bool ℂ) :
    relabelGate (finTwoArrowEquiv Bool) (wireGate 2 1 U) =
      select (fun _ : Bool => U) := by
  ext ⟨b, x⟩ ⟨d, y⟩
  change wireGate 2 1 U ((finTwoArrowEquiv Bool).symm (b, x))
      ((finTwoArrowEquiv Bool).symm (d, y)) = _
  rw [wireGate_apply]
  have h : (∀ k : Fin 2, k ≠ (1 : Fin 2) →
      ((finTwoArrowEquiv Bool).symm (b, x)) k =
        ((finTwoArrowEquiv Bool).symm (d, y)) k) ↔ b = d := by
    constructor
    · intro h
      exact h 0 (by decide)
    · intro h k hk
      fin_cases k
      · exact h
      · exact (hk rfl).elim
  simp [select]

/-- In two-wire coordinates, CNOT is exactly identity on zero and X on one. -/
private theorem two_wire_cnot :
    relabelGate (finTwoArrowEquiv Bool) (cnotGate 2 0 1) =
      select (fun b : Bool => if b then PauliX else 1) := by
  ext ⟨b, x⟩ ⟨d, y⟩
  let e := finTwoArrowEquiv Bool
  have h : e.symm (b, x) = Function.update (e.symm (d, y)) (1 : Fin 2) (y ^^ d) ↔
      b = d ∧ x = (y ^^ d) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have h₀ := congrFun h (0 : Fin 2)
        rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h₀
        exact h₀
      · have h₁ := congrFun h (1 : Fin 2)
        rw [Function.update_self] at h₁
        exact h₁
    · rintro ⟨h₀, h₁⟩
      funext k
      fin_cases k
      · change e.symm (b, x) (0 : Fin 2) =
          Function.update (e.symm (d, y)) 1 (y ^^ d) (0 : Fin 2)
        rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        exact h₀
      · change e.symm (b, x) (1 : Fin 2) =
          Function.update (e.symm (d, y)) 1 (y ^^ d) (1 : Fin 2)
        rw [Function.update_self]
        exact h₁
  change (if e.symm (b, x) = Function.update (e.symm (d, y)) (1 : Fin 2) (y ^^ d)
      then (1 : ℂ) else 0) = (if b = d then (if b then PauliX else 1) x y else 0)
  simp only [h]
  cases b <;> cases d <;> cases x <;> cases y <;>
    simp [PauliX, permMatrix]

/-- The actual two-wire finite word acts as identity on the inactive branch and exactly as
the local commutator on the active branch. -/
theorem paired_word_two_wire (w : List CoreGate) :
    relabelGate (finTwoArrowEquiv Bool) (finiteCodeWordMatrix 2 (pairedWord 0 1 w)) =
      select (fun b : Bool => if b then activeRotation (coreMatrix w) else 1) := by
  have hw := paired_word_matrix 2 (0 : Fin 2) (1 : Fin 2) (by decide) w
  change finiteCodeWordMatrix 2 (pairedWord 0 1 w) = _ at hw
  simp only [hw, relabelGate_mul, two_wire_target, two_wire_cnot, parallel_select_mul]
  have hU : coreMatrix w * (coreMatrix w)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp
      (core_matrix_unitary w)
  congr 1
  funext b
  cases b <;> simp [activeRotation, hU]

/-- The active commutator is unchanged by a global unit phase on the local core. -/
theorem active_rotation_phase (V : Matrix Bool Bool ℂ) (z : ℂ) (hz : z * star z = 1) :
    activeRotation (z • V) = activeRotation V := by
  simp only [activeRotation, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm (star z) z, hz, one_smul]

/-- Inserting the exact half-angle into the active branch recovers the full rotation. -/
theorem active_rotation_half (c s : ℝ) (hc : -1 ≤ c) (hu : c ≤ 1) (hs : 0 ≤ s)
    (h : c ^ 2 + s ^ 2 = 1) :
    activeRotation (rotation (Real.sqrt ((1 + c) / 2)) (Real.sqrt ((1 - c) / 2))) =
      rotation c s := by
  obtain ⟨_, hCos, hSin⟩ := half_angle c s hc hu hs h
  let R := rotation (Real.sqrt ((1 + c) / 2)) (Real.sqrt ((1 - c) / 2))
  change R * PauliX * Rᴴ * PauliX = rotation c s
  rw [show R * PauliX * Rᴴ * PauliX = R * (PauliX * Rᴴ * PauliX) by simp [mul_assoc]]
  dsimp only [R]
  rw [rotation_flip, rotation_square, hCos, hSin]

open scoped Matrix.Norms.L2Operator in
/-- The active branch amplifies one-qubit core error by at most a factor of two. -/
theorem active_rotation_error (U V : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    ‖activeRotation V - activeRotation U‖ ≤ 2 * ‖V - U‖ := by
  have hX : PauliX ∈ unitary (Matrix Bool Bool ℂ) := pauliX_unitary
  have hv : Vᴴ ∈ unitary (Matrix Bool Bool ℂ) := by
    exact Qatlib.Foundations.QueryWordCore.Circuit.conjTranspose_mem_unitaryGroup hV
  have hu : U * PauliX ∈ unitary (Matrix Bool Bool ℂ) := mul_mem hU hX
  rw [activeRotation, activeRotation, ← sub_mul, CStarRing.norm_mul_mem_unitary _ hX]
  calc
    _ ≤ ‖V * PauliX - U * PauliX‖ + ‖Vᴴ - Uᴴ‖ :=
      Qatlib.Concepts.UnbiasedBases.ThreeBasis.CStarRing.norm_mul_sub_mul_le hv hu
    _ = 2 * ‖V - U‖ := by
      rw [← sub_mul, CStarRing.norm_mul_mem_unitary _ hX,
        ← Matrix.conjTranspose_sub, ← Matrix.star_eq_conjTranspose, norm_star, two_mul]

open scoped Matrix.Norms.L2Operator in
/-- A projective approximation to the core gives a phase-fixed error bound on the active
rotation without adjusting the emitted word. -/
theorem active_rotation_projective_error (U V : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ)
    (z : ℂ) (hz : z * star z = 1) :
    ‖activeRotation V - activeRotation U‖ ≤ 2 * ‖z • V - U‖ := by
  have hVV : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  have hphase : z • V ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (star z) z, hz, one_smul, hVV]
  rw [← active_rotation_phase V z hz]
  exact active_rotation_error U (z • V) hU hphase

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintSetup
