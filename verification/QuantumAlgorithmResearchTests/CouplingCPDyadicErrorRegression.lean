import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPhysicalError
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! Strict consumers with the full physical output, arbitrary reference, and
the numerical count-accuracy premise stated explicitly. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.CouplingCPDyadicError
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open scoped Classical Matrix.Norms.L2Operator Kronecker

example {q N : ℕ} (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (work : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    let P := workZeroProjector label flag work
    let W := finiteCodeWordMatrix N (oaaCode label flag target work e₀ e₁ e₂)
    let U := wireGate N target ((c : ℂ) • 1 + (s : ℂ) • (PauliX * PauliZ))
    let E := (W - U).submatrix id (Subtype.val : WorkBasis flag work → Reg N) * P
    let a : ℝ := ((e₀ : ℝ) - ((e₁ - e₀ : ℕ) : ℝ)) / ((2 ^ q : ℕ) : ℝ)
    let b : ℝ := ((((e₂ - e₁ : ℕ) : ℝ) - ((2 ^ q - e₂ : ℕ) : ℝ)) / ((2 ^ q : ℕ) : ℝ))
    E.conjTranspose * E =
      ((2 - 2 * (3 - 4 * (a ^ 2 + b ^ 2)) * (c * a + s * b) : ℝ) : ℂ) • P :=
  oaaCode_physical_error_gram label hinj flag target work hd hw e₀ e₁ e₂ h01 h12 h2 c s hcs

example {R : Type*} [Fintype R] [DecidableEq R] {q N : ℕ}
    (label : Fin q → Fin N) (hinj : Function.Injective label)
    (flag target : Fin N) (work : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (e₀ e₁ e₂ : ℕ)
    (h01 : e₀ ≤ e₁) (h12 : e₁ ≤ e₂) (h2 : e₂ ≤ 2 ^ q)
    (c s K : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hK : 4 ≤ K)
    (hacc : ((((e₀ : ℝ) - ((e₁ - e₀ : ℕ) : ℝ)) / ((2 ^ q : ℕ) : ℝ)) - c / 2) ^ 2 +
      (((((e₂ - e₁ : ℕ) : ℝ) - ((2 ^ q - e₂ : ℕ) : ℝ)) / ((2 ^ q : ℕ) : ℝ)) - s / 2) ^ 2 ≤
        5 / K ^ 2) :
    ‖((finiteCodeWordMatrix N (oaaCode label flag target work e₀ e₁ e₂) -
      wireGate N target ((c : ℂ) • 1 + (s : ℂ) • (PauliX * PauliZ))).submatrix
        id (Subtype.val : WorkBasis flag work → Reg N) * workZeroProjector label flag work) ⊗ₖ
          (1 : Matrix R R ℂ)‖ ≤ 12 / K :=
  oaaCode_physical_reference_error label hinj flag target work hd hw e₀ e₁ e₂ h01 h12 h2 c s K hcs hK hacc

private def label (i : Fin 2) : Fin 6 := ⟨i.val, by omega⟩
private theorem inj : Function.Injective label := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin 6 => x.val) h)
private theorem layout :
    ((3 : Fin 6) :: 2 :: ((List.finRange 2).map label ++ [4, 5])).Nodup := by decide +kernel

-- Actual four-bin endpoints (2,4,4), produced by the Python compiler at
-- b=2, p=576/625. The general compiler-to-count accuracy bridge is still open.
-- The Lean check below consumes the ACTUAL OAA word and exact rational U.
example :
    let P := workZeroProjector label (2 : Fin 6) [4, 5]
    let E := workColumns (2 : Fin 6) [4, 5]
      (finiteCodeWordMatrix 6 (oaaCode label 2 3 [4, 5] 2 4 4) -
        wireGate 6 3 (realRotation (7 / 25) (24 / 25))) * P
    E.conjTranspose * E = (2 : ℂ) • P := by
  have h := oaaCode_physical_error_gram label inj 2 3 [4, 5] layout (by decide) 2 4 4
    (by decide) (by decide) (by decide) (7 / 25) (24 / 25) (by norm_num)
  norm_num [blockRealPart, blockImagPart] at h
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h

end Tests.CouplingCPDyadicError
