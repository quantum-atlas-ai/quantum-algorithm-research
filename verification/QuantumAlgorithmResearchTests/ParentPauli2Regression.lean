import QuantumAlgorithmResearch.GibbsParentHamiltonian.PauliTwoLevel
import Qatlib.Concepts.QuantumGibbs.CkgBounds.CKGWeight
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.QuantumGibbs.FormAlgebra.ParentWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm

open QuantumAlgorithm
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.PureStateMath

/-! d=2 完整 Pauli 恒等式回归（G8：i-配对相消）。 -/

set_option autoImplicit false

namespace Qatlib.Tests.ParentPauli2Regression

open Matrix

example (c : ℂ) (U V : Operator 2) : Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (c • U) V = star c * Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner U V :=
  Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left c U V

example (ρ : Operator 2) (c : ℂ) (B O : Operator 2) :
    parentFactor ρ (c • B) O = c • parentFactor ρ B O := Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul ρ c B O

-- i-配对相消：完整类型（任意 W，无对称性要求）。
example {β : ℝ} {ρ M N O : Operator 2} {ν : Fin 2 → ℝ} (W : ℝ → ℝ → ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (ν a) (ν b)) β ρ ν ![M, N] O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (ν a) (ν b)) β ρ ν ![Complex.I • M, -Complex.I • N] O
    = Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (ν a) (ν b)) ρ ![M, N] O
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (ν a) (ν b)) ρ ![Complex.I • M, -Complex.I • N] O :=
  Qatlib.Concepts.GibbsSource.CkgBounds.pairFamily_cancel W

-- 单元素族（单频率耦合）恒等。
example {β ν0 : ℝ} {ρ P O : Operator 2} (W : ℝ → ℝ → ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![ν0] a) (![ν0] b)) β ρ ![ν0] ![P] O
      = Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![ν0] a) (![ν0] b)) ρ ![P] O :=
  Qatlib.Concepts.GibbsSource.CkgBounds.singleFamily_eq W

-- 分量的显式值。
example : (pauli2M : Operator 2) 1 0 = 1 := rfl
example : (pauli2M : Operator 2) 0 1 = 0 := rfl
example : (pauli2N : Operator 2) 0 1 = 1 := rfl
example : (pauli2Z : Operator 2) 0 0 = 1 ∧ pauli2Z 1 1 = -1 := ⟨rfl, rfl⟩

-- d=2 完整 Pauli 恒等式：E_g = E_0（任意 ρ、任意 δ、任意 W）。
example {β δ : ℝ} {ρ O : Operator 2} (W : ℝ → ℝ → ℝ) :
    (Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) β ρ ![δ, -δ] ![pauli2M, pauli2N] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) β ρ ![δ, -δ]
            ![Complex.I • pauli2M, -Complex.I • pauli2N] O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![0] a) (![0] b)) β ρ ![0] ![pauli2Z] O
    = (Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) ρ ![pauli2M, pauli2N] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) ρ
            ![Complex.I • pauli2M, -Complex.I • pauli2N] O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![0] a) (![0] b)) ρ ![pauli2Z] O :=
  pauli2_identity W

-- R3 首个正例：支配常数 1（实为恒等）。
example {β δ : ℝ} {ρ O : Operator 2} (W : ℝ → ℝ → ℝ) :
    ((Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) β ρ ![δ, -δ] ![pauli2M, pauli2N] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) β ρ ![δ, -δ]
            ![Complex.I • pauli2M, -Complex.I • pauli2N] O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wdampedForm (fun a b => W (![0] a) (![0] b)) β ρ ![0] ![pauli2Z] O).re
    ≤ 1 * ((Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) ρ ![pauli2M, pauli2N] O
        + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![δ, -δ] a) (![δ, -δ] b)) ρ
            ![Complex.I • pauli2M, -Complex.I • pauli2N] O)
      + Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm (fun a b => W (![0] a) (![0] b)) ρ ![pauli2Z] O).re :=
  pauli2_domination W

-- d=2 实例的谱隙谓词一致（δ_g = δ_0 的谓词形式）。
example (W : ℝ → ℝ → ℝ) (β δ : ℝ) (ρ O : Operator 2) :
    pauli2Eg W β δ ρ O = pauli2E0 W δ ρ O := pauli2Eg_eq W β δ ρ O

example (W : ℝ → ℝ → ℝ) (β δ : ℝ) (ρ X0 : Operator 2) (r : ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (pauli2Eg W β δ ρ) X0 r ↔ Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (pauli2E0 W δ ρ) X0 r :=
  pauli2_gap_iff W β δ ρ X0 r

-- 物理实例化：W = ckgWeight β。
example (β δ : ℝ) (ρ X0 : Operator 2) (r : ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (pauli2Eg (Qatlib.Concepts.GibbsSource.CkgBounds.ckgWeight β) β δ ρ) X0 r
      ↔ Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (pauli2E0 (Qatlib.Concepts.GibbsSource.CkgBounds.ckgWeight β) δ ρ) X0 r :=
  pauli2_gap_iff _ β δ ρ X0 r

#print axioms QuantumAlgorithm.pauli2Eg_eq
#print axioms QuantumAlgorithm.pauli2_gap_iff

-- Bohr 分量对接（对角 2×2 H）。
example : (pauli2M + pauli2N : Operator 2) = pauli2X := pauli2_X_decomp

example : (Complex.I • pauli2M - Complex.I • pauli2N : Operator 2) = pauli2Y :=
  pauli2_Y_decomp

example (l0 l1 : ℝ) :
    diagH2 l0 l1 * pauli2M - pauli2M * diagH2 l0 l1 = ((l1 - l0 : ℝ) : ℂ) • pauli2M :=
  diagH2_comm_pauli2M l0 l1

example (l0 l1 : ℝ) :
    diagH2 l0 l1 * pauli2N - pauli2N * diagH2 l0 l1 = (-((l1 - l0 : ℝ) : ℂ)) • pauli2N :=
  diagH2_comm_pauli2N l0 l1

example (l0 l1 : ℝ) : diagH2 l0 l1 * pauli2Z - pauli2Z * diagH2 l0 l1 = 0 :=
  diagH2_comm_pauli2Z l0 l1

example (l0 l1 : ℝ) : (diagH2 l0 l1).IsHermitian := diagH2_isHermitian l0 l1

example (W : ℝ → ℝ → ℝ) (β l0 l1 : ℝ) (ρ X0 : Operator 2) (r : ℝ) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (pauli2Eg W β (l1 - l0) ρ) X0 r
      ↔ Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (pauli2E0 W (l1 - l0) ρ) X0 r :=
  pauli2_gap_iff_diagH2 W β l0 l1 ρ X0 r

#print axioms QuantumAlgorithm.pauli2_X_decomp
#print axioms QuantumAlgorithm.pauli2_Y_decomp
#print axioms QuantumAlgorithm.diagH2_comm_pauli2M
#print axioms QuantumAlgorithm.diagH2_isHermitian
#print axioms QuantumAlgorithm.pauli2_gap_iff_diagH2

#print axioms Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_smul_left
#print axioms Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul
#print axioms Qatlib.Concepts.GibbsSource.CkgBounds.pairFamily_cancel
#print axioms Qatlib.Concepts.GibbsSource.CkgBounds.singleFamily_eq
#print axioms QuantumAlgorithm.pauli2_identity
#print axioms QuantumAlgorithm.pauli2_domination

end Qatlib.Tests.ParentPauli2Regression
