import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeWorkspace
import Mathlib.Logic.Equiv.Prod
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge

/-! # Regrouping an inaccessible purification register

The added reference joins the existing auxiliary register. Entrywise equality
keeps the actual oracle U tensor identity; no controlled or inverse access is
introduced. All algebraic identities include zero-sized registers.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix

/-- Move only register parentheses and the fixed product labeling. -/
def amplitudePurificationEquiv (d k e : ℕ) :
    (Fin (d*k) × Fin e) ≃ Fin (d*(k*e)) :=
  ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin e))).trans
    (Equiv.prodAssoc (Fin d) (Fin k) (Fin e))).trans
    ((Equiv.prodCongr (Equiv.refl (Fin d)) finProdFinEquiv).trans finProdFinEquiv)

/-- Purification enlarges only the identity workspace, for arbitrary matrices. -/
theorem amplitude_purification_oracle {d : ℕ} (k e : ℕ) (U : Operator d) :
    relabelGate (amplitudePurificationEquiv d k e)
      (TensorGate (amplitudeOracleLift k U) (1 : Operator e)) =
        amplitudeOracleLift (k*e) U := by
  ext x y
  obtain ⟨⟨i,a⟩,rfl⟩ := (finProdFinEquiv : Fin d × Fin (k*e) ≃ _).surjective x
  obtain ⟨⟨j,b⟩,rfl⟩ := (finProdFinEquiv : Fin d × Fin (k*e) ≃ _).surjective y
  obtain ⟨⟨a,c⟩,rfl⟩ := (finProdFinEquiv : Fin k × Fin e ≃ _).surjective a
  obtain ⟨⟨b,f⟩,rfl⟩ := (finProdFinEquiv : Fin k × Fin e ≃ _).surjective b
  simp only [amplitudePurificationEquiv, amplitudeOracleLift, relabelGate,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
    Equiv.trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.symm_apply_apply, Equiv.refl_apply, Equiv.prodAssoc_symm_apply,
    TensorGate, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hab : a = b <;> by_cases hcf : c = f <;>
    simp [hab, hcf, finProdFinEquiv.injective.eq_iff]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
