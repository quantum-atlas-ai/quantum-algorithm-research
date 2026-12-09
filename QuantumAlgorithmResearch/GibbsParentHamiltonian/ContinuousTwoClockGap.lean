import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteClockMomentTransport
import Mathlib.Topology.Order.IntermediateValue
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-! An actual compact Rayleigh minimum crosses any strictly bracketed target.
The time-parametrized two-node DLL form has joint continuity in time and input. -/
open Set
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The target is attained by a genuine minimizing input and an interior time. -/
theorem exists_interior_compact_minimum_eq {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) (F : ℝ → X → ℝ)
    (hF : Continuous (Function.uncurry F)) {a b g : ℝ} (hab : a ≤ b)
    (ha : sInf (F a '' K) < g) (hb : g < sInf (F b '' K)) :
    ∃ t ∈ Ioo a b, sInf (F t '' K) = g ∧ ∃ x ∈ K, F t x = g ∧ ∀ y ∈ K, g ≤ F t y := by
  have hcont : Continuous (fun t => sInf (F t '' K)) := hK.continuous_sInf hF
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo hab hcont.continuousOn ⟨ha,hb⟩
  have hft : Continuous (F t) := hF.comp (Continuous.prodMk_right t)
  obtain ⟨x,hx,hxv,hmin⟩ := hK.exists_sInf_image_eq_and_le hne hft.continuousOn
  exact ⟨t,ht,he,x,hx,hxv.symm.trans he,fun y hy => (hxv.symm.trans he).symm.le.trans (hmin y hy)⟩

theorem physicalDllTimePlainEnergy_joint_continuous {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) :
    Continuous (fun z : ℝ × Operator D => physicalDllTimePlainEnergy H hH β z.1 A z.2) := by
  classical
  simp only [physicalDllTimePlainEnergy, dllGaussianPlainForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, bohrPhasedFamily,
    Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, Qatlib.Concepts.GibbsSource.CkgBounds.hsInner_eq_sum]
  have hc (L : Operator D →ₗ[ℂ] Operator D) : Continuous (fun z : ℝ × Operator D => L z.2) :=
    L.continuous_of_finiteDimensional.comp continuous_snd
  fun_prop

#print axioms exists_interior_compact_minimum_eq
#print axioms physicalDllTimePlainEnergy_joint_continuous
end QuantumAlgorithmResearch.GibbsParentHamiltonian
