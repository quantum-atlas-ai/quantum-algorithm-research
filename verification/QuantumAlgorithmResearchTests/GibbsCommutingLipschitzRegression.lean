import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCommutatorLipschitz
import QuantumAlgorithmResearch.GibbsParentHamiltonian.CommutingIncidentSum
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
Literal consumers use the actual total-H Gibbs state and original-coordinate
matrix exponentials. Neither a joint spectral basis nor the target weighted
inequality is supplied as a premise. Degenerate spectra are permitted.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ}

example (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (A : Operator D) (hcomm : Commute A H) :
    A * fourthRoot (hermGibbs H hH β) = fourthRoot (hermGibbs H hH β) * A :=
  (commute_fourthRoot_hermGibbs_of_commute H hH β A hcomm).eq

example (T : Operator D) (hT : T.IsHermitian) (z : ℂ) :
    hermFunctionalCalculus T hT (fun x => Complex.exp (z * (x : ℂ))) =
      NormedSpace.exp (z • T) :=
  hermFunctionalCalculus_complex_exp T hT z

example (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (T : Operator D) (hT : T.IsHermitian) (hcomm : Commute T H)
    (f g : ℝ → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hfg : ∀ i j, ‖f (hT.eigenvalues i) - f (hT.eigenvalues j)‖ ≤
      L * ‖g (hT.eigenvalues i) - g (hT.eigenvalues j)‖) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates T hT (Matrix.diagonal (fun i => f (hT.eigenvalues i))) * Y -
          Y * Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates T hT (Matrix.diagonal (fun i => f (hT.eigenvalues i)))) ≤
      L * kmsNorm (hermGibbs H hH β)
        (Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates T hT (Matrix.diagonal (fun i => g (hT.eigenvalues i))) * Y -
          Y * Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates T hT (Matrix.diagonal (fun i => g (hT.eigenvalues i)))) :=
  kmsNorm_hermGibbs_functionalCalculus_commutator_le H hH β T hT hcomm f g L hL hfg Y

example (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (T : Operator D) (hT : T.IsHermitian) (hcomm : Commute T H)
    (s L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ i j, ‖(Real.exp (s * hT.eigenvalues i) : ℂ) -
        (Real.exp (s * hT.eigenvalues j) : ℂ)‖ ≤
      L * |hT.eigenvalues i - hT.eigenvalues j|) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (NormedSpace.exp ((s : ℂ) • T) * Y - Y * NormedSpace.exp ((s : ℂ) • T)) ≤
      L * kmsNorm (hermGibbs H hH β) (T * Y - Y * T) := by
  have h := kmsNorm_hermGibbs_scalar_lipschitz_commutator H hH β T hT hcomm
    (fun x => (Real.exp (s * x) : ℂ)) L hL hf Y
  simpa only [hermFunctionalCalculus_real_exp] using h

example (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (T : Operator D) (hT : T.IsHermitian) (hcomm : Commute T H)
    (s r L : ℝ) (hL : 0 ≤ L)
    (hfg : ∀ i j, ‖(Real.exp (s * hT.eigenvalues i) : ℂ) -
        (Real.exp (s * hT.eigenvalues j) : ℂ)‖ ≤
      L * ‖(Real.exp (r * hT.eigenvalues i) : ℂ) -
        (Real.exp (r * hT.eigenvalues j) : ℂ)‖) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (NormedSpace.exp ((s : ℂ) • T) * Y - Y * NormedSpace.exp ((s : ℂ) • T)) ≤
      L * kmsNorm (hermGibbs H hH β)
        (NormedSpace.exp ((r : ℂ) • T) * Y - Y * NormedSpace.exp ((r : ℂ) • T)) := by
  have h := kmsNorm_hermGibbs_functionalCalculus_commutator_le H hH β T hT hcomm
    (fun x => (Real.exp (s * x) : ℂ)) (fun x => (Real.exp (r * x) : ℂ)) L hL hfg Y
  simpa only [hermFunctionalCalculus_real_exp] using h

example (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (T : Operator D) (hT : T.IsHermitian) (hcomm : Commute T H)
    (t : ℝ) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (NormedSpace.exp (((t : ℂ) * Complex.I) • T) * Y -
          Y * NormedSpace.exp (((t : ℂ) * Complex.I) • T)) ≤
      |t| * kmsNorm (hermGibbs H hH β) (T * Y - Y * T) := by
  have hf : ∀ i j, ‖Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hT.eigenvalues i) t - Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase (hT.eigenvalues j) t‖ ≤
      |t| * |hT.eigenvalues i - hT.eigenvalues j| := fun i j =>
    norm_bohrPhase_sub_le _ _ t
  have he : (fun x : ℝ => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase x t) =
      (fun x : ℝ => Complex.exp (((t : ℂ) * Complex.I) * (x : ℂ))) := by
    funext x
    unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
    congr 1
    push_cast
    ring
  have h := kmsNorm_hermGibbs_scalar_lipschitz_commutator H hH β T hT hcomm
    (fun x => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase x t) |t| (abs_nonneg t) hf Y
  rw [he, hermFunctionalCalculus_complex_exp] at h
  exact h

example (H : Operator D) (hH : H.IsHermitian) (β : ℝ)
    (P : Operator D) (hP : P.IsHermitian) (hcomm : Commute H (P * H * P))
    (f : ℝ → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ i j,
      ‖f ((incidentHamiltonian_isHermitian H P hH hP).eigenvalues i) -
        f ((incidentHamiltonian_isHermitian H P hH hP).eigenvalues j)‖ ≤
      L * |(incidentHamiltonian_isHermitian H P hH hP).eigenvalues i -
        (incidentHamiltonian_isHermitian H P hH hP).eigenvalues j|) (Y : Operator D) :
    kmsNorm (hermGibbs H hH β)
        (hermFunctionalCalculus (incidentHamiltonian H P)
            (incidentHamiltonian_isHermitian H P hH hP) f * Y -
          Y * hermFunctionalCalculus (incidentHamiltonian H P)
            (incidentHamiltonian_isHermitian H P hH hP) f) ≤
      L * kmsNorm (hermGibbs H hH β)
        (incidentHamiltonian H P * Y - Y * incidentHamiltonian H P) :=
  kmsNorm_hermGibbs_scalar_lipschitz_commutator H hH β _
    (incidentHamiltonian_isHermitian H P hH hP)
    (incidentHamiltonian_commute_hamiltonian H P hcomm) f L hL hf Y

example (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (p : Fin n × Fin 3)
    (hcomm : Commute H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
    (q : ℝ → ℝ) (Lq M : ℝ) (hLq : 0 ≤ Lq) (hM : 0 ≤ M)
    (hq : ∀ i j,
      |q (2 * (incidentHamiltonian_isHermitian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) hH
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p)).eigenvalues i) -
        q (2 * (incidentHamiltonian_isHermitian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) hH
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p)).eigenvalues j)| ≤
      Lq * |2 * (incidentHamiltonian_isHermitian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) hH
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p)).eigenvalues i -
        2 * (incidentHamiltonian_isHermitian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) hH
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p)).eigenvalues j|)
    (hbound : ∀ i,
      |q (2 * (incidentHamiltonian_isHermitian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) hH
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p)).eigenvalues i)| ≤ M)
    (t : ℝ) (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    let T := incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
    let hT := incidentHamiltonian_isHermitian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) hH
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p)
    kmsNorm (hermGibbs H hH β)
        (hermFunctionalCalculus T hT (dllLocalTimeSymbol q t) * Y -
          Y * hermFunctionalCalculus T hT (dllLocalTimeSymbol q t)) ≤
      (2 * (Lq + M * |t|)) * kmsNorm (hermGibbs H hH β) (T * Y - Y * T) :=
  kmsNorm_hermGibbs_incident_dllLocalTimeSymbol_commutator H hH β _
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n p) hcomm q Lq M hLq hM hq hbound t Y

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (β : ℝ) (p : Fin n × Fin 3) (B : ι → Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n))
    (hHsum : H = ∑ i, B i) (S : Finset ι)
    (hpair : ∀ i j, Commute (B i) (B j))
    (hflip : ∀ i, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * B i * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p =
      if i ∈ S then -(B i) else B i) :
    Commute (incidentHamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
      (fourthRoot (hermGibbs H hH β)) := by
  apply commute_fourthRoot_hermGibbs_of_commute H hH β
  apply incidentHamiltonian_commute_hamiltonian H (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
  rw [hHsum]
  exact commute_sum_conjugate_of_pairwise_conjugation_signs _ B S hpair hflip

#print axioms commute_hermFunctionalCalculus_of_commute
#print axioms commute_fourthRoot_hermGibbs_of_commute
#print axioms kmsNorm_hermGibbs_functionalCalculus_commutator_le
#print axioms kmsNorm_hermGibbs_incident_dllLocalTimeSymbol_commutator

end QuantumAlgorithmResearch.GibbsParentHamiltonian
