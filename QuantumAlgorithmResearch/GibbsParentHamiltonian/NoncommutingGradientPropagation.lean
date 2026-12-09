import Mathlib.Analysis.ODE.Gronwall
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingGradientPairing
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalFlowDerivative
import QuantumAlgorithmResearch.GibbsParentHamiltonian.IncidentTimeComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Complete noncommuting gradient propagation under explicit local multipliers

The actual derivative of the original same-Gibbs gradient is consumed by
the proved all-axis interaction bound and scalar Gronwall. Both time
orientations retain the original Hamiltonian, complex input and complete
Pauli family. No pairwise commutation, external rate or parent-comparison
hypothesis is assumed. Local sharp/flat bounds remain explicit premises;
their size-independent high-temperature specialization is not proved here.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Set
open scoped Topology

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Scalar two-sided-time Gronwall, used only after the actual source derivative
and its interaction pairing bound have been proved. -/
theorem nonneg_real_flow_le_exp_abs (f fd : ℝ → ℝ) (C : ℝ)
    (hf : ∀ t, 0 ≤ f t) (hd : ∀ t, HasDerivAt f (fd t) t)
    (hb : ∀ t, |fd t| ≤ C * f t) (t : ℝ) :
    f t ≤ f 0 * Real.exp (C * |t|) := by
  have hpos (g gd : ℝ → ℝ) (hg : ∀ s, 0 ≤ g s)
      (hdg : ∀ s, HasDerivAt g (gd s) s)
      (hbg : ∀ s, |gd s| ≤ C * g s) (T : ℝ) (hT : 0 ≤ T) :
      g T ≤ g 0 * Real.exp (C * T) := by
    have hc : Continuous g := continuous_iff_continuousAt.mpr (fun s => (hdg s).continuousAt)
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := g) (f' := gd) (δ := g 0) (K := C) (ε := 0) (a := 0) (b := T)
      hc.continuousOn (fun s _ => (hdg s).hasDerivWithinAt)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (hg 0)])
      (fun s _ => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hg s), add_zero] using hbg s)
      T ⟨hT, le_rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hg T), gronwallBound_ε0, sub_zero] using h
  by_cases ht : 0 ≤ t
  · simpa only [abs_of_nonneg ht] using hpos f fd hf hd hb t ht
  · have hdneg (s : ℝ) : HasDerivAt (fun u : ℝ => f (-u)) (-(fd (-s))) s := by
      simpa only [neg_mul, mul_neg, mul_one] using! (hd (-s)).comp s (hasDerivAt_id s).neg
    have h := hpos (fun s => f (-s)) (fun s => -(fd (-s)))
      (fun s => hf (-s)) hdneg (fun s => by simpa only [abs_neg] using hb (-s))
      (-t) (le_of_lt (neg_pos.mpr (lt_of_not_ge ht)))
    simpa only [neg_neg, neg_zero, abs_of_neg (lt_of_not_ge ht)] using h

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Actual noncommuting bare-gradient propagation at every real time.
Only the explicit local modular multiplier premises remain to be bounded
uniformly from the physical high-temperature inputs. -/
theorem physicalNoncommutingPauliGradientSq_growth
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K M : ℝ)
    (hK0 : 0 ≤ K) (hM : 1 ≤ M) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsharp : ∀ p : Fin n × Fin 3,
      ‖sharp (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3,
      ‖flat (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y -
        physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2) ≤
      Real.exp ((2 * Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2)) * |t|) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  let H := pauliProductHamiltonian w J
  let ρ := hermGibbs H hH β
  let Z (s : ℝ) := physicalRealTimeEvolution H hH s Y
  let f (s : ℝ) := ∑ p : Fin n × Fin 3, kmsNorm ρ
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Z s - Z s * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2
  let fd (s : ℝ) := 2 * ∑ p : Fin n × Fin 3, (kmsInner ρ
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Z s - Z s * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
    (Complex.I • ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H - H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) * Z s -
      Z s * (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * H - H * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)))).re
  let C := 2 * Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2)
  have hd (s : ℝ) : HasDerivAt f (fd s) s :=
    hasDerivAt_sum_kmsNorm_commutator_sq H hH β s (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y
  have hb (s : ℝ) : |fd s| ≤ C * f s :=
    noncommutingPauliProduct_gradientPairing_le w J (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef H hH β)
      (Z s) K M hK0 hM k hk hK hsharp hflat
  have hf (s : ℝ) : 0 ≤ f s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h := nonneg_real_flow_le_exp_abs f fd C hf hd hb t
  have hz : Z 0 = Y := by
    have hzero : bohrEvolution hH.eigenvalues 0 (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH Y) =
        Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH Y := by
      ext i j
      simp [bohrEvolution, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase]
    change Qatlib.Concepts.GibbsSource.SourceForms.hermPhysicalCoordinates H hH
      (bohrEvolution hH.eigenvalues 0 (Qatlib.Concepts.GibbsSource.SourceForms.hermEnergyCoordinates H hH Y)) = Y
    rw [hzero, Qatlib.Concepts.GibbsSource.SourceForms.hermPhysical_energy_inverse]
  dsimp only [f] at h
  rw [hz] at h
  simpa only [Z, ρ, H, C] using (h.trans_eq (mul_comm _ _))

/-- Reverse-time growth for the same original complete physical gradient. -/
theorem physicalNoncommutingPauliGradientSq_reverse_growth
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K M : ℝ)
    (hK0 : 0 ≤ K) (hM : 1 ≤ M) (k : ℕ)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsharp : ∀ p : Fin n × Fin 3,
      ‖sharp (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (hflat : ∀ p : Fin n × Fin 3,
      ‖flat (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)‖ ≤ M)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    (∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2) ≤
      Real.exp ((2 * Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 * (M ^ (k - 1)) ^ 2)) * |t|) *
        ∑ p : Fin n × Fin 3, kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y -
            physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 := by
  have h := physicalNoncommutingPauliGradientSq_growth w J hH β K M hK0 hM k hk hK hsharp hflat
    (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y) (-t)
  have hinv : physicalRealTimeEvolution (pauliProductHamiltonian w J) hH (-t)
      (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y) = Y := by
    simpa only [neg_neg] using physicalRealTimeEvolution_neg_inverse_source
      (pauliProductHamiltonian w J) hH (-t) Y
  simpa only [hinv, abs_neg] using h

end QuantumAlgorithmResearch.GibbsParentHamiltonian
