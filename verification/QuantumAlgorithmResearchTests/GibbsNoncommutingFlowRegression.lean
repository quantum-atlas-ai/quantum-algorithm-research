import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingGradientPropagation
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily


/-!
# Literal consumers of actual noncommuting physical flow and propagation

All curves are the original matrix-exponential real-time evolution. The
interaction support and strength remain local and pairwise commutation is
not assumed. The modular multiplier premises are explicit, not asserted to
follow from arbitrary noncommuting H at every temperature.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsNoncommutingFlowRegression

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian)
    (X : Operator D) (t : ℝ) :
    HasDerivAt (fun s : ℝ => physicalRealTimeEvolution H hH s X)
      (Complex.I • (H * physicalRealTimeEvolution H hH t X -
        physicalRealTimeEvolution H hH t X * H)) t :=
  hasDerivAt_physicalRealTimeEvolution H hH t X

example {D : ℕ} (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (X : Operator D) :
    (kmsInner (hermGibbs H hH β) X (Complex.I • (H * X - X * H))).re = 0 :=
  re_kmsInner_hermGibbs_smul_commutator H hH β X

example {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ)
    (A : P → Operator D) (X : Operator D) :
    HasDerivAt (fun s : ℝ => ∑ p, kmsNorm (hermGibbs H hH β)
      (A p * physicalRealTimeEvolution H hH s X -
        physicalRealTimeEvolution H hH s X * A p) ^ 2)
      (2 * ∑ p, (kmsInner (hermGibbs H hH β)
        (A p * physicalRealTimeEvolution H hH t X -
          physicalRealTimeEvolution H hH t X * A p)
        (Complex.I • ((A p * H - H * A p) * physicalRealTimeEvolution H hH t X -
          physicalRealTimeEvolution H hH t X * (A p * H - H * A p)))).re) t :=
  hasDerivAt_sum_kmsNorm_commutator_sq H hH β t A X

variable {n : ℕ} {ι : Type*} [Fintype ι]

example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * Y - Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalNoncommutingPauliGradientSq_growth w J hH β K M hK0 hM k hk hK hsharp hflat Y t

example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
            physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ^ 2 :=
  physicalNoncommutingPauliGradientSq_reverse_growth w J hH β K M hK0 hM k hk hK hsharp hflat Y t

-- This consumer supplies a genuinely anti-Hermitian, not silently Hermitian, input.
example {D : ℕ} (H : Operator D) (hH : H.IsHermitian) (β : ℝ) :
    (kmsInner (hermGibbs H hH β) (Complex.I • (1 : Operator D))
      (Complex.I • (H * (Complex.I • (1 : Operator D)) -
        (Complex.I • (1 : Operator D)) * H))).re = 0 :=
  re_kmsInner_hermGibbs_smul_commutator H hH β _

#print axioms hasDerivAt_physicalRealTimeEvolution
#print axioms re_kmsInner_hermGibbs_smul_commutator
#print axioms hasDerivAt_sum_kmsNorm_commutator_sq
#print axioms physicalNoncommutingPauliGradientSq_growth
#print axioms physicalNoncommutingPauliGradientSq_reverse_growth

end QuantumAlgorithmResearchTests.GibbsNoncommutingFlowRegression
