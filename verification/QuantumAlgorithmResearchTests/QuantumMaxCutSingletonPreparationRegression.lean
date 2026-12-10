import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchedSingletonPreparation
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

set_option autoImplicit false
open scoped BigOperators ComplexOrder
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open DyadicSingletonPreparation MatchedSingletonPreparation FiniteSamplingEnergy
open PhysicalGlobalState GeneralGraphStateRounding ActualGaussianProjection
open ActualProjectionIntervals ConservativeMatchingRounding IndependentMatchingBridge

-- Zero precision really chooses the antipodal spinor, after scanning both
-- buckets. The complete tape includes every vertex, even at zero precision.
example : positiveMass 0 = 0 := by decide +kernel
example : positiveMass 2 = 3 / 4 := by decide +kernel
example : productCounted 2 0 (fun i => Fin.elim0 i) = ((fun _ => 1), 4) := by
  decide +kernel
example : productCounted 0 3 (fun i => Fin.elim0 i) = ((fun i => Fin.elim0 i), 0) := by
  decide +kernel

-- Executable flat layout and joint fibers; these distinguish independent
-- singleton blocks from accidentally reusing the same bits at every vertex.
example : (bitIndex (n := 2) (a := 2) 1 0).val = 2 := rfl
example : labels 2 2 ![false, false, true, true] = ![0, 1] := by decide +kernel
example : (Finset.univ.filter (fun bits : Reg 4 => labels 2 2 bits = ![0, 0])).card = 9 := by
  decide +kernel
example : (Finset.univ.filter (fun bits : Reg 4 => labels 2 2 bits = ![1, 1])).card = 1 := by
  decide +kernel

-- Source fair-bit charge and actual bucket comparisons have separate
-- meanings. Neither is asserted to be the total decoder bit complexity.
example (n a : ℕ) (z : ((Fin n → Fin 2) × ℕ) × ℕ)
    (hz : z ∈ (productProgram n a).support) : z.1.2 ≤ 2 * n ∧ z.2 = n * a :=
  productProgram_paths n a z hz

-- The average is over one actual n*a-bit tape and equals the tensor of
-- the actual local dyadic densities, without an independence certificate.
example {n : ℕ} (vb : Fin n → Fin 3 → ℝ) (a : ℕ) :
    fairBitAverageDensity (n * a) (productPath vb a) =
      fun x y => ∏ v : Fin n, localDensity (vb v) a (x v) (y v) :=
  average_product_eq vb a

-- Physicality holds on every tape, including labels with zero probability.
example {n : ℕ} (vb : Fin n → Fin 3 → ℝ) (hv : ∀ v, ∑ k, vb v k ^ 2 = 1)
    (M : List (Fin n × Fin n)) (hM : IsValidMatching M) (a : ℕ) (bits : Reg (n * a)) :
    (matchedPath vb M a bits).PosSemidef ∧ Matrix.trace (matchedPath vb M a bits) = 1 :=
  matchedPath_physical vb hv M hM a bits

-- Full original-Hamiltonian consumer after the actual projection and
-- positive integer-weight filter. No unit, matching-validity, distribution,
-- physicality or energy-error certificate is supplied as an assumption.
example {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (src dst : E → Fin n) (hne : ∀ e, src e ≠ dst e)
    (T xi omega : ℚ) (N K : ℕ) (hN : 0 < N) (b s : ℕ)
    (Bhat : Matrix (Fin n) (Fin n) ℚ) (main : Reg (3 * n * b))
    (jSolver : GraphMatchingIndex src dst) (a : ℕ) :
    let vb := projectedBloch T N K hN b Bhat main
    let upper := fun e => (projectionInterval T N K hN b Bhat main xi s (src e) (dst e)).2
    let M := graphMatchingCandidate src dst (positiveIntegerMatching src dst upper omega jSolver)
    |(Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst * globalUPMDensity vb M)).re -
      (Matrix.trace (globalGraphHamiltonian (fun _ : E => 1) src dst *
        fairBitAverageDensity (n * a) (matchedPath vb M a))).re| ≤
      2 * (n : ℝ) * (1 / (2 ^ a : ℝ)) * Fintype.card E :=
  actual_matching_singleton_energy_error src dst hne T xi omega N K hN b s Bhat main jSolver a
