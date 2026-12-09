import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGLogarithmicDegreeDominance
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCanonicalSourceSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Canonical Parameter Elimination & $(m, K)$ / $(B, N_\varepsilon, K)$ Six-Level Complexity Envelopes

This module specializes the six-level logarithmic execution complexity hierarchy of
`GrandDAGLogarithmicDegreeDominance` (`logarithmicPrimitiveEnvelope`,
`logarithmicUniversalEnvelope`, `logarithmicExecutionPolyEnvelope`,
`asymptoticLogHostScaleEnvelope`, `bivariateLogHostScaleBound`,
`bivariateLogDegreeEnvelope`) to the canonical parameter tuples of the canonical coupling
families from `RegisteredScanCanonicalSourceSynthesis`, eliminating auxiliary parameters
`(R, J, p, r_step, B_c, B_M)` so that all complexity bounds depend solely on `(m, K)` or
`(B, N_ε, K)`:

1. **Part 1 — Canonical `(m, K)` Coalescing Parameter Elimination**
   (`B = m`, `R = m`, `J = 0`, `p = m - 1`, `r_step = 1`, `N_ε = 1`, `B_c = m`, `B_M = 2 * m`):
   Defines `canonicalCoalescingCountPrecision`, `canonicalCoalescingAngleBits`,
   `canonicalCoalescingMixingSteps`, `canonicalCoalescingLogHostScale`,
   `canonicalCoalescingBivariateScale`, `canonicalCoalescingPrimitiveEnvelope`,
   `canonicalCoalescingUniversalEnvelope`, `canonicalCoalescingPolyEnvelope`,
   `canonicalCoalescingAsymptoticEnvelope`, and `canonicalCoalescingBivariateEnvelope`,
   and proves monotonicity in `(m, K)` together with the six-level dominance hierarchy
   `canonicalCoalescing_six_level_parameter_eliminated_hierarchy`.
2. **Part 2 — Canonical `(B, N_ε, K)` 3-State Refresh-Swap Parameter Elimination**
   (`m = 2`, `R = 2`, `J = 0`, `p = 1`, `r_step = 1`, `B_c = 2`, `B_M = 4`):
   Defines `canonicalSwapRefresh3CountPrecision`, `canonicalSwapRefresh3AngleBits`,
   `canonicalSwapRefresh3MixingSteps`, `canonicalSwapRefresh3LogHostScale`,
   `canonicalSwapRefresh3BivariateScale`, `canonicalSwapRefresh3PrimitiveEnvelope`,
   `canonicalSwapRefresh3UniversalEnvelope`, `canonicalSwapRefresh3PolyEnvelope`,
   `canonicalSwapRefresh3AsymptoticEnvelope`, and `canonicalSwapRefresh3BivariateEnvelope`,
   and proves monotonicity in `(B, N_ε, K)` together with the six-level dominance hierarchy
   `canonicalSwapRefresh3_six_level_parameter_eliminated_hierarchy`.
3. **Part 3 — Parameter-Eliminated Canonical G2 Endpoints & Master Synthesis**
   (`uniformCoalescingSource_parameter_eliminated_six_level_endpoint`,
   `swapRefreshSource3_parameter_eliminated_six_level_endpoint`,
   `grandDAG_canonical_parameter_elimination_master_synthesis`):
   Unites the `H = 0` singleton gate bound `cardinalitySingletonGatePoly m` with the
   parameter-eliminated six-level positive-height hierarchies and `(1 / 2 : ℝ) ^ K`
   stationary density convergence for `uniformCoalescingSource` and `swapRefreshSource3`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCanonicalParameterElimination

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Turing


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGRollingCost
open Matrix GrandDAGScan FixedAngle GrandObserved
open RegisteredScanMass RegisteredScanCleanupLayout
open RegisteredScanController RegisteredScanFiniteSourcePlan
open RegisteredScanExternalEventStep RegisteredScanExternalTranscript
open RegisteredScanDriverLoopTrace RegisteredScanPrimitiveTableBudget GrandDAGTableHostBill
open GrandDAGLookupTableSynthesis GrandDAGTotalHostComplexity RegisteredScan
open GrandDAGUniversalRegisteredScan GrandDAGUniversalHostAndTableSynthesis
open GrandDAGCardinalityPolynomialSynthesis RegisteredScanQuantitativeSchedule
open RegisteredScanPrecisionToComplexity GrandDAGMasterComplexityDominance
open RegisteredScanCompleteG2 GrandDAGLogarithmicComplexitySynthesis
open RegisteredScanCanonicalSourceSynthesis RegisteredScanLogarithmicMasterSynthesis
open GrandDAGAsymptoticDegreeSynthesis GrandDAGLogarithmicDegreeDominance
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: Canonical `(m, K)` Coalescing Parameter Elimination -/

/-- Canonical count-precision schedule `k(m, K)` at `p = m - 1`, `r_step = 1`, `N_ε = 1`,
`B_c = m`, `B_M = 2 * m`. -/
def canonicalCoalescingCountPrecision (m K : ℕ) : ℕ :=
  registeredScanLogCountPrecision (m - 1) 1 1 m (2 * m) K

/-- Canonical rotation-angle bit-width schedule `b(m, K)` at `p = m - 1`, `r_step = 1`,
`N_ε = 1`, `B_c = m`. -/
def canonicalCoalescingAngleBits (m K : ℕ) : ℕ :=
  registeredScanLogAngleBits (m - 1) 1 1 m K

theorem pos_canonicalCoalescingAngleBits (m K : ℕ) :
    0 < canonicalCoalescingAngleBits m K :=
  pos_registeredScanLogAngleBits (m - 1) 1 1 m K

/-- Canonical mixing step schedule `j(m, K) = m + 2 * (K + 1)` at `r_step = 1`, `N_ε = 1`,
`B_c = m`. -/
def canonicalCoalescingMixingSteps (m K : ℕ) : ℕ :=
  positiveHeightMixingSchedule 1 1 m K

/-- Canonical `(m, K)` logarithmic host-scale polynomial at `B = m`, `R = m`, `J = 0`,
`p = m - 1`, `r_step = 1`, `N_ε = 1`, `B_c = m`, `B_M = 2 * m`. -/
def canonicalCoalescingLogHostScale (m K : ℕ) : ℕ :=
  logarithmicHostScalePoly m m m 0 (m - 1) 1 1 m (2 * m) K

/-- Canonical `(m, K)` bivariate host-scale bound at `B = m`, `R = m`, `J = 0`,
`p = m - 1`, `r_step = 1`, `N_ε = 1`, `B_c = m`, `B_M = 2 * m`. -/
def canonicalCoalescingBivariateScale (m K : ℕ) : ℕ :=
  bivariateLogHostScaleBound m m m 0 (m - 1) 1 1 m (2 * m) K

/-- Canonical `(m, K)` primitive-table execution envelope at `B = m`, `R = m`, `J = 0`,
`p = m - 1`, `r_step = 1`, `N_ε = 1`, `B_c = m`, `B_M = 2 * m`. -/
def canonicalCoalescingPrimitiveEnvelope {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop m K : ℕ) : TotalExecutionLedger :=
  logarithmicPrimitiveEnvelope m m m 0 G lookup D C_init C_loop (m - 1) 1 1 m (2 * m) K

/-- Canonical `(m, K)` universal execution envelope at `B = m`, `R = m`, `J = 0`,
`p = m - 1`, `r_step = 1`, `N_ε = 1`, `B_c = m`, `B_M = 2 * m`. -/
def canonicalCoalescingUniversalEnvelope (C_init C_loop m K : ℕ) : TotalExecutionLedger :=
  logarithmicUniversalEnvelope m m m 0 C_init C_loop (m - 1) 1 1 m (2 * m) K

/-- Canonical `(m, K)` cardinality-polynomial execution envelope at `B = m`, `R = m`,
`J = 0`, `p = m - 1`, `r_step = 1`, `N_ε = 1`, `B_c = m`, `B_M = 2 * m`. -/
def canonicalCoalescingPolyEnvelope (C_init C_loop m K : ℕ) : TotalExecutionLedger :=
  logarithmicExecutionPolyEnvelope m m m 0 C_init C_loop (m - 1) 1 1 m (2 * m) K

/-- Canonical `(m, K)` single-parameter asymptotic host-scale envelope at `B = m`, `R = m`,
`J = 0`, `p = m - 1`, `r_step = 1`, `N_ε = 1`, `B_c = m`, `B_M = 2 * m`. -/
def canonicalCoalescingAsymptoticEnvelope (C_init C_loop m K : ℕ) : TotalExecutionLedger :=
  asymptoticLogHostScaleEnvelope m m m 0 C_init C_loop (m - 1) 1 1 m (2 * m) K

/-- Canonical `(m, K)` bivariate execution degree envelope at `B = m`, `R = m`, `J = 0`,
`p = m - 1`, `r_step = 1`, `N_ε = 1`, `B_c = m`, `B_M = 2 * m`. -/
def canonicalCoalescingBivariateEnvelope (C_init C_loop m K : ℕ) : TotalExecutionLedger :=
  bivariateLogDegreeEnvelope m m m 0 C_init C_loop (m - 1) 1 1 m (2 * m) K

theorem canonicalCoalescingCountPrecision_mono {m₁ m₂ K₁ K₂ : ℕ}
    (hm : m₁ ≤ m₂) (hK : K₁ ≤ K₂) :
    canonicalCoalescingCountPrecision m₁ K₁ ≤ canonicalCoalescingCountPrecision m₂ K₂ :=
  registeredScanLogCountPrecision_mono (by omega) le_rfl le_rfl hm (by omega) hK

theorem canonicalCoalescingAngleBits_mono {m₁ m₂ K₁ K₂ : ℕ}
    (hm : m₁ ≤ m₂) (hK : K₁ ≤ K₂) :
    canonicalCoalescingAngleBits m₁ K₁ ≤ canonicalCoalescingAngleBits m₂ K₂ :=
  registeredScanLogAngleBits_mono (by omega) le_rfl le_rfl hm hK

theorem canonicalCoalescingMixingSteps_mono {m₁ m₂ K₁ K₂ : ℕ}
    (hm : m₁ ≤ m₂) (hK : K₁ ≤ K₂) :
    canonicalCoalescingMixingSteps m₁ K₁ ≤ canonicalCoalescingMixingSteps m₂ K₂ :=
  positiveHeightMixingSchedule_mono le_rfl le_rfl hm hK

theorem canonicalCoalescingLogHostScale_mono {m₁ m₂ K₁ K₂ : ℕ}
    (hm : m₁ ≤ m₂) (hK : K₁ ≤ K₂) :
    canonicalCoalescingLogHostScale m₁ K₁ ≤ canonicalCoalescingLogHostScale m₂ K₂ :=
  logarithmicHostScalePoly_mono hm hm hm le_rfl (by omega) le_rfl le_rfl hm (by omega) hK

theorem canonicalCoalescingBivariateScale_mono {m₁ m₂ K₁ K₂ : ℕ}
    (hm : m₁ ≤ m₂) (hK : K₁ ≤ K₂) :
    canonicalCoalescingBivariateScale m₁ K₁ ≤ canonicalCoalescingBivariateScale m₂ K₂ :=
  bivariateLogHostScaleBound_mono hm hm hm le_rfl (by omega) le_rfl le_rfl hm (by omega) hK

theorem canonicalCoalescingPolyEnvelope_mono
    {C_init₁ C_init₂ C_loop₁ C_loop₂ m₁ m₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hm : m₁ ≤ m₂) (hK : K₁ ≤ K₂) :
    (canonicalCoalescingPolyEnvelope C_init₁ C_loop₁ m₁ K₁).Le
      (canonicalCoalescingPolyEnvelope C_init₂ C_loop₂ m₂ K₂) :=
  logarithmicExecutionPolyEnvelope_mono hm hm hm le_rfl hCi hCl
    (by omega) le_rfl le_rfl hm (by omega) hK

theorem canonicalCoalescingAsymptoticEnvelope_mono
    {C_init₁ C_init₂ C_loop₁ C_loop₂ m₁ m₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hm : m₁ ≤ m₂) (hK : K₁ ≤ K₂) :
    (canonicalCoalescingAsymptoticEnvelope C_init₁ C_loop₁ m₁ K₁).Le
      (canonicalCoalescingAsymptoticEnvelope C_init₂ C_loop₂ m₂ K₂) :=
  asymptoticLogHostScaleEnvelope_mono hm hm hm le_rfl hCi hCl
    (by omega) le_rfl le_rfl hm (by omega) hK

theorem canonicalCoalescingBivariateEnvelope_mono
    {C_init₁ C_init₂ C_loop₁ C_loop₂ m₁ m₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hm : m₁ ≤ m₂) (hK : K₁ ≤ K₂) :
    (canonicalCoalescingBivariateEnvelope C_init₁ C_loop₁ m₁ K₁).Le
      (canonicalCoalescingBivariateEnvelope C_init₂ C_loop₂ m₂ K₂) :=
  bivariateLogDegreeEnvelope_mono hm hm hm le_rfl hCi hCl
    (by omega) le_rfl le_rfl hm (by omega) hK

theorem canonicalCoalescingLogHostScale_le_bivariateScale (m K : ℕ) :
    canonicalCoalescingLogHostScale m K ≤ canonicalCoalescingBivariateScale m K :=
  logarithmicHostScalePoly_le_bivariateLogHostScaleBound m m m 0 (m - 1) 1 1 m (2 * m) K

/-- Five-level canonical `(m, K)` envelope domination chain (`0 < m`). -/
theorem canonicalCoalescing_envelope_five_level_chain {n κ m : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (hm : 0 < m) (C_init C_loop K : ℕ) :
    let prim := canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K
    let univ := canonicalCoalescingUniversalEnvelope C_init C_loop m K
    let poly := canonicalCoalescingPolyEnvelope C_init C_loop m K
    let asymp := canonicalCoalescingAsymptoticEnvelope C_init C_loop m K
    let bivar := canonicalCoalescingBivariateEnvelope C_init C_loop m K
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    prim.Le poly ∧
    prim.Le asymp ∧
    prim.Le bivar :=
  logarithmic_envelope_five_level_chain (m := m) (B := m) (R := m) (J := 0) (p := m - 1)
    G lookup D C_init C_loop 1 1 m (2 * m) K (by omega)

theorem coalescing_cap_eq {m : ℕ} (hm : 0 < m) : m + 0 = (m - 1) + 1 := by
  omega

/-- Six-Level Parameter-Eliminated `(m, K)` Execution Ledger Hierarchy:
For any source `(G, lookup, D)` evaluated at the canonical `(m, K)` tuple (`B = m`, `R = m`,
`J = 0`, `p = m - 1`, `r_step = 1`, `N_ε = 1`, `B_c = m`, `B_M = 2 * m`) with `0 < m`,
automatically discharges `hcap : m + 0 = (m - 1) + 1` and certifies the complete six-level
ledger hierarchy depending solely on `(m, K)`. -/
theorem canonicalCoalescing_six_level_parameter_eliminated_hierarchy
    {n κ m : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (hm : 0 < m)
    (C_init C_loop K : ℕ)
    {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
    {fbs : List (Option (Fin 2))} {ψ tr}
    (h₀ : FirstEvent
      (partialCleanupWordFromTables κ
        (synthImageTable G m m) (synthImageBlock G m m)
        (synthPreimageTable m m 0 lookup) (synthPreimageBlock m m 0 lookup)
        (synthProbTable D m m) (synthProbBlock D m m)
        (synthRatioTable D m m) (synthRatioBlock D m m)
        (canonicalCoalescingCountPrecision m K) hm (coalescing_cap_eq hm)
        (canonicalCoalescingAngleBits m K) (pos_canonicalCoalescingAngleBits m K)
        (matches_synthImageTable G m m)
        (matches_synthPreimageTable m m 0 lookup)
        (matches_synthProbTable D m m)
        (matches_synthRatioTable D m m))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m m 0 lookup) (synthProbBlock D m m)
            (synthRatioBlock D m m)
            (canonicalCoalescingCountPrecision m K) hm (coalescing_cap_eq hm))
          (canonicalCoalescingAngleBits m K)
          (pos_canonicalCoalescingAngleBits m K) (coalescing_cap_eq hm)
          (synthPreimageBlock m m 0 lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m m) (synthPreimageBlock m m 0 lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m m 0 lookup) (synthProbBlock D m m)
            (synthRatioBlock D m m)
            (canonicalCoalescingCountPrecision m K) hm (coalescing_cap_eq hm))
          (canonicalCoalescingAngleBits m K)
          (pos_canonicalCoalescingAngleBits m K) (coalescing_cap_eq hm)
          (synthPreimageBlock m m 0 lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m m) (synthPreimageBlock m m 0 lookup)).nodes))
      [.repeat (canonicalCoalescingMixingSteps m K)] k₀ ev₀ st₀)
    (htr : ExternalTranscript
      (partialCleanupWordFromTables κ
        (synthImageTable G m m) (synthImageBlock G m m)
        (synthPreimageTable m m 0 lookup) (synthPreimageBlock m m 0 lookup)
        (synthProbTable D m m) (synthProbBlock D m m)
        (synthRatioTable D m m) (synthRatioBlock D m m)
        (canonicalCoalescingCountPrecision m K) hm (coalescing_cap_eq hm)
        (canonicalCoalescingAngleBits m K) (pos_canonicalCoalescingAngleBits m K)
        (matches_synthImageTable G m m)
        (matches_synthPreimageTable m m 0 lookup)
        (matches_synthProbTable D m m)
        (matches_synthRatioTable D m m))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m m 0 lookup) (synthProbBlock D m m)
            (synthRatioBlock D m m)
            (canonicalCoalescingCountPrecision m K) hm (coalescing_cap_eq hm))
          (canonicalCoalescingAngleBits m K)
          (pos_canonicalCoalescingAngleBits m K) (coalescing_cap_eq hm)
          (synthPreimageBlock m m 0 lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m m) (synthPreimageBlock m m 0 lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock m m 0 lookup) (synthProbBlock D m m)
            (synthRatioBlock D m m)
            (canonicalCoalescingCountPrecision m K) hm (coalescing_cap_eq hm))
          (canonicalCoalescingAngleBits m K)
          (pos_canonicalCoalescingAngleBits m K) (coalescing_cap_eq hm)
          (synthPreimageBlock m m 0 lookup).nodes
          (GrandDAGScan.block (synthImageBlock G m m) (synthPreimageBlock m m 0 lookup)).nodes))
      ev₀ st₀ fbs totalSteps evFinal stFinal)
    (htrace : tr ∈ observedTraces 1
      (repeatedProgramFromTables κ
        (synthImageTable G m m) (synthImageBlock G m m)
        (synthPreimageTable m m 0 lookup) (synthPreimageBlock m m 0 lookup)
        (synthProbTable D m m) (synthProbBlock D m m)
        (synthRatioTable D m m) (synthRatioBlock D m m)
        (canonicalCoalescingCountPrecision m K) hm (coalescing_cap_eq hm)
        (canonicalCoalescingAngleBits m K) (pos_canonicalCoalescingAngleBits m K)
        (matches_synthImageTable G m m)
        (matches_synthPreimageTable m m 0 lookup)
        (matches_synthProbTable D m m)
        (matches_synthRatioTable D m m)
        (canonicalCoalescingMixingSteps m K)) ψ) :
    let actual := actualExecutionLedger κ
      (synthImageTable G m m) (synthImageBlock G m m)
      (synthPreimageTable m m 0 lookup) (synthPreimageBlock m m 0 lookup)
      (synthProbTable D m m) (synthProbBlock D m m)
      (synthRatioTable D m m) (synthRatioBlock D m m)
      (canonicalCoalescingCountPrecision m K) hm (coalescing_cap_eq hm)
      (canonicalCoalescingAngleBits m K) (pos_canonicalCoalescingAngleBits m K)
      (matches_synthImageTable G m m)
      (matches_synthPreimageTable m m 0 lookup)
      (matches_synthProbTable D m m)
      (matches_synthRatioTable D m m)
      C_init C_loop (canonicalCoalescingMixingSteps m K) k₀ totalSteps tr
    let prim := canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K
    let univ := canonicalCoalescingUniversalEnvelope C_init C_loop m K
    let poly := canonicalCoalescingPolyEnvelope C_init C_loop m K
    let asymp := canonicalCoalescingAsymptoticEnvelope C_init C_loop m K
    let bivar := canonicalCoalescingBivariateEnvelope C_init C_loop m K
    actual.Le prim ∧
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    actual.Le poly ∧
    actual.Le asymp ∧
    actual.Le bivar :=
  logarithmic_six_level_ledger_hierarchy G lookup D hm (coalescing_cap_eq hm)
    C_init C_loop 1 1 m (2 * m) K h₀ htr htrace

/-! ## Part 2: Canonical `(B, N_ε, K)` 3-State Refresh-Swap Parameter Elimination -/

/-- Canonical count-precision schedule `k(N_ε, K)` for the 3-state refresh-swap family
(`m = 2`, `R = 2`, `J = 0`, `p = 1`, `r_step = 1`, `B_c = 2`, `B_M = 4`). -/
def canonicalSwapRefresh3CountPrecision (N_ε K : ℕ) : ℕ :=
  registeredScanLogCountPrecision 1 1 N_ε 2 4 K

/-- Canonical rotation-angle bit-width schedule `b(N_ε, K)` for the 3-state refresh-swap family
(`m = 2`, `R = 2`, `J = 0`, `p = 1`, `r_step = 1`, `B_c = 2`). -/
def canonicalSwapRefresh3AngleBits (N_ε K : ℕ) : ℕ :=
  registeredScanLogAngleBits 1 1 N_ε 2 K

theorem pos_canonicalSwapRefresh3AngleBits (N_ε K : ℕ) :
    0 < canonicalSwapRefresh3AngleBits N_ε K :=
  pos_registeredScanLogAngleBits 1 1 N_ε 2 K

/-- Canonical mixing step schedule `j(N_ε, K) = N_ε * (2 + 2 * (K + 1))` for the 3-state
refresh-swap family (`r_step = 1`, `B_c = 2`). -/
def canonicalSwapRefresh3MixingSteps (N_ε K : ℕ) : ℕ :=
  positiveHeightMixingSchedule 1 N_ε 2 K

/-- Canonical `(B, N_ε, K)` logarithmic host-scale polynomial for the 3-state refresh-swap family
(`m = 2`, `R = 2`, `J = 0`, `p = 1`, `r_step = 1`, `B_c = 2`, `B_M = 4`). -/
def canonicalSwapRefresh3LogHostScale (B N_ε K : ℕ) : ℕ :=
  logarithmicHostScalePoly 2 B 2 0 1 1 N_ε 2 4 K

/-- Canonical `(B, N_ε, K)` bivariate host-scale bound for the 3-state refresh-swap family
(`m = 2`, `R = 2`, `J = 0`, `p = 1`, `r_step = 1`, `B_c = 2`, `B_M = 4`). -/
def canonicalSwapRefresh3BivariateScale (B N_ε K : ℕ) : ℕ :=
  bivariateLogHostScaleBound 2 B 2 0 1 1 N_ε 2 4 K

/-- Canonical `(B, N_ε, K)` primitive-table execution envelope at `m = 2`, `R = 2`, `J = 0`,
`p = 1`, `r_step = 1`, `B_c = 2`, `B_M = 4`. -/
def canonicalSwapRefresh3PrimitiveEnvelope {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  logarithmicPrimitiveEnvelope 2 B 2 0 G lookup D C_init C_loop 1 1 N_ε 2 4 K

/-- Canonical `(B, N_ε, K)` universal execution envelope at `m = 2`, `R = 2`, `J = 0`,
`p = 1`, `r_step = 1`, `B_c = 2`, `B_M = 4`. -/
def canonicalSwapRefresh3UniversalEnvelope (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  logarithmicUniversalEnvelope 2 B 2 0 C_init C_loop 1 1 N_ε 2 4 K

/-- Canonical `(B, N_ε, K)` cardinality-polynomial execution envelope at `m = 2`, `R = 2`,
`J = 0`, `p = 1`, `r_step = 1`, `B_c = 2`, `B_M = 4`. -/
def canonicalSwapRefresh3PolyEnvelope (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  logarithmicExecutionPolyEnvelope 2 B 2 0 C_init C_loop 1 1 N_ε 2 4 K

/-- Canonical `(B, N_ε, K)` single-parameter asymptotic host-scale envelope at `m = 2`, `R = 2`,
`J = 0`, `p = 1`, `r_step = 1`, `B_c = 2`, `B_M = 4`. -/
def canonicalSwapRefresh3AsymptoticEnvelope (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  asymptoticLogHostScaleEnvelope 2 B 2 0 C_init C_loop 1 1 N_ε 2 4 K

/-- Canonical `(B, N_ε, K)` bivariate execution degree envelope at `m = 2`, `R = 2`, `J = 0`,
`p = 1`, `r_step = 1`, `B_c = 2`, `B_M = 4`. -/
def canonicalSwapRefresh3BivariateEnvelope (C_init C_loop B N_ε K : ℕ) : TotalExecutionLedger :=
  bivariateLogDegreeEnvelope 2 B 2 0 C_init C_loop 1 1 N_ε 2 4 K

theorem canonicalSwapRefresh3CountPrecision_mono {N₁ N₂ K₁ K₂ : ℕ}
    (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    canonicalSwapRefresh3CountPrecision N₁ K₁ ≤ canonicalSwapRefresh3CountPrecision N₂ K₂ :=
  registeredScanLogCountPrecision_mono le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalSwapRefresh3AngleBits_mono {N₁ N₂ K₁ K₂ : ℕ}
    (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    canonicalSwapRefresh3AngleBits N₁ K₁ ≤ canonicalSwapRefresh3AngleBits N₂ K₂ :=
  registeredScanLogAngleBits_mono le_rfl le_rfl hN le_rfl hK

theorem canonicalSwapRefresh3MixingSteps_mono {N₁ N₂ K₁ K₂ : ℕ}
    (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    canonicalSwapRefresh3MixingSteps N₁ K₁ ≤ canonicalSwapRefresh3MixingSteps N₂ K₂ :=
  positiveHeightMixingSchedule_mono le_rfl hN le_rfl hK

theorem canonicalSwapRefresh3LogHostScale_mono {B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    canonicalSwapRefresh3LogHostScale B₁ N₁ K₁ ≤
      canonicalSwapRefresh3LogHostScale B₂ N₂ K₂ :=
  logarithmicHostScalePoly_mono le_rfl hB le_rfl le_rfl le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalSwapRefresh3BivariateScale_mono {B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    canonicalSwapRefresh3BivariateScale B₁ N₁ K₁ ≤
      canonicalSwapRefresh3BivariateScale B₂ N₂ K₂ :=
  bivariateLogHostScaleBound_mono le_rfl hB le_rfl le_rfl le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalSwapRefresh3PolyEnvelope_mono
    {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    (canonicalSwapRefresh3PolyEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
      (canonicalSwapRefresh3PolyEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) :=
  logarithmicExecutionPolyEnvelope_mono le_rfl hB le_rfl le_rfl hCi hCl
    le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalSwapRefresh3AsymptoticEnvelope_mono
    {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    (canonicalSwapRefresh3AsymptoticEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
      (canonicalSwapRefresh3AsymptoticEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) :=
  asymptoticLogHostScaleEnvelope_mono le_rfl hB le_rfl le_rfl hCi hCl
    le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalSwapRefresh3BivariateEnvelope_mono
    {C_init₁ C_init₂ C_loop₁ C_loop₂ B₁ B₂ N₁ N₂ K₁ K₂ : ℕ}
    (hCi : C_init₁ ≤ C_init₂) (hCl : C_loop₁ ≤ C_loop₂)
    (hB : B₁ ≤ B₂) (hN : N₁ ≤ N₂) (hK : K₁ ≤ K₂) :
    (canonicalSwapRefresh3BivariateEnvelope C_init₁ C_loop₁ B₁ N₁ K₁).Le
      (canonicalSwapRefresh3BivariateEnvelope C_init₂ C_loop₂ B₂ N₂ K₂) :=
  bivariateLogDegreeEnvelope_mono le_rfl hB le_rfl le_rfl hCi hCl
    le_rfl le_rfl hN le_rfl le_rfl hK

theorem canonicalSwapRefresh3LogHostScale_le_bivariateScale (B N_ε K : ℕ) :
    canonicalSwapRefresh3LogHostScale B N_ε K ≤ canonicalSwapRefresh3BivariateScale B N_ε K :=
  logarithmicHostScalePoly_le_bivariateLogHostScaleBound 2 B 2 0 1 1 N_ε 2 4 K

/-- Five-level canonical `(B, N_ε, K)` envelope domination chain (unconditional in `p` since
`2 + 0 = 1 + 1` holds by `rfl`). -/
theorem canonicalSwapRefresh3_envelope_five_level_chain {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (C_init C_loop B N_ε K : ℕ) :
    let prim := canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K
    let univ := canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N_ε K
    let poly := canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K
    let asymp := canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N_ε K
    let bivar := canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    prim.Le poly ∧
    prim.Le asymp ∧
    prim.Le bivar :=
  logarithmic_envelope_five_level_chain (m := 2) (B := B) (R := 2) (J := 0) (p := 1)
    G lookup D C_init C_loop 1 N_ε 2 4 K rfl

/-- Six-Level Parameter-Eliminated `(B, N_ε, K)` Execution Ledger Hierarchy:
For any source `(G, lookup, D)` evaluated at the canonical 3-state parameter tuple
(`m = 2`, `R = 2`, `J = 0`, `p = 1`, `r_step = 1`, `B_c = 2`, `B_M = 4`) with `0 < B`,
automatically discharges `hcap : 2 + 0 = 1 + 1` by `rfl` and certifies the complete six-level
ledger hierarchy depending solely on `(B, N_ε, K)`. -/
theorem canonicalSwapRefresh3_six_level_parameter_eliminated_hierarchy
    {n κ B : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ)
    (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
    (D : GrandNumericalFields n κ)
    (hB : 0 < B)
    (C_init C_loop N_ε K : ℕ)
    {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
    {fbs : List (Option (Fin 2))} {ψ tr}
    (h₀ : FirstEvent
      (partialCleanupWordFromTables κ
        (synthImageTable G 2 2) (synthImageBlock G 2 2)
        (synthPreimageTable 2 2 0 lookup) (synthPreimageBlock 2 2 0 lookup)
        (synthProbTable D 2 B) (synthProbBlock D 2 B)
        (synthRatioTable D 2 B) (synthRatioBlock D 2 B)
        (canonicalSwapRefresh3CountPrecision N_ε K) hB (rfl : 2 + 0 = 1 + 1)
        (canonicalSwapRefresh3AngleBits N_ε K) (pos_canonicalSwapRefresh3AngleBits N_ε K)
        (matches_synthImageTable G 2 2)
        (matches_synthPreimageTable 2 2 0 lookup)
        (matches_synthProbTable D 2 B)
        (matches_synthRatioTable D 2 B))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock 2 2 0 lookup) (synthProbBlock D 2 B)
            (synthRatioBlock D 2 B)
            (canonicalSwapRefresh3CountPrecision N_ε K) hB (rfl : 2 + 0 = 1 + 1))
          (canonicalSwapRefresh3AngleBits N_ε K)
          (pos_canonicalSwapRefresh3AngleBits N_ε K) (rfl : 2 + 0 = 1 + 1)
          (synthPreimageBlock 2 2 0 lookup).nodes
          (GrandDAGScan.block (synthImageBlock G 2 2) (synthPreimageBlock 2 2 0 lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock 2 2 0 lookup) (synthProbBlock D 2 B)
            (synthRatioBlock D 2 B)
            (canonicalSwapRefresh3CountPrecision N_ε K) hB (rfl : 2 + 0 = 1 + 1))
          (canonicalSwapRefresh3AngleBits N_ε K)
          (pos_canonicalSwapRefresh3AngleBits N_ε K) (rfl : 2 + 0 = 1 + 1)
          (synthPreimageBlock 2 2 0 lookup).nodes
          (GrandDAGScan.block (synthImageBlock G 2 2) (synthPreimageBlock 2 2 0 lookup)).nodes))
      [.repeat (canonicalSwapRefresh3MixingSteps N_ε K)] k₀ ev₀ st₀)
    (htr : ExternalTranscript
      (partialCleanupWordFromTables κ
        (synthImageTable G 2 2) (synthImageBlock G 2 2)
        (synthPreimageTable 2 2 0 lookup) (synthPreimageBlock 2 2 0 lookup)
        (synthProbTable D 2 B) (synthProbBlock D 2 B)
        (synthRatioTable D 2 B) (synthRatioBlock D 2 B)
        (canonicalSwapRefresh3CountPrecision N_ε K) hB (rfl : 2 + 0 = 1 + 1)
        (canonicalSwapRefresh3AngleBits N_ε K) (pos_canonicalSwapRefresh3AngleBits N_ε K)
        (matches_synthImageTable G 2 2)
        (matches_synthPreimageTable 2 2 0 lookup)
        (matches_synthProbTable D 2 B)
        (matches_synthRatioTable D 2 B))
      (GrandObserved.seedWires
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock 2 2 0 lookup) (synthProbBlock D 2 B)
            (synthRatioBlock D 2 B)
            (canonicalSwapRefresh3CountPrecision N_ε K) hB (rfl : 2 + 0 = 1 + 1))
          (canonicalSwapRefresh3AngleBits N_ε K)
          (pos_canonicalSwapRefresh3AngleBits N_ε K) (rfl : 2 + 0 = 1 + 1)
          (synthPreimageBlock 2 2 0 lookup).nodes
          (GrandDAGScan.block (synthImageBlock G 2 2) (synthPreimageBlock 2 2 0 lookup)).nodes))
      (GrandReturned.swapWord
        (RegisteredScanCleanupLayout.wires
          (RegisteredScanSourceBank.leafArray κ
            (synthPreimageBlock 2 2 0 lookup) (synthProbBlock D 2 B)
            (synthRatioBlock D 2 B)
            (canonicalSwapRefresh3CountPrecision N_ε K) hB (rfl : 2 + 0 = 1 + 1))
          (canonicalSwapRefresh3AngleBits N_ε K)
          (pos_canonicalSwapRefresh3AngleBits N_ε K) (rfl : 2 + 0 = 1 + 1)
          (synthPreimageBlock 2 2 0 lookup).nodes
          (GrandDAGScan.block (synthImageBlock G 2 2) (synthPreimageBlock 2 2 0 lookup)).nodes))
      ev₀ st₀ fbs totalSteps evFinal stFinal)
    (htrace : tr ∈ observedTraces 1
      (repeatedProgramFromTables κ
        (synthImageTable G 2 2) (synthImageBlock G 2 2)
        (synthPreimageTable 2 2 0 lookup) (synthPreimageBlock 2 2 0 lookup)
        (synthProbTable D 2 B) (synthProbBlock D 2 B)
        (synthRatioTable D 2 B) (synthRatioBlock D 2 B)
        (canonicalSwapRefresh3CountPrecision N_ε K) hB (rfl : 2 + 0 = 1 + 1)
        (canonicalSwapRefresh3AngleBits N_ε K) (pos_canonicalSwapRefresh3AngleBits N_ε K)
        (matches_synthImageTable G 2 2)
        (matches_synthPreimageTable 2 2 0 lookup)
        (matches_synthProbTable D 2 B)
        (matches_synthRatioTable D 2 B)
        (canonicalSwapRefresh3MixingSteps N_ε K)) ψ) :
    let actual := actualExecutionLedger κ
      (synthImageTable G 2 2) (synthImageBlock G 2 2)
      (synthPreimageTable 2 2 0 lookup) (synthPreimageBlock 2 2 0 lookup)
      (synthProbTable D 2 B) (synthProbBlock D 2 B)
      (synthRatioTable D 2 B) (synthRatioBlock D 2 B)
      (canonicalSwapRefresh3CountPrecision N_ε K) hB (rfl : 2 + 0 = 1 + 1)
      (canonicalSwapRefresh3AngleBits N_ε K) (pos_canonicalSwapRefresh3AngleBits N_ε K)
      (matches_synthImageTable G 2 2)
      (matches_synthPreimageTable 2 2 0 lookup)
      (matches_synthProbTable D 2 B)
      (matches_synthRatioTable D 2 B)
      C_init C_loop (canonicalSwapRefresh3MixingSteps N_ε K) k₀ totalSteps tr
    let prim := canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K
    let univ := canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N_ε K
    let poly := canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K
    let asymp := canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N_ε K
    let bivar := canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K
    actual.Le prim ∧
    prim.Le univ ∧
    univ.Le poly ∧
    poly.Le asymp ∧
    asymp.Le bivar ∧
    actual.Le poly ∧
    actual.Le asymp ∧
    actual.Le bivar :=
  logarithmic_six_level_ledger_hierarchy G lookup D hB (rfl : 2 + 0 = 1 + 1)
    C_init C_loop 1 N_ε 2 4 K h₀ htr htrace

/-! ## Part 3: Parameter-Eliminated Canonical G2 Endpoints & Master Synthesis -/

theorem coalescing_full_cap_eq {m : ℕ} (hm : 0 < m) : m + m = (2 * m - 1) + 1 := by
  omega

/-- Parameter-eliminated six-level complete G2 endpoint for `uniformCoalescingSource n`:
fixes `B = m + 1`, `R = m`, `J = m`, `p = 2 * m - 1`, `r_step = 1`, `N_ε = 1`,
`B_c = m`, and `B_M = 2 * m`, requiring **only** `0 < m` and `n + 1 ≤ 2 ^ m` and
automatically discharging `n + 1 < 2 ^ (m + 1)`, `0 < m + 1`, `m + m = (2 * m - 1) + 1`,
and `((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m`. -/
theorem uniformCoalescingSource_parameter_eliminated_six_level_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {n m : ℕ} (hm : 0 < m) (hN : n + 1 ≤ 2 ^ m) (K : ℕ)
        (ρ : Operator (n + 1)) (_hρ : IsDensityOperator ρ),
        let G := uniformCoalescingGrandRep n
        let π := uniformCoalescingLaw n
        let P := coalescingWeightedSlots n m hN
        let D := uniformCoalescingFields n
        let p := 2 * m - 1
        let hB : 0 < m + 1 := Nat.succ_pos m
        let hcap : m + m = p + 1 := coalescing_full_cap_eq hm
        let j := positiveHeightMixingSchedule 1 1 m K
        let k := registeredScanLogCountPrecision p 1 1 m (2 * m) K
        let b := registeredScanLogAngleBits p 1 1 m K
        let hb := pos_registeredScanLogAngleBits p 1 1 m K
        let ε := (1 / 2 : ℝ) ^ K
        let imageT := synthImageTable G m m
        let image := synthImageBlock G m m
        let preT := synthPreimageTable m m m P.lookup
        let pre := synthPreimageBlock m m m P.lookup
        let probT := synthProbTable D m (m + 1)
        let prob := synthProbBlock D m (m + 1)
        let ratioT := synthRatioTable D m (m + 1)
        let ratio := synthRatioBlock D m (m + 1)
        let himage := matches_synthImageTable G m m
        let hpre := matches_synthPreimageTable m m m P.lookup
        let hprob := matches_synthProbTable D m (m + 1)
        let hratio := matches_synthRatioTable D m (m + 1)
        let g := RegisteredScanSourceBank.leafArray (n + 1) pre prob ratio k hB hcap
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables (n + 1) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := RegisteredScan.repeatedProgramFromTables
          (n + 1) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := RegisteredScan.repeatedChannelFromTables
          (n + 1) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let I := RegisteredScanObserved.inputFrame g image pre b hb (n + 1)
        let Y := ch.map (I * ρ * I.conjTranspose)
        let U_log := logarithmicHostScalePoly m (m + 1) m m p 1 1 m (2 * m) K
        let U_bivar := bivariateLogHostScaleBound m (m + 1) m m p 1 1 m (2 * m) K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let prim_log := logarithmicPrimitiveEnvelope m (m + 1) m m G P.lookup D C_init C_loop p 1 1 m (2 * m) K
        let univ_log := logarithmicUniversalEnvelope m (m + 1) m m C_init C_loop p 1 1 m (2 * m) K
        let env_log := logarithmicExecutionPolyEnvelope m (m + 1) m m C_init C_loop p 1 1 m (2 * m) K
        let asymp_log := asymptoticLogHostScaleEnvelope m (m + 1) m m C_init C_loop p 1 1 m (2 * m) K
        let bivar_log := bivariateLogDegreeEnvelope m (m + 1) m m C_init C_loop p 1 1 m (2 * m) K
        (j = m + 2 * (K + 1) ∧
          U_log ≤ U_bivar ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          c_roll.workSteps ≤ 20000 * U_bivar ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_bivar ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_bivar ^ 8 ∧
          L ≤ bivar_log.layoutWidth ∧
          W'.length ≤ bivar_log.wordGates) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          let actual := actualExecutionLedger (n + 1) imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
          actual.Le prim_log ∧
          prim_log.Le univ_log ∧
          univ_log.Le env_log ∧
          env_log.Le asymp_log ∧
          asymp_log.Le bivar_log ∧
          actual.Le env_log ∧
          actual.Le asymp_log ∧
          actual.Le bivar_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            bivar_log.initialEmitTM0Steps bivar_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop bivar_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ bivar_log.quantumGates ∧
            tr.measurements ≤ bivar_log.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hDom⟩ :=
    logarithmic_degree_dominance_total_execution_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro n m hm hN K ρ hρ
  dsimp only
  have hpow_pos : 0 < 2 ^ m := by positivity
  have hB_lt : n + 1 < 2 ^ (m + 1) := by
    rw [pow_succ]
    omega
  have hcB : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast hN
  have hlt := uniformCoalescingFields_lt_two_pow n hB_lt
  have hden := uniformCoalescingFields_den_pos n
  have hexact := uniformCoalescingFields_exact_zero_error n
  have hC : ∀ x a : Fin (n + 1),
      (uniformCoalescingLaw n).prob x / (uniformCoalescingLaw n).prob a ≤ 1 := by
    intro x a
    have hpos : (uniformCoalescingLaw n).prob a ≠ 0 :=
      ne_of_gt ((uniformCoalescingLaw n).positive a)
    have hprob : (uniformCoalescingLaw n).prob x = (uniformCoalescingLaw n).prob a := rfl
    rw [hprob, div_self hpos]
  have hmass : ∀ x : Fin (n + 1), 1 ≤ ((n + 1 : ℕ) : ℝ) * (uniformCoalescingLaw n).prob x := by
    intro x
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    change 1 ≤ ((n + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))
    rw [mul_one_div_cancel hn]
  have hInst := hDom
    (uniformCoalescingGrandRep n) (uniformCoalescingLaw n)
    (coalescingWeightedSlots n m hN) (uniformCoalescingFields n)
    hN hN hlt.1 hlt.2 (Nat.succ_pos m) (coalescing_full_cap_eq hm)
    hden.1 hden.2 1 0 0 (by norm_num) le_rfl le_rfl hC hexact.1 hexact.2
    1 1 m (2 * m) K le_rfl 1 ((n + 1 : ℕ) : ℝ)
    (by norm_num) le_rfl (by norm_num) (by positivity) hcB hmass
    (fun x y _ => uniformCoalescingSource_survival_one_le n x y)
    (by positivity) (by positivity) ρ hρ
  dsimp only at hInst
  obtain ⟨⟨hj_eq, _⟩,
    ⟨_, _, hU_bivar, _, hwork_l, htraff_l, hpeak_l,
      hwork_b, htraff_b, hpeak_b, _, _, _, _, hL_b, hW_b, _⟩,
    _, hTrans, hConv⟩ := hInst
  refine ⟨⟨by omega, hU_bivar, hwork_l, htraff_l, hpeak_l, hwork_b, htraff_b, hpeak_b, hL_b, hW_b⟩,
    fun k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace => ?_,
    hConv⟩
  obtain ⟨h12, h23, h34, h45, h56, h14, h15, h16, hRunInit, hRunML, hTrB, _, _, hUnf, _⟩ :=
    hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
  exact ⟨h12, h23, h34, h45, h56, h14, h15, h16, hRunInit, hRunML, hTrB, hUnf⟩

theorem swapRefresh3_B_pos {num den B : ℕ} (hnum : 0 < num) (hle : num ≤ den)
    (hB_lt : 3 * den < 2 ^ B) : 0 < B := by
  by_contra h0
  have hB0 : B = 0 := by omega
  subst hB0
  omega

theorem swapRefresh3_m_le {m : ℕ} (hm : m = 2) : 3 ≤ 2 ^ m := by
  subst hm; decide

theorem swapRefresh3_R_le {R : ℕ} (hR : R = 3) : 3 + 3 ≤ 2 ^ R := by
  subst hR; decide

theorem swapRefresh3_J_le {J : ℕ} (hJ : J = 2) : 3 ≤ 2 ^ J := by
  subst hJ; decide

theorem swapRefresh3_cap_eq {R J p : ℕ} (hR : R = 3) (hJ : J = 2) (hp : p = 4) :
    R + J = p + 1 := by
  omega

/-- Parameter-eliminated six-level complete G2 endpoint for `swapRefreshSource3 num den hnum hle`:
fixes `m = 2`, `R = 3`, `J = 2`, `p = 4`, `r_step = 1`, `N_ε = den`, `B_c = 2`, and `B_M = 4`,
requiring **only** `0 < num`, `num ≤ den`, and `3 * den < 2 ^ B` (with `m = 2`, `R = 3`,
`J = 2`, `p = 4`) and automatically discharging `0 < B`, `3 ≤ 2 ^ m`, `6 ≤ 2 ^ R`, `3 ≤ 2 ^ J`,
and `R + J = p + 1`. -/
theorem swapRefreshSource3_parameter_eliminated_six_level_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {m B R J p num den : ℕ} (_hm : m = 2) (hR : R = 3) (hJ2 : J = 2) (hp : p = 4)
        (hnum : 0 < num) (hle : num ≤ den)
        (hB_lt : 3 * den < 2 ^ B) (K : ℕ)
        (ρ : Operator 3) (_hρ : IsDensityOperator ρ),
        let hJ : 3 ≤ 2 ^ J := swapRefresh3_J_le hJ2
        let hB : 0 < B := swapRefresh3_B_pos hnum hle hB_lt
        let hcap : R + J = p + 1 := swapRefresh3_cap_eq hR hJ2 hp
        let G := swapRefreshGrandRep3 num den hnum hle
        let π := swapRefreshLaw3 num den hnum hle
        let P := swapRefreshWeightedSlots3 num den hnum hle hJ
        let D := swapRefreshFields3 num den
        let j := positiveHeightMixingSchedule 1 den 2 K
        let k := registeredScanLogCountPrecision p 1 den 2 4 K
        let b := registeredScanLogAngleBits p 1 den 2 K
        let hb := pos_registeredScanLogAngleBits p 1 den 2 K
        let ε := (1 / 2 : ℝ) ^ K
        let imageT := synthImageTable G m R
        let image := synthImageBlock G m R
        let preT := synthPreimageTable m R J P.lookup
        let pre := synthPreimageBlock m R J P.lookup
        let probT := synthProbTable D R B
        let prob := synthProbBlock D R B
        let ratioT := synthRatioTable D m B
        let ratio := synthRatioBlock D m B
        let himage := matches_synthImageTable G m R
        let hpre := matches_synthPreimageTable m R J P.lookup
        let hprob := matches_synthProbTable D R B
        let hratio := matches_synthRatioTable D m B
        let g := RegisteredScanSourceBank.leafArray (3 + 3) pre prob ratio k hB hcap
        let L := RegisteredScanCleanupLayout.Width g b hb pre.nodes (GrandDAGScan.block image pre).nodes
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables (3 + 3) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := RegisteredScan.repeatedProgramFromTables
          (3 + 3) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let ch := RegisteredScan.repeatedChannelFromTables
          (3 + 3) imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let I := RegisteredScanObserved.inputFrame g image pre b hb 3
        let Y := ch.map (I * ρ * I.conjTranspose)
        let U_log := logarithmicHostScalePoly m B R J p 1 den 2 4 K
        let U_bivar := bivariateLogHostScaleBound m B R J p 1 den 2 4 K
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let prim_log := logarithmicPrimitiveEnvelope m B R J G P.lookup D C_init C_loop p 1 den 2 4 K
        let univ_log := logarithmicUniversalEnvelope m B R J C_init C_loop p 1 den 2 4 K
        let env_log := logarithmicExecutionPolyEnvelope m B R J C_init C_loop p 1 den 2 4 K
        let asymp_log := asymptoticLogHostScaleEnvelope m B R J C_init C_loop p 1 den 2 4 K
        let bivar_log := bivariateLogDegreeEnvelope m B R J C_init C_loop p 1 den 2 4 K
        (j = den * (2 + 2 * (K + 1)) ∧
          U_log ≤ U_bivar ∧
          c_roll.workSteps ≤ 20000 * U_log ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_log ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_log ^ 8 ∧
          c_roll.workSteps ≤ 20000 * U_bivar ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_bivar ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_bivar ^ 8 ∧
          L ≤ bivar_log.layoutWidth ∧
          W'.length ≤ bivar_log.wordGates) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          let actual := actualExecutionLedger (3 + 3) imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr
          actual.Le prim_log ∧
          prim_log.Le univ_log ∧
          univ_log.Le env_log ∧
          env_log.Le asymp_log ∧
          asymp_log.Le bivar_log ∧
          actual.Le env_log ∧
          actual.Le asymp_log ∧
          actual.Le bivar_log ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            bivar_log.initialEmitTM0Steps bivar_log.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * bivar_log.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop bivar_log.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ bivar_log.quantumGates ∧
            tr.measurements ≤ bivar_log.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hDom⟩ :=
    logarithmic_degree_dominance_total_execution_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p num den hm hR hJ2 hp hnum hle hB_lt K ρ hρ
  dsimp only
  have hlt := swapRefreshFields3_lt_two_pow num den hnum hle hB_lt
  have hden := swapRefreshFields3_den_pos num den hnum hle
  have hexact := swapRefreshFields3_exact_zero_error num den hnum hle
  have hden_pos : 0 < den := lt_of_lt_of_le hnum hle
  have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
  have hN_ε : (1 : ℝ) ≤ (den : ℝ) * ((num : ℝ) / (den : ℝ)) := by
    rw [mul_div_cancel₀ _ hdenR]
    exact_mod_cast hnum
  have hC : ∀ x a : Fin 3,
      (swapRefreshLaw3 num den hnum hle).prob x /
        (swapRefreshLaw3 num den hnum hle).prob a ≤ 1 := by
    intro x a
    norm_num [swapRefreshLaw3, refreshLaw, twoWayLaw, swapLaw3]
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * (swapRefreshLaw3 num den hnum hle).prob x := by
    intro x
    norm_num [swapRefreshLaw3, refreshLaw, twoWayLaw, swapLaw3]
  have hInst := hDom
    (swapRefreshGrandRep3 num den hnum hle)
    (swapRefreshLaw3 num den hnum hle)
    (swapRefreshWeightedSlots3 num den hnum hle (swapRefresh3_J_le hJ2))
    (swapRefreshFields3 num den)
    (swapRefresh3_m_le hm) (swapRefresh3_R_le hR)
    hlt.1 hlt.2 (swapRefresh3_B_pos hnum hle hB_lt) (swapRefresh3_cap_eq hR hJ2 hp)
    hden.1 hden.2 1 0 0 (by norm_num) le_rfl le_rfl hC hexact.1 hexact.2
    1 den 2 4 K le_rfl
    ((num : ℝ) / (den : ℝ)) 3
    (rat_div_nonneg num den) (rat_div_le_one num den hle)
    hN_ε (by norm_num) (by norm_num) hmass
    (fun x y _ => swapRefreshSource3_survival_one_le num den hnum hle x y)
    (by positivity) (by positivity) ρ hρ
  dsimp only at hInst
  obtain ⟨⟨hj_eq, _⟩,
    ⟨_, _, hU_bivar, _, hwork_l, htraff_l, hpeak_l,
      hwork_b, htraff_b, hpeak_b, _, _, _, _, hL_b, hW_b, _⟩,
    _, hTrans, hConv⟩ := hInst
  refine ⟨⟨by omega, hU_bivar, hwork_l, htraff_l, hpeak_l, hwork_b, htraff_b, hpeak_b, hL_b, hW_b⟩,
    fun k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace => ?_,
    hConv⟩
  obtain ⟨h12, h23, h34, h45, h56, h14, h15, h16, hRunInit, hRunML, hTrB, _, _, hUnf, _⟩ :=
    hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
  exact ⟨h12, h23, h34, h45, h56, h14, h15, h16, hRunInit, hRunML, hTrB, hUnf⟩

/-- Parameter-eliminated canonical master synthesis theorem uniting:
1. The `H = 0` singleton gate bound `(universalSingletonWord (identityGrandRep n) (identityWeightedSlots n 1) e).length ≤ cardinalitySingletonGatePoly m` and the 5-level canonical `(B, N_ε, K)` envelope chain on `swapSource3` (`swapGrandRep`, `(swapWeightedSlots3 1).lookup`, `swapNumericalFields3`),
2. The parameter-eliminated `(m, K)` six-level execution hierarchy `canonicalCoalescing_six_level_parameter_eliminated_hierarchy` (`0 < m`) and `(B, N_ε, K)` six-level execution hierarchy `canonicalSwapRefresh3_six_level_parameter_eliminated_hierarchy` (`0 < B`), and
3. The parameter-eliminated six-level complete G2 convergence endpoints for `uniformCoalescingSource n` (depending solely on `(n, m, K)` with `0 < m` and `n + 1 ≤ 2 ^ m`) and `swapRefreshSource3 num den hnum hle` (depending solely on `(num, den, B, K)` with `0 < num ≤ den` and `3 * den < 2 ^ B`). -/
theorem grandDAG_canonical_parameter_elimination_master_synthesis :
    -- (I) H = 0 singleton gate bound on identitySource & 5-level canonical envelope chain on swapSource3
    ((∀ (n m L : ℕ)
        (e : GrandDAGWord.Wires m 0 0
          (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup).nodes
          (GrandDAGScan.block (synthImageBlock (identityGrandRep n) m 0)
            (synthPreimageBlock m 0 0 (identityWeightedSlots n 1).lookup)).nodes ↪ Fin L),
        (universalSingletonWord (identityGrandRep n) (identityWeightedSlots n 1) e).length ≤
          cardinalitySingletonGatePoly m) ∧
      (∀ (C_init C_loop B N_ε K : ℕ),
        let prim := canonicalSwapRefresh3PrimitiveEnvelope
          swapGrandRep (swapWeightedSlots3 (2 ^ 0)).lookup swapNumericalFields3
          C_init C_loop B N_ε K
        let univ := canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N_ε K
        let poly := canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K
        let asymp := canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N_ε K
        let bivar := canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K
        prim.Le univ ∧ univ.Le poly ∧ poly.Le asymp ∧ asymp.Le bivar ∧ prim.Le bivar)) ∧
    -- (II) Parameter-eliminated (m, K) & (B, N_ε, K) 5-level envelope chains and host-scale bounds
    ((∀ {n κ m : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
        (D : GrandNumericalFields n κ)
        (_hm : 0 < m) (C_init C_loop K : ℕ),
        canonicalCoalescingLogHostScale m K ≤ canonicalCoalescingBivariateScale m K ∧
        (canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K).Le
          (canonicalCoalescingUniversalEnvelope C_init C_loop m K) ∧
        (canonicalCoalescingUniversalEnvelope C_init C_loop m K).Le
          (canonicalCoalescingPolyEnvelope C_init C_loop m K) ∧
        (canonicalCoalescingPolyEnvelope C_init C_loop m K).Le
          (canonicalCoalescingAsymptoticEnvelope C_init C_loop m K) ∧
        (canonicalCoalescingAsymptoticEnvelope C_init C_loop m K).Le
          (canonicalCoalescingBivariateEnvelope C_init C_loop m K) ∧
        (canonicalCoalescingPrimitiveEnvelope G lookup D C_init C_loop m K).Le
          (canonicalCoalescingBivariateEnvelope C_init C_loop m K)) ∧
      (∀ {n κ : ℕ} {S : CouplingSource (Fin n)}
        (G : GrandRepresentation S κ)
        (lookup : Fin n → Fin κ → Fin (2 ^ 0) → Option (Fin n))
        (D : GrandNumericalFields n κ)
        (C_init C_loop B N_ε K : ℕ),
        canonicalSwapRefresh3LogHostScale B N_ε K ≤ canonicalSwapRefresh3BivariateScale B N_ε K ∧
        (canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K).Le
          (canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N_ε K) ∧
        (canonicalSwapRefresh3UniversalEnvelope C_init C_loop B N_ε K).Le
          (canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K) ∧
        (canonicalSwapRefresh3PolyEnvelope C_init C_loop B N_ε K).Le
          (canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N_ε K) ∧
        (canonicalSwapRefresh3AsymptoticEnvelope C_init C_loop B N_ε K).Le
          (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K) ∧
        (canonicalSwapRefresh3PrimitiveEnvelope G lookup D C_init C_loop B N_ε K).Le
          (canonicalSwapRefresh3BivariateEnvelope C_init C_loop B N_ε K))) := by
  refine ⟨⟨fun n m L e => universalSingletonWord_length_le (identityGrandRep n) (identityWeightedSlots n 1) e,
      fun C_init C_loop B N_ε K => ?_⟩,
    ⟨fun G lookup D hm C_init C_loop K => ?_,
      fun G lookup D C_init C_loop B N_ε K => ?_⟩⟩
  · have h := canonicalSwapRefresh3_envelope_five_level_chain
      swapGrandRep (swapWeightedSlots3 (2 ^ 0)).lookup swapNumericalFields3
      C_init C_loop B N_ε K
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩
  · have h := canonicalCoalescing_envelope_five_level_chain G lookup D hm C_init C_loop K
    exact ⟨canonicalCoalescingLogHostScale_le_bivariateScale _ K,
      h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩
  · have h := canonicalSwapRefresh3_envelope_five_level_chain G lookup D C_init C_loop B N_ε K
    exact ⟨canonicalSwapRefresh3LogHostScale_le_bivariateScale B N_ε K,
      h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCanonicalParameterElimination

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCanonicalParameterElimination
  (canonicalCoalescingCountPrecision
   canonicalCoalescingAngleBits
   pos_canonicalCoalescingAngleBits
   canonicalCoalescingMixingSteps
   canonicalCoalescingLogHostScale
   canonicalCoalescingBivariateScale
   canonicalCoalescingPrimitiveEnvelope
   canonicalCoalescingUniversalEnvelope
   canonicalCoalescingPolyEnvelope
   canonicalCoalescingAsymptoticEnvelope
   canonicalCoalescingBivariateEnvelope
   canonicalCoalescingCountPrecision_mono
   canonicalCoalescingAngleBits_mono
   canonicalCoalescingMixingSteps_mono
   canonicalCoalescingLogHostScale_mono
   canonicalCoalescingBivariateScale_mono
   canonicalCoalescingPolyEnvelope_mono
   canonicalCoalescingAsymptoticEnvelope_mono
   canonicalCoalescingBivariateEnvelope_mono
   canonicalCoalescingLogHostScale_le_bivariateScale
   canonicalCoalescing_envelope_five_level_chain
   coalescing_cap_eq
   canonicalCoalescing_six_level_parameter_eliminated_hierarchy
   canonicalSwapRefresh3CountPrecision
   canonicalSwapRefresh3AngleBits
   pos_canonicalSwapRefresh3AngleBits
   canonicalSwapRefresh3MixingSteps
   canonicalSwapRefresh3LogHostScale
   canonicalSwapRefresh3BivariateScale
   canonicalSwapRefresh3PrimitiveEnvelope
   canonicalSwapRefresh3UniversalEnvelope
   canonicalSwapRefresh3PolyEnvelope
   canonicalSwapRefresh3AsymptoticEnvelope
   canonicalSwapRefresh3BivariateEnvelope
   canonicalSwapRefresh3CountPrecision_mono
   canonicalSwapRefresh3AngleBits_mono
   canonicalSwapRefresh3MixingSteps_mono
   canonicalSwapRefresh3LogHostScale_mono
   canonicalSwapRefresh3BivariateScale_mono
   canonicalSwapRefresh3PolyEnvelope_mono
   canonicalSwapRefresh3AsymptoticEnvelope_mono
   canonicalSwapRefresh3BivariateEnvelope_mono
   canonicalSwapRefresh3LogHostScale_le_bivariateScale
   canonicalSwapRefresh3_envelope_five_level_chain
   canonicalSwapRefresh3_six_level_parameter_eliminated_hierarchy
   coalescing_full_cap_eq
   uniformCoalescingSource_parameter_eliminated_six_level_endpoint
   swapRefresh3_B_pos
   swapRefresh3_m_le
   swapRefresh3_R_le
   swapRefresh3_J_le
   swapRefresh3_cap_eq
   swapRefreshSource3_parameter_eliminated_six_level_endpoint
   grandDAG_canonical_parameter_elimination_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCanonicalParameterElimination
  (canonicalCoalescingCountPrecision
   canonicalCoalescingAngleBits
   pos_canonicalCoalescingAngleBits
   canonicalCoalescingMixingSteps
   canonicalCoalescingLogHostScale
   canonicalCoalescingBivariateScale
   canonicalCoalescingPrimitiveEnvelope
   canonicalCoalescingUniversalEnvelope
   canonicalCoalescingPolyEnvelope
   canonicalCoalescingAsymptoticEnvelope
   canonicalCoalescingBivariateEnvelope
   canonicalCoalescingCountPrecision_mono
   canonicalCoalescingAngleBits_mono
   canonicalCoalescingMixingSteps_mono
   canonicalCoalescingLogHostScale_mono
   canonicalCoalescingBivariateScale_mono
   canonicalCoalescingPolyEnvelope_mono
   canonicalCoalescingAsymptoticEnvelope_mono
   canonicalCoalescingBivariateEnvelope_mono
   canonicalCoalescingLogHostScale_le_bivariateScale
   canonicalCoalescing_envelope_five_level_chain
   coalescing_cap_eq
   canonicalCoalescing_six_level_parameter_eliminated_hierarchy
   canonicalSwapRefresh3CountPrecision
   canonicalSwapRefresh3AngleBits
   pos_canonicalSwapRefresh3AngleBits
   canonicalSwapRefresh3MixingSteps
   canonicalSwapRefresh3LogHostScale
   canonicalSwapRefresh3BivariateScale
   canonicalSwapRefresh3PrimitiveEnvelope
   canonicalSwapRefresh3UniversalEnvelope
   canonicalSwapRefresh3PolyEnvelope
   canonicalSwapRefresh3AsymptoticEnvelope
   canonicalSwapRefresh3BivariateEnvelope
   canonicalSwapRefresh3CountPrecision_mono
   canonicalSwapRefresh3AngleBits_mono
   canonicalSwapRefresh3MixingSteps_mono
   canonicalSwapRefresh3LogHostScale_mono
   canonicalSwapRefresh3BivariateScale_mono
   canonicalSwapRefresh3PolyEnvelope_mono
   canonicalSwapRefresh3AsymptoticEnvelope_mono
   canonicalSwapRefresh3BivariateEnvelope_mono
   canonicalSwapRefresh3LogHostScale_le_bivariateScale
   canonicalSwapRefresh3_envelope_five_level_chain
   canonicalSwapRefresh3_six_level_parameter_eliminated_hierarchy
   coalescing_full_cap_eq
   uniformCoalescingSource_parameter_eliminated_six_level_endpoint
   swapRefresh3_B_pos
   swapRefresh3_m_le
   swapRefresh3_R_le
   swapRefresh3_J_le
   swapRefresh3_cap_eq
   swapRefreshSource3_parameter_eliminated_six_level_endpoint
   grandDAG_canonical_parameter_elimination_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.GrandDAGCanonicalParameterElimination
  (canonicalCoalescingCountPrecision
   canonicalCoalescingAngleBits
   pos_canonicalCoalescingAngleBits
   canonicalCoalescingMixingSteps
   canonicalCoalescingLogHostScale
   canonicalCoalescingBivariateScale
   canonicalCoalescingPrimitiveEnvelope
   canonicalCoalescingUniversalEnvelope
   canonicalCoalescingPolyEnvelope
   canonicalCoalescingAsymptoticEnvelope
   canonicalCoalescingBivariateEnvelope
   canonicalCoalescingCountPrecision_mono
   canonicalCoalescingAngleBits_mono
   canonicalCoalescingMixingSteps_mono
   canonicalCoalescingLogHostScale_mono
   canonicalCoalescingBivariateScale_mono
   canonicalCoalescingPolyEnvelope_mono
   canonicalCoalescingAsymptoticEnvelope_mono
   canonicalCoalescingBivariateEnvelope_mono
   canonicalCoalescingLogHostScale_le_bivariateScale
   canonicalCoalescing_envelope_five_level_chain
   coalescing_cap_eq
   canonicalCoalescing_six_level_parameter_eliminated_hierarchy
   canonicalSwapRefresh3CountPrecision
   canonicalSwapRefresh3AngleBits
   pos_canonicalSwapRefresh3AngleBits
   canonicalSwapRefresh3MixingSteps
   canonicalSwapRefresh3LogHostScale
   canonicalSwapRefresh3BivariateScale
   canonicalSwapRefresh3PrimitiveEnvelope
   canonicalSwapRefresh3UniversalEnvelope
   canonicalSwapRefresh3PolyEnvelope
   canonicalSwapRefresh3AsymptoticEnvelope
   canonicalSwapRefresh3BivariateEnvelope
   canonicalSwapRefresh3CountPrecision_mono
   canonicalSwapRefresh3AngleBits_mono
   canonicalSwapRefresh3MixingSteps_mono
   canonicalSwapRefresh3LogHostScale_mono
   canonicalSwapRefresh3BivariateScale_mono
   canonicalSwapRefresh3PolyEnvelope_mono
   canonicalSwapRefresh3AsymptoticEnvelope_mono
   canonicalSwapRefresh3BivariateEnvelope_mono
   canonicalSwapRefresh3LogHostScale_le_bivariateScale
   canonicalSwapRefresh3_envelope_five_level_chain
   canonicalSwapRefresh3_six_level_parameter_eliminated_hierarchy
   coalescing_full_cap_eq
   uniformCoalescingSource_parameter_eliminated_six_level_endpoint
   swapRefresh3_B_pos
   swapRefresh3_m_le
   swapRefresh3_R_le
   swapRefresh3_J_le
   swapRefresh3_cap_eq
   swapRefreshSource3_parameter_eliminated_six_level_endpoint
   grandDAG_canonical_parameter_elimination_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
