import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCardinalityPolynomialSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrecisionToComplexityEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCompleteG2GrandEndpoint
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralLazyAndRefreshCouplingBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedHermitianSpectrum
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb.CertifiedStage.CertifiedHermitianSpectrum
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-!
# Canonical Source Synthesis: Two-Way Mixture Grand Representations, Exact Numerical Fields, and Complete G2 Instantiations

This module bridges the concrete coupling families from the mathematical characterization track
(`twoWaySource`, `identitySource`, `lazySource`, `coalescingSource`, `refreshSource`,
`swapSource3`) to the universal `ofBlock`-free `TableBlock` compiler, cardinality-polynomial
complexity envelopes (`GrandDAGCardinalityPolynomialSynthesis`), and complete G2 precision
endpoints (`RegisteredScanCompleteG2GrandEndpoint`):

1. **Part 1 — General Two-Way Mixture Grand Representation & Slot Lifting**
   (`twoWayGrandRep`, `twoWayWeightedSlots`, `identityWeightedSlots`, `coalescingGrandSlots`,
   `lazyGrandRep`, `lazyWeightedSlots`, `refreshGrandRep`, `refreshWeightedSlots`):
   - Lifts any two grand representations `G₀ : GrandRepresentation S₀ κ₀` and
     `G₁ : GrandRepresentation S₁ κ₁` to `twoWayGrandRep G₀ G₁ α hα0 hα1` with `κ₀ + κ₁` seeds,
     and lifts their weighted slot tables `P₀, P₁` to `twoWayWeightedSlots P₀ P₁ α hα0 hα1`.
   - Specializes to `lazyGrandRep` / `lazyWeightedSlots` (for `lazySource`) and
     `refreshGrandRep` / `refreshWeightedSlots` (for `refreshSource`).
2. **Part 2 — Canonical `WeightedGrandSlots` & Exact `GrandNumericalFields` for `identitySource`
   and `uniformCoalescingSource`**
   (`unitNumericalFields`, `identitySource_cardinality_polynomial_endpoint`,
   `uniformProb`, `uniformCoalescingSource`, `uniformCoalescingLaw`,
   `uniformCoalescingGrandRep`, `coalescingWeightedSlots`, `uniformCoalescingFields`,
   `uniformCoalescingSource_complete_g2_endpoint`):
   - Certifies zero primitive numerical error (`ep = 0`, `er = 0`) and instantiates the
     cardinality-polynomial and complete G2 positive-height endpoints.
3. **Part 3 — Concrete 3-State Canonical Models (`swapSource3` and `swapRefreshSource3`)**
   (`swapWeightedSlots3`, `swapNumericalFields3`, `swapSource3_cardinality_polynomial_endpoint`,
   `swapRefreshSource3`, `swapRefreshLaw3`, `swapRefreshGrandRep3`, `swapRefreshWeightedSlots3`,
   `swapRefreshFields3`, `swapRefreshSource3_survival_one_le`,
   `swapRefreshSource3_complete_g2_endpoint`):
   - Explicit 3-seed and 6-seed canonical models on `Fin 3` with exact rational fields
     (`ep = 0`, `er = 0`) and end-to-end `(1 / 2)^K` G2 execution guarantees.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis

set_option autoImplicit false
set_option maxHeartbeats 1200000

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
open RegisteredScan RegisteredScanPrimitiveTableBudget
open GrandDAGTableHostBill GrandDAGLookupTableSynthesis
open GrandDAGTotalHostComplexity GrandDAGCardinalityPolynomialSynthesis
open RegisteredScanPrecisionToComplexity RegisteredScanCompleteG2
open scoped BigOperators Classical ComplexOrder Kronecker Matrix.Norms.L2Operator

/-! ## Part 1: General Two-Way Mixture Grand Representation & Slot Lifting -/

/-- Disjoint-sum `(κ₀ + κ₁)`-seed `GrandRepresentation` of `twoWaySource S₀ S₁ α hα0 hα1`
constructed from `G₀ : GrandRepresentation S₀ κ₀` and `G₁ : GrandRepresentation S₁ κ₁`. -/
def twoWayGrandRep {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {S₀ S₁ : CouplingSource Ω} {κ₀ κ₁ : ℕ}
    (G₀ : GrandRepresentation S₀ κ₀) (G₁ : GrandRepresentation S₁ κ₁)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    GrandRepresentation (twoWaySource S₀ S₁ α hα0 hα1) (κ₀ + κ₁) where
  probability := Fin.addCases
    (fun r₀ => (1 - α) * G₀.probability r₀)
    (fun r₁ => α * G₁.probability r₁)
  nonneg := fun r => by
    refine Fin.addCases (fun r₀ => ?_) (fun r₁ => ?_) r
    · simp only [Fin.addCases_left]
      exact mul_nonneg (sub_nonneg.mpr hα1) (G₀.nonneg r₀)
    · simp only [Fin.addCases_right]
      exact mul_nonneg hα0 (G₁.nonneg r₁)
  normalized := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum,
      G₀.normalized, G₁.normalized]
    ring
  image := Fin.addCases G₀.image G₁.image
  coupling_eq := fun a b x y => by
    dsimp only [twoWaySource]
    rw [Fin.sum_univ_add, G₀.coupling_eq, G₁.coupling_eq,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro r₀ _
      simp only [Fin.addCases_left, mul_ite, mul_zero]
    · apply Finset.sum_congr rfl
      intro r₁ _
      simp only [Fin.addCases_right, mul_ite, mul_zero]

@[simp] theorem twoWayGrandRep_probability_left {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {S₀ S₁ : CouplingSource Ω} {κ₀ κ₁ : ℕ}
    (G₀ : GrandRepresentation S₀ κ₀) (G₁ : GrandRepresentation S₁ κ₁)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (r₀ : Fin κ₀) :
    (twoWayGrandRep G₀ G₁ α hα0 hα1).probability (Fin.castAdd κ₁ r₀) =
      (1 - α) * G₀.probability r₀ := by
  simp [twoWayGrandRep]

@[simp] theorem twoWayGrandRep_probability_right {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {S₀ S₁ : CouplingSource Ω} {κ₀ κ₁ : ℕ}
    (G₀ : GrandRepresentation S₀ κ₀) (G₁ : GrandRepresentation S₁ κ₁)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (r₁ : Fin κ₁) :
    (twoWayGrandRep G₀ G₁ α hα0 hα1).probability (Fin.natAdd κ₀ r₁) =
      α * G₁.probability r₁ := by
  simp [twoWayGrandRep]

@[simp] theorem twoWayGrandRep_image_left {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {S₀ S₁ : CouplingSource Ω} {κ₀ κ₁ : ℕ}
    (G₀ : GrandRepresentation S₀ κ₀) (G₁ : GrandRepresentation S₁ κ₁)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (r₀ : Fin κ₀) :
    (twoWayGrandRep G₀ G₁ α hα0 hα1).image (Fin.castAdd κ₁ r₀) = G₀.image r₀ := by
  simp [twoWayGrandRep]

@[simp] theorem twoWayGrandRep_image_right {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {S₀ S₁ : CouplingSource Ω} {κ₀ κ₁ : ℕ}
    (G₀ : GrandRepresentation S₀ κ₀) (G₁ : GrandRepresentation S₁ κ₁)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (r₁ : Fin κ₁) :
    (twoWayGrandRep G₀ G₁ α hα0 hα1).image (Fin.natAdd κ₀ r₁) = G₁.image r₁ := by
  simp [twoWayGrandRep]

/-- Lifts `P₀ : WeightedGrandSlots G₀ s` and `P₁ : WeightedGrandSlots G₁ s` to a
`WeightedGrandSlots` structure for `twoWayGrandRep G₀ G₁ α hα0 hα1` with the same slot capacity `s`. -/
def twoWayWeightedSlots {n κ₀ κ₁ s : ℕ} {S₀ S₁ : CouplingSource (Fin n)}
    {G₀ : GrandRepresentation S₀ κ₀} {G₁ : GrandRepresentation S₁ κ₁}
    (P₀ : WeightedGrandSlots G₀ s) (P₁ : WeightedGrandSlots G₁ s)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    WeightedGrandSlots (twoWayGrandRep G₀ G₁ α hα0 hα1) s where
  lookup a r j := Fin.addCases (fun r₀ => P₀.lookup a r₀ j) (fun r₁ => P₁.lookup a r₁ j) r
  sound a r := by
    refine Fin.addCases (fun r₀ j x hx => ?_) (fun r₁ j x hx => ?_) r
    · simp only [Fin.addCases_left] at hx
      simpa only [twoWayGrandRep, Fin.addCases_left] using P₀.sound a r₀ j x hx
    · simp only [Fin.addCases_right] at hx
      simpa only [twoWayGrandRep, Fin.addCases_right] using P₁.sound a r₁ j x hx
  nodup a r := by
    refine Fin.addCases (fun r₀ j k x hj hk => ?_) (fun r₁ j k x hj hk => ?_) r
    · simp only [Fin.addCases_left] at hj hk
      exact P₀.nodup a r₀ j k x hj hk
    · simp only [Fin.addCases_right] at hj hk
      exact P₁.nodup a r₁ j k x hj hk
  complete_pos r := by
    refine Fin.addCases (fun r₀ hp x => ?_) (fun r₁ hp x => ?_) r
    · simp only [twoWayGrandRep, Fin.addCases_left] at hp ⊢
      have hp₀ : 0 < G₀.probability r₀ := by nlinarith [sub_nonneg.mpr hα1]
      exact P₀.complete_pos r₀ hp₀ x
    · simp only [twoWayGrandRep, Fin.addCases_right] at hp ⊢
      have hp₁ : 0 < G₁.probability r₁ := by nlinarith
      exact P₁.complete_pos r₁ hp₁ x

/-- Canonical `WeightedGrandSlots` for `identityGrandRep n` at any positive slot capacity `s`:
places the unique preimage `a` at slot `0` and `none` at all slots `j.val > 0`. -/
def identityWeightedSlots (n s : ℕ) [NeZero s] :
    WeightedGrandSlots (identityGrandRep n) s where
  lookup a _ j := if j.val = 0 then some a else none
  sound a _ j x hx := by
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte, Option.some.injEq] at hx
      simpa [identityGrandRep] using hx.symm
    · simp [hj] at hx
  nodup a _ j k x hj hk := by
    by_cases hj0 : j.val = 0 <;> by_cases hk0 : k.val = 0
    · exact Fin.ext (hj0.trans hk0.symm)
    · simp [hk0] at hk
    · simp [hj0] at hj
    · simp [hj0] at hj
  complete_pos _ _ x := ⟨0, by simp [identityGrandRep]⟩

/-- Canonical `WeightedGrandSlots` for `coalescingGrandRep π hpos hsum` at any slot capacity
`s ≥ n`: when `a = r`, enumerates all `n` states `⟨j.val, h⟩` at slots `j.val < n`. -/
noncomputable def coalescingGrandSlots {n s : ℕ} (π : Fin n → ℝ) (hpos : ∀ x, 0 < π x)
    (hsum : ∑ x, π x = 1) (hns : n ≤ s) :
    WeightedGrandSlots (coalescingGrandRep π hpos hsum) s where
  lookup a r j :=
    if a = r then
      if h : j.val < n then some ⟨j.val, h⟩ else none
    else none
  sound a r j x hx := by
    by_cases har : a = r
    · subst har
      rfl
    · simp [har] at hx
  nodup a r j k x hj hk := by
    by_cases har : a = r
    · by_cases hj_lt : j.val < n <;> by_cases hk_lt : k.val < n
      · rw [if_pos har, dif_pos hj_lt] at hj
        rw [if_pos har, dif_pos hk_lt] at hk
        injection hj with hj'
        injection hk with hk'
        have h1 : j.val = x.val := congrArg Fin.val hj'
        have h2 : k.val = x.val := congrArg Fin.val hk'
        exact Fin.ext (h1.trans h2.symm)
      · simp [har, hk_lt] at hk
      · simp [har, hj_lt] at hj
      · simp [har, hj_lt] at hj
    · simp [har] at hj
  complete_pos r _ x := by
    refine ⟨⟨x.val, lt_of_lt_of_le x.isLt hns⟩, ?_⟩
    simp [coalescingGrandRep, x.isLt]

/-- `(1 + κ)`-seed `GrandRepresentation` of `lazySource S α hα0 hα1` obtained by mixing
`identityGrandRep n` with `G : GrandRepresentation S κ`. -/
def lazyGrandRep {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    GrandRepresentation (lazySource S α hα0 hα1) (1 + κ) :=
  twoWayGrandRep (identityGrandRep n) G α hα0 hα1

/-- Lifts `P : WeightedGrandSlots G s` to `lazyGrandRep G α hα0 hα1`. -/
def lazyWeightedSlots {n κ s : ℕ} [NeZero s] {S : CouplingSource (Fin n)}
    {G : GrandRepresentation S κ} (P : WeightedGrandSlots G s)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    WeightedGrandSlots (lazyGrandRep G α hα0 hα1) s :=
  twoWayWeightedSlots (identityWeightedSlots n s) P α hα0 hα1

/-- `(κ + n)`-seed `GrandRepresentation` of `refreshSource S π α hα0 hα1` obtained by mixing
`G : GrandRepresentation S κ` with `coalescingGrandRep π.prob π.positive π.normalized`. -/
def refreshGrandRep {n κ : ℕ} {S : CouplingSource (Fin n)}
    (G : GrandRepresentation S κ) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    GrandRepresentation (refreshSource S π α hα0 hα1) (κ + n) :=
  twoWayGrandRep G (coalescingGrandRep π.prob π.positive π.normalized) α hα0 hα1

/-- Lifts `P : WeightedGrandSlots G s` to `refreshGrandRep G π α hα0 hα1` whenever `n ≤ s`. -/
noncomputable def refreshWeightedSlots {n κ s : ℕ} {S : CouplingSource (Fin n)}
    {G : GrandRepresentation S κ} (P : WeightedGrandSlots G s)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hns : n ≤ s) :
    WeightedGrandSlots (refreshGrandRep G π α hα0 hα1) s :=
  twoWayWeightedSlots P
    (coalescingGrandSlots π.prob π.positive π.normalized hns) α hα0 hα1

/-! ## Part 2: Canonical `WeightedGrandSlots` and Exact `GrandNumericalFields` for `identitySource` and `uniformCoalescingSource` -/

/-- Canonical unit numerical fields `(1, 1)` for `n` states and `κ` seeds. -/
def unitNumericalFields (n κ : ℕ) : GrandNumericalFields n κ where
  probability := fun _ => (1, 1)
  ratio := fun _ _ => (1, 1)

theorem unitNumericalFields_den_pos (n κ : ℕ) :
    (∀ r : Fin κ, 0 < ((unitNumericalFields n κ).probability r).2) ∧
      (∀ x a : Fin n, 0 < ((unitNumericalFields n κ).ratio x a).2) :=
  ⟨fun _ => Nat.zero_lt_one, fun _ _ => Nat.zero_lt_one⟩

theorem unitNumericalFields_lt_two_pow (n κ : ℕ) {B : ℕ} (hB : 0 < B) :
    (∀ r : Fin κ,
      ((unitNumericalFields n κ).probability r).1 < 2 ^ B ∧
        ((unitNumericalFields n κ).probability r).2 < 2 ^ B) ∧
      (∀ x a : Fin n,
        ((unitNumericalFields n κ).ratio x a).1 < 2 ^ B ∧
          ((unitNumericalFields n κ).ratio x a).2 < 2 ^ B) := by
  have h1 : 1 < 2 ^ B := Nat.one_lt_pow (Nat.ne_of_gt hB) (by decide)
  exact ⟨fun _ => ⟨h1, h1⟩, fun _ _ => ⟨h1, h1⟩⟩

@[simp] theorem unitNumericalFields_probabilityValue_eq_one (n κ : ℕ) (r : Fin κ) :
    (unitNumericalFields n κ).probabilityValue r = 1 := by
  simp [GrandNumericalFields.probabilityValue, unitNumericalFields]

@[simp] theorem unitNumericalFields_ratioValue_eq_one (n κ : ℕ) (x a : Fin n) :
    (unitNumericalFields n κ).ratioValue x a = 1 := by
  simp [GrandNumericalFields.ratioValue, unitNumericalFields]

/-- Canonical positive-height cardinality-polynomial execution endpoint for `identityGrandRep n`,
`identityWeightedSlots n (2 ^ J)`, and `unitNumericalFields n 1`:
automatically discharges `1 ≤ 2 ^ R` and `< 2 ^ B` from `0 < B`, certifying
`GrandDAGScan.MatchesLookup`, `GrandDAGCounts.fields = unitNumericalFields n 1`,
`c_roll` bounds, and 12-component `cardinalityExecutionPolyEnvelope` domination. -/
theorem identitySource_cardinality_polynomial_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {n m B R J p : ℕ}
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b)
        (_hN : n ≤ 2 ^ m) (j : ℕ)
        {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
        {fbs : List (Option (Fin 2))} {ψ tr},
        let G := identityGrandRep n
        let lookup := (identityWeightedSlots n (2 ^ J)).lookup
        let D := unitNumericalFields n 1
        let imageT := synthImageTable G m R
        let image := synthImageBlock G m R
        let preT := synthPreimageTable m R J lookup
        let pre := synthPreimageBlock m R J lookup
        let probT := synthProbTable D R B
        let prob := synthProbBlock D R B
        let ratioT := synthRatioTable D m B
        let ratio := synthRatioBlock D m B
        let himage := matches_synthImageTable G m R
        let hpre := matches_synthPreimageTable m R J lookup
        let hprob := matches_synthProbTable D R B
        let hratio := matches_synthRatioTable D m B
        let g := RegisteredScanSourceBank.leafArray 1 pre prob ratio k hB hcap
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables 1 imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := RegisteredScan.repeatedProgramFromTables
          1 imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let env := cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let U_poly := cardinalityHostScalePoly m B R J k b j
        RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
        ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
        tr ∈ observedTraces 1 prog ψ →
        GrandDAGScan.MatchesLookup G lookup image pre ∧
        GrandDAGCounts.fields (b := m) (B := B) (R := R) n 1 prob ratio = D ∧
        c_roll.workSteps ≤ 20000 * U_poly ^ 4 ∧
        c_roll.bitTraffic ≤ 51200200000 * U_poly ^ 8 ∧
        c_roll.peakLiveBits ≤ 12300000000000 * U_poly ^ 8 ∧
        (actualExecutionLedger 1 imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env ∧
        Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
          (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
          env.initialEmitTM0Steps env.initialEmitTM0Steps ∧
        Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
          (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
          (C_loop * k₀ * env.driverLoopBudgetBits ^ 3)
          (C_loop * k₀ * env.driverLoopBudgetBits ^ 3) ∧
        ExternalTranscriptRunsBounded MG MM C_loop env.driverLoopBudgetBits
          W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
        RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
        (∃ executedRepeats : ℕ,
          executedRepeats + stateRepeatFuel stFinal = j ∧
          (evFinal = .finish → executedRepeats = j)) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hMain⟩ := cardinality_polynomial_total_execution_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro n m B R J p k hB hcap b hb hN j k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr
  have hlt := unitNumericalFields_lt_two_pow n 1 hB
  exact hMain (identityGrandRep n) (identityWeightedSlots n (2 ^ J)).lookup
    (unitNumericalFields n 1) k hB hcap b hb hN
    (Nat.one_le_pow R 2 (by decide)) hlt.1 hlt.2 j

/-- Uniform distribution `1 / (n + 1)` on `Fin (n + 1)`. -/
noncomputable def uniformProb (n : ℕ) : Fin (n + 1) → ℝ :=
  fun _ => 1 / ((n + 1 : ℕ) : ℝ)

theorem uniformProb_pos (n : ℕ) (x : Fin (n + 1)) : 0 < uniformProb n x := by
  dsimp only [uniformProb]
  positivity

theorem uniformProb_sum (n : ℕ) : ∑ x : Fin (n + 1), uniformProb n x = 1 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [uniformProb]
  exact mul_inv_cancel₀ hn

/-- Canonical `(n + 1)`-state uniform coalescing coupling source on `Fin (n + 1)`. -/
noncomputable def uniformCoalescingSource (n : ℕ) : CouplingSource (Fin (n + 1)) :=
  coalescingSource (uniformProb n) (uniformProb_pos n) (uniformProb_sum n)

/-- Canonical uniform stationary law on `uniformCoalescingSource n`. -/
noncomputable def uniformCoalescingLaw (n : ℕ) : StationaryLaw (uniformCoalescingSource n) :=
  coalescingLaw (uniformProb n) (uniformProb_pos n) (uniformProb_sum n)

/-- Canonical `(n + 1)`-seed `GrandRepresentation` of `uniformCoalescingSource n`. -/
noncomputable def uniformCoalescingGrandRep (n : ℕ) :
    GrandRepresentation (uniformCoalescingSource n) (n + 1) :=
  coalescingGrandRep (uniformProb n) (uniformProb_pos n) (uniformProb_sum n)

/-- Canonical `WeightedGrandSlots` for `uniformCoalescingGrandRep n` whenever `n + 1 ≤ 2 ^ J`. -/
noncomputable def coalescingWeightedSlots (n J : ℕ) (hJ : n + 1 ≤ 2 ^ J) :
    WeightedGrandSlots (uniformCoalescingGrandRep n) (2 ^ J) :=
  coalescingGrandSlots (uniformProb n) (uniformProb_pos n) (uniformProb_sum n) hJ

/-- Exact rational numerical fields for `uniformCoalescingSource n`:
`probability _ = (1, n + 1)` and `ratio _ _ = (1, 1)`. -/
def uniformCoalescingFields (n : ℕ) : GrandNumericalFields (n + 1) (n + 1) where
  probability := fun _ => (1, n + 1)
  ratio := fun _ _ => (1, 1)

theorem uniformCoalescingFields_den_pos (n : ℕ) :
    (∀ r : Fin (n + 1), 0 < ((uniformCoalescingFields n).probability r).2) ∧
      (∀ x a : Fin (n + 1), 0 < ((uniformCoalescingFields n).ratio x a).2) :=
  ⟨fun _ => Nat.succ_pos n, fun _ _ => Nat.zero_lt_one⟩

theorem uniformCoalescingFields_lt_two_pow (n : ℕ) {B : ℕ} (hB : n + 1 < 2 ^ B) :
    (∀ r : Fin (n + 1),
      ((uniformCoalescingFields n).probability r).1 < 2 ^ B ∧
        ((uniformCoalescingFields n).probability r).2 < 2 ^ B) ∧
      (∀ x a : Fin (n + 1),
        ((uniformCoalescingFields n).ratio x a).1 < 2 ^ B ∧
          ((uniformCoalescingFields n).ratio x a).2 < 2 ^ B) := by
  have h1 : 1 < 2 ^ B := lt_of_le_of_lt (by omega : 1 ≤ n + 1) hB
  exact ⟨fun _ => ⟨h1, hB⟩, fun _ _ => ⟨h1, h1⟩⟩

@[simp] theorem uniformCoalescingFields_probabilityValue_eq (n : ℕ) (r : Fin (n + 1)) :
    (uniformCoalescingFields n).probabilityValue r =
      (uniformCoalescingGrandRep n).probability r := by
  simp [GrandNumericalFields.probabilityValue, uniformCoalescingFields,
    uniformCoalescingGrandRep, coalescingGrandRep, uniformProb]

@[simp] theorem uniformCoalescingFields_ratioValue_eq (n : ℕ) (x a : Fin (n + 1)) :
    (uniformCoalescingFields n).ratioValue x a =
      (uniformCoalescingLaw n).prob x / (uniformCoalescingLaw n).prob a := by
  have hpos : (uniformCoalescingLaw n).prob a ≠ 0 :=
    ne_of_gt ((uniformCoalescingLaw n).positive a)
  have hprob : (uniformCoalescingLaw n).prob x = (uniformCoalescingLaw n).prob a := rfl
  rw [hprob, div_self hpos]
  simp [GrandNumericalFields.ratioValue, uniformCoalescingFields]

theorem uniformCoalescingFields_exact_zero_error (n : ℕ) :
    (∀ r : Fin (n + 1),
      |(uniformCoalescingFields n).probabilityValue r -
        (uniformCoalescingGrandRep n).probability r| ≤ 0) ∧
      (∀ x a : Fin (n + 1),
        |(uniformCoalescingFields n).ratioValue x a -
          (uniformCoalescingLaw n).prob x / (uniformCoalescingLaw n).prob a| ≤ 0) :=
  ⟨fun r => by simp, fun x a => by simp⟩

theorem uniformCoalescingSource_survival_one_le (n : ℕ) (x y : Fin (n + 1)) :
    SourcePair.survival (uniformCoalescingSource n) 1 x y ≤ 1 - 1 := by
  have h0 : SourcePair.survival (uniformCoalescingSource n) 1 x y = 0 :=
    survival_coalescingSource_succ (uniformProb n) (uniformProb_pos n) (uniformProb_sum n) 0 x y
  linarith

/-- Unconditional complete G2 positive-height endpoint for `uniformCoalescingSource n`:
fixes `ep = 0`, `er = 0`, `C = 1`, `r_step = 1`, `N_ε = 1`, `γ = 1`, and `c = n + 1`,
automatically discharging all primitive numerical errors, ratio bounds, stationary mass
domination, and 1-step Doeblin contraction. -/
theorem uniformCoalescingSource_complete_g2_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {n m B R J p : ℕ}
        (_hN : n + 1 ≤ 2 ^ m) (_hR : n + 1 ≤ 2 ^ R) (hJ : n + 1 ≤ 2 ^ J)
        (_hB_lt : n + 1 < 2 ^ B)
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
        (b : ℕ) (hb : 0 < b) (_hb2 : 2 ≤ b)
        (B_c K : ℕ) (_hcB : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ B_c)
        (_hrot :
          48 * (positiveHeightMixingSchedule 1 1 B_c K : ℝ) *
            ((p + 1 : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ K) ≤ ((2 ^ b : ℕ) : ℝ))
        (_hround :
          1 / ((2 ^ k : ℕ) : ℝ) ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * (((n + 1) * 2 ^ J : ℕ) : ℝ) *
                (positiveHeightMixingSchedule 1 1 B_c K : ℝ) ^ 2))
        (ρ : Operator (n + 1)) (_hρ : IsDensityOperator ρ),
        let G := uniformCoalescingGrandRep n
        let π := uniformCoalescingLaw n
        let P := coalescingWeightedSlots n J hJ
        let D := uniformCoalescingFields n
        let j := positiveHeightMixingSchedule 1 1 B_c K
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
        let U_poly := cardinalityHostScalePoly m B R J k b j
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let env_poly := cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j
        (j = B_c + 2 * (K + 1) ∧
          GrandDAGCounts.fields (b := m) (B := B) (R := R) (n + 1) (n + 1) prob ratio = D ∧
          imageT.nodes ≤ synthImageNodePoly m R ∧
          preT.nodes ≤ synthPreimageNodePoly m R J ∧
          probT.nodes ≤ synthProbNodePoly R B ∧
          ratioT.nodes ≤ synthRatioNodePoly m B ∧
          c_roll.workSteps ≤ 20000 * U_poly ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_poly ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_poly ^ 8 ∧
          L ≤ env_poly.layoutWidth ∧
          W'.length ≤ env_poly.wordGates) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          (actualExecutionLedger (n + 1) imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env_poly ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            env_poly.initialEmitTM0Steps env_poly.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * env_poly.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * env_poly.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop env_poly.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ env_poly.quantumGates ∧
            tr.measurements ≤ env_poly.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hG2⟩ :=
    g2_complete_positive_height_cardinality_and_precision_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro n m B R J p hN hR hJ hB_lt k hB hcap b hb hb2 B_c K hcB hrot hround ρ hρ
  dsimp only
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
  have hInst := hG2
    (uniformCoalescingGrandRep n) (uniformCoalescingLaw n)
    (coalescingWeightedSlots n J hJ) (uniformCoalescingFields n)
    hN hR hlt.1 hlt.2 k hB hcap hden.1 hden.2
    1 0 0 (by norm_num) le_rfl le_rfl hC hexact.1 hexact.2
    b hb hb2 1 1 B_c K le_rfl 1 ((n + 1 : ℕ) : ℝ)
    (by norm_num) le_rfl (by norm_num) (by positivity) hcB hmass
    (fun x y _ => uniformCoalescingSource_survival_one_le n x y)
    hrot (by positivity) (by positivity) hround ρ hρ
  dsimp only at hInst
  obtain ⟨⟨hj_eq, _, _, hfields, himg, hpre, hprob, hratio, _⟩,
    ⟨_, _, _, _, hwork, htraff, hpeak, hL, hW, _⟩,
    _, hTrans, hConv⟩ := hInst
  refine ⟨⟨by omega, hfields, himg, hpre, hprob, hratio, hwork, htraff, hpeak, hL, hW⟩,
    fun k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace => ?_,
    hConv⟩
  obtain ⟨hLe, hRunInit, hRunML, hTrB, _, _, hUnf, _⟩ :=
    hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
  exact ⟨hLe, hRunInit, hRunML, hTrB, hUnf⟩

/-! ## Part 3: Concrete 3-State Canonical Models (`swapSource3` and `swapRefreshSource3`) -/

/-- Canonical `WeightedGrandSlots` for the 3-state transposition coupling `swapGrandRep`
(`image r x = r - x`): places the unique preimage `r - a` at slot `0`. -/
noncomputable def swapWeightedSlots3 (s : ℕ) [NeZero s] :
    WeightedGrandSlots swapGrandRep s where
  lookup a r j := if j.val = 0 then some (r - a) else none
  sound a r j x hx := by
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte, Option.some.injEq] at hx
      subst hx
      dsimp only [swapGrandRep]
      exact sub_sub_cancel r a
    · simp [hj] at hx
  nodup a r j k x hj hk := by
    by_cases hj0 : j.val = 0 <;> by_cases hk0 : k.val = 0
    · exact Fin.ext (hj0.trans hk0.symm)
    · simp [hk0] at hk
    · simp [hj0] at hj
    · simp [hj0] at hj
  complete_pos r _ x := by
    refine ⟨0, ?_⟩
    simp only [Fin.val_zero, ↓reduceIte, Option.some.injEq, swapGrandRep]
    exact sub_sub_cancel r x

/-- Exact rational numerical fields for `swapSource3` (`probability _ = (1, 3)`, `ratio _ _ = (1, 1)`). -/
def swapNumericalFields3 : GrandNumericalFields 3 3 where
  probability := fun _ => (1, 3)
  ratio := fun _ _ => (1, 1)

theorem swapNumericalFields3_den_pos :
    (∀ r : Fin 3, 0 < (swapNumericalFields3.probability r).2) ∧
      (∀ x a : Fin 3, 0 < (swapNumericalFields3.ratio x a).2) :=
  ⟨fun _ => by dsimp [swapNumericalFields3]; omega, fun _ _ => Nat.zero_lt_one⟩

theorem swapNumericalFields3_lt_two_pow {B : ℕ} (hB : 2 ≤ B) :
    (∀ r : Fin 3,
      (swapNumericalFields3.probability r).1 < 2 ^ B ∧
        (swapNumericalFields3.probability r).2 < 2 ^ B) ∧
      (∀ x a : Fin 3,
        (swapNumericalFields3.ratio x a).1 < 2 ^ B ∧
          (swapNumericalFields3.ratio x a).2 < 2 ^ B) := by
  have h4 : 4 ≤ 2 ^ B := by
    calc 4 = 2 ^ 2 := by ring
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
  exact ⟨fun _ => ⟨by dsimp [swapNumericalFields3]; omega, by dsimp [swapNumericalFields3]; omega⟩,
    fun _ _ => ⟨by dsimp [swapNumericalFields3]; omega, by dsimp [swapNumericalFields3]; omega⟩⟩

@[simp] theorem swapNumericalFields3_probabilityValue_eq (r : Fin 3) :
    swapNumericalFields3.probabilityValue r = swapGrandRep.probability r := by
  simp [GrandNumericalFields.probabilityValue, swapNumericalFields3, swapGrandRep]

@[simp] theorem swapNumericalFields3_ratioValue_eq (x a : Fin 3) :
    swapNumericalFields3.ratioValue x a = swapLaw3.prob x / swapLaw3.prob a := by
  norm_num [GrandNumericalFields.ratioValue, swapNumericalFields3, swapLaw3]

theorem swapNumericalFields3_exact_zero_error :
    (∀ r : Fin 3, |swapNumericalFields3.probabilityValue r - swapGrandRep.probability r| ≤ 0) ∧
      (∀ x a : Fin 3, |swapNumericalFields3.ratioValue x a - swapLaw3.prob x / swapLaw3.prob a| ≤ 0) :=
  ⟨fun _ => by simp, fun _ _ => by simp⟩

/-- Cardinality-polynomial total execution endpoint for `swapSource3` (`swapGrandRep`,
`swapWeightedSlots3 (2 ^ J)`, `swapNumericalFields3`):
automatically discharges `3 ≤ 2 ^ m`, `3 ≤ 2 ^ R`, and `< 2 ^ B` from `2 ≤ m`, `2 ≤ B`, `2 ≤ R`. -/
theorem swapSource3_cardinality_polynomial_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {m B R J p : ℕ}
        (_hm : 2 ≤ m) (_hB2 : 2 ≤ B) (_hR2 : 2 ≤ R)
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1) (b : ℕ) (hb : 0 < b) (j : ℕ)
        {k₀ totalSteps : ℕ} {ev₀ evFinal st₀ stFinal}
        {fbs : List (Option (Fin 2))} {ψ tr},
        let G := swapGrandRep
        let lookup := (swapWeightedSlots3 (2 ^ J)).lookup
        let D := swapNumericalFields3
        let imageT := synthImageTable G m R
        let image := synthImageBlock G m R
        let preT := synthPreimageTable m R J lookup
        let pre := synthPreimageBlock m R J lookup
        let probT := synthProbTable D R B
        let prob := synthProbBlock D R B
        let ratioT := synthRatioTable D m B
        let ratio := synthRatioBlock D m B
        let himage := matches_synthImageTable G m R
        let hpre := matches_synthPreimageTable m R J lookup
        let hprob := matches_synthProbTable D R B
        let hratio := matches_synthRatioTable D m B
        let g := RegisteredScanSourceBank.leafArray 3 pre prob ratio k hB hcap
        let e := RegisteredScanCleanupLayout.wires g b hb hcap pre.nodes
          (GrandDAGScan.block image pre).nodes
        let W' := partialCleanupWordFromTables 3 imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio
        let ws := GrandObserved.seedWires e
        let V := GrandReturned.swapWord e
        let prog := RegisteredScan.repeatedProgramFromTables
          3 imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio j
        let env := cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let U_poly := cardinalityHostScalePoly m B R J k b j
        RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
        ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
        tr ∈ observedTraces 1 prog ψ →
        GrandDAGScan.MatchesLookup G lookup image pre ∧
        GrandDAGCounts.fields (b := m) (B := B) (R := R) 3 3 prob ratio = D ∧
        c_roll.workSteps ≤ 20000 * U_poly ^ 4 ∧
        c_roll.bitTraffic ≤ 51200200000 * U_poly ^ 8 ∧
        c_roll.peakLiveBits ≤ 12300000000000 * U_poly ^ 8 ∧
        (actualExecutionLedger 3 imageT image preT pre probT prob ratioT ratio
          k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env ∧
        Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
          (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
          env.initialEmitTM0Steps env.initialEmitTM0Steps ∧
        Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
          (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
          (C_loop * k₀ * env.driverLoopBudgetBits ^ 3)
          (C_loop * k₀ * env.driverLoopBudgetBits ^ 3) ∧
        ExternalTranscriptRunsBounded MG MM C_loop env.driverLoopBudgetBits
          W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
        RegisteredScanControllerStorage.Shape W' ws V j stFinal ∧
        (∃ executedRepeats : ℕ,
          executedRepeats + stateRepeatFuel stFinal = j ∧
          (evFinal = .finish → executedRepeats = j)) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hMain⟩ := cardinality_polynomial_total_execution_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p hm hB2 hR2 k hB hcap b hb j k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr
  have hN : 3 ≤ 2 ^ m := by
    calc 3 ≤ 2 ^ 2 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hR : 3 ≤ 2 ^ R := by
    calc 3 ≤ 2 ^ 2 := by decide
      _ ≤ 2 ^ R := Nat.pow_le_pow_right (by decide) hR2
  have hlt := swapNumericalFields3_lt_two_pow hB2
  exact hMain swapGrandRep (swapWeightedSlots3 (2 ^ J)).lookup swapNumericalFields3
    k hB hcap b hb hN hR hlt.1 hlt.2 j

theorem rat_div_nonneg (num den : ℕ) : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
  positivity

theorem rat_div_le_one (num den : ℕ) (hle : num ≤ den) :
    (num : ℝ) / (den : ℝ) ≤ 1 := by
  by_cases hden : den = 0
  · subst hden
    simp
  · have hpos : (0 : ℝ) < (den : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden)
    exact (div_le_one hpos).mpr (by exact_mod_cast hle)

/-- Rational `(num / den)`-refresh perturbation of `swapSource3` on `Fin 3`. -/
noncomputable def swapRefreshSource3 (num den : ℕ) (_hnum : 0 < num) (hle : num ≤ den) :
    CouplingSource (Fin 3) :=
  refreshSource swapSource3 swapLaw3 ((num : ℝ) / (den : ℝ))
    (rat_div_nonneg num den) (rat_div_le_one num den hle)

/-- Uniform stationary law `π ≡ 1 / 3` on `swapRefreshSource3 num den hnum hle`. -/
noncomputable def swapRefreshLaw3 (num den : ℕ) (hnum : 0 < num) (hle : num ≤ den) :
    StationaryLaw (swapRefreshSource3 num den hnum hle) :=
  refreshLaw swapSource3 swapLaw3 ((num : ℝ) / (den : ℝ))
    (rat_div_nonneg num den) (rat_div_le_one num den hle)

/-- Canonical `(3 + 3)`-seed `GrandRepresentation` of `swapRefreshSource3 num den hnum hle`. -/
noncomputable def swapRefreshGrandRep3 (num den : ℕ) (hnum : 0 < num) (hle : num ≤ den) :
    GrandRepresentation (swapRefreshSource3 num den hnum hle) (3 + 3) :=
  refreshGrandRep swapGrandRep swapLaw3 ((num : ℝ) / (den : ℝ))
    (rat_div_nonneg num den) (rat_div_le_one num den hle)

/-- Canonical `WeightedGrandSlots` for `swapRefreshGrandRep3 num den hnum hle` at any slot capacity
`s ≥ 3`. -/
noncomputable def swapRefreshWeightedSlots3 (num den : ℕ) (hnum : 0 < num) (hle : num ≤ den)
    {s : ℕ} [NeZero s] (hs : 3 ≤ s) :
    WeightedGrandSlots (swapRefreshGrandRep3 num den hnum hle) s :=
  refreshWeightedSlots (swapWeightedSlots3 s) swapLaw3 ((num : ℝ) / (den : ℝ))
    (rat_div_nonneg num den) (rat_div_le_one num den hle) hs

/-- Exact rational numerical fields for `swapRefreshSource3 num den hnum hle`:
`probability` is `(den - num, 3 * den)` on the 3 swap seeds and `(num, 3 * den)` on the 3
coalescing seeds; `ratio` is `(1, 1)`. -/
def swapRefreshFields3 (num den : ℕ) : GrandNumericalFields 3 (3 + 3) where
  probability := Fin.addCases
    (fun _ : Fin 3 => (den - num, 3 * den))
    (fun _ : Fin 3 => (num, 3 * den))
  ratio := fun _ _ => (1, 1)

theorem swapRefreshFields3_den_pos (num den : ℕ) (hnum : 0 < num) (hle : num ≤ den) :
    (∀ r : Fin (3 + 3), 0 < ((swapRefreshFields3 num den).probability r).2) ∧
      (∀ x a : Fin 3, 0 < ((swapRefreshFields3 num den).ratio x a).2) := by
  have hden : 0 < 3 * den := by omega
  refine ⟨fun r => ?_, fun _ _ => Nat.zero_lt_one⟩
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) r
  · simp only [swapRefreshFields3, Fin.addCases_left]
    exact hden
  · simp only [swapRefreshFields3, Fin.addCases_right]
    exact hden

theorem swapRefreshFields3_lt_two_pow (num den : ℕ) (hnum : 0 < num) (hle : num ≤ den)
    {B : ℕ} (hB : 3 * den < 2 ^ B) :
    (∀ r : Fin (3 + 3),
      ((swapRefreshFields3 num den).probability r).1 < 2 ^ B ∧
        ((swapRefreshFields3 num den).probability r).2 < 2 ^ B) ∧
      (∀ x a : Fin 3,
        ((swapRefreshFields3 num den).ratio x a).1 < 2 ^ B ∧
          ((swapRefreshFields3 num den).ratio x a).2 < 2 ^ B) := by
  have h1 : 1 < 2 ^ B := by omega
  refine ⟨fun r => ?_, fun _ _ => ⟨h1, h1⟩⟩
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) r
  · simp only [swapRefreshFields3, Fin.addCases_left]
    exact ⟨by omega, hB⟩
  · simp only [swapRefreshFields3, Fin.addCases_right]
    exact ⟨by omega, hB⟩

@[simp] theorem swapRefreshFields3_probabilityValue_eq (num den : ℕ)
    (hnum : 0 < num) (hle : num ≤ den) (r : Fin (3 + 3)) :
    (swapRefreshFields3 num den).probabilityValue r =
      (swapRefreshGrandRep3 num den hnum hle).probability r := by
  have hden : 0 < den := lt_of_lt_of_le hnum hle
  have hdenR : (den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden)
  refine Fin.addCases (fun r₀ => ?_) (fun r₁ => ?_) r
  · have hmin : min (den - num) (3 * den) = den - num :=
      Nat.min_eq_left (by omega)
    dsimp only [GrandNumericalFields.probabilityValue, swapRefreshFields3,
      swapRefreshGrandRep3, refreshGrandRep]
    rw [Fin.addCases_left, twoWayGrandRep_probability_left]
    dsimp only [swapGrandRep]
    rw [hmin, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hdenR]
  · have hmin : min num (3 * den) = num :=
      Nat.min_eq_left (by omega)
    dsimp only [GrandNumericalFields.probabilityValue, swapRefreshFields3,
      swapRefreshGrandRep3, refreshGrandRep]
    rw [Fin.addCases_right, twoWayGrandRep_probability_right]
    dsimp only [coalescingGrandRep, swapLaw3]
    rw [hmin, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hdenR]

@[simp] theorem swapRefreshFields3_ratioValue_eq (num den : ℕ)
    (hnum : 0 < num) (hle : num ≤ den) (x a : Fin 3) :
    (swapRefreshFields3 num den).ratioValue x a =
      (swapRefreshLaw3 num den hnum hle).prob x /
        (swapRefreshLaw3 num den hnum hle).prob a := by
  norm_num [GrandNumericalFields.ratioValue, swapRefreshFields3,
    swapRefreshLaw3, refreshLaw, twoWayLaw, swapLaw3]

theorem swapRefreshFields3_exact_zero_error (num den : ℕ)
    (hnum : 0 < num) (hle : num ≤ den) :
    (∀ r : Fin (3 + 3),
      |(swapRefreshFields3 num den).probabilityValue r -
        (swapRefreshGrandRep3 num den hnum hle).probability r| ≤ 0) ∧
      (∀ x a : Fin 3,
        |(swapRefreshFields3 num den).ratioValue x a -
          (swapRefreshLaw3 num den hnum hle).prob x /
            (swapRefreshLaw3 num den hnum hle).prob a| ≤ 0) :=
  ⟨fun r => by simp [swapRefreshFields3_probabilityValue_eq num den hnum hle r],
    fun x a => by simp [swapRefreshFields3_ratioValue_eq num den hnum hle x a]⟩

theorem swapRefreshSource3_survival_one_le (num den : ℕ)
    (hnum : 0 < num) (hle : num ≤ den) (x y : Fin 3) :
    SourcePair.survival (swapRefreshSource3 num den hnum hle) 1 x y ≤
      1 - (num : ℝ) / (den : ℝ) :=
  survival_one_refreshSource_le swapSource3 swapLaw3 ((num : ℝ) / (den : ℝ))
    (rat_div_nonneg num den) (rat_div_le_one num den hle) x y

/-- Complete G2 positive-height endpoint for `swapRefreshSource3 num den hnum hle` (`Fin 3`,
`3 + 3 = 6` seeds):
canonically fixes `ep = 0`, `er = 0`, `C = 1`, `r_step = 1`, `N_ε = den`, `B_c = 2`,
`γ = (num : ℝ) / (den : ℝ)`, and `c = 3`, automatically discharging all primitive numerical
errors, ratio bounds, stationary mass domination (`1 ≤ 3 * (1 / 3)`), and 1-step Doeblin
contraction (`1 ≤ den * (num / den) = num`). -/
theorem swapRefreshSource3_complete_g2_endpoint :
    ∃ (q_init : ℕ) (M_init : TM0.Machine Symbol (Fin (q_init + 1))) (C_init : ℕ)
      (qL : ℕ) (ML : TM0.Machine Symbol (Fin (qL + 1)))
      (qG : ℕ) (MG : TM0.Machine Symbol (Fin (qG + 1)))
      (qM : ℕ) (MM : TM0.Machine Symbol (Fin (qM + 1))) (C_loop : ℕ),
      0 < C_init ∧ 0 < C_loop ∧
      ∀ {m B R J p num den : ℕ}
        (hnum : 0 < num) (hle : num ≤ den)
        (_hm : 2 ≤ m) (_hR3 : 3 ≤ R) (hJ2 : 2 ≤ J)
        (_hB_lt : 3 * den < 2 ^ B)
        (k : ℕ) (hB : 0 < B) (hcap : R + J = p + 1)
        (b : ℕ) (hb : 0 < b) (_hb2 : 2 ≤ b) (K : ℕ)
        (_hrot :
          48 * (positiveHeightMixingSchedule 1 den 2 K : ℝ) *
            ((p + 1 : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ K) ≤ ((2 ^ b : ℕ) : ℝ))
        (_hround :
          1 / ((2 ^ k : ℕ) : ℝ) ≤
            ((1 / 2 : ℝ) ^ K) ^ 2 /
              (128 * (((3 + 3) * 2 ^ J : ℕ) : ℝ) *
                (positiveHeightMixingSchedule 1 den 2 K : ℝ) ^ 2))
        (ρ : Operator 3) (_hρ : IsDensityOperator ρ),
        let hJ : 3 ≤ 2 ^ J :=
          (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hJ2)
        let G := swapRefreshGrandRep3 num den hnum hle
        let π := swapRefreshLaw3 num den hnum hle
        let P := swapRefreshWeightedSlots3 num den hnum hle hJ
        let D := swapRefreshFields3 num den
        let j := positiveHeightMixingSchedule 1 den 2 K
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
        let U_poly := cardinalityHostScalePoly m B R J k b j
        let c_roll := fullSourceRollingCost imageT preT probT ratioT k b
        let env_poly := cardinalityExecutionPolyEnvelope m B R J C_init C_loop p k b j
        (j = den * (2 + 2 * (K + 1)) ∧
          GrandDAGCounts.fields (b := m) (B := B) (R := R) 3 (3 + 3) prob ratio = D ∧
          imageT.nodes ≤ synthImageNodePoly m R ∧
          preT.nodes ≤ synthPreimageNodePoly m R J ∧
          probT.nodes ≤ synthProbNodePoly R B ∧
          ratioT.nodes ≤ synthRatioNodePoly m B ∧
          c_roll.workSteps ≤ 20000 * U_poly ^ 4 ∧
          c_roll.bitTraffic ≤ 51200200000 * U_poly ^ 8 ∧
          c_roll.peakLiveBits ≤ 12300000000000 * U_poly ^ 8 ∧
          L ≤ env_poly.layoutWidth ∧
          W'.length ≤ env_poly.wordGates) ∧
        (∀ k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr,
          RegisteredScanDriverLoopTrace.FirstEvent W' ws V [.repeat j] k₀ ev₀ st₀ →
          ExternalTranscript W' ws V ev₀ st₀ fbs totalSteps evFinal stFinal →
          tr ∈ observedTraces 1 prog ψ →
          (actualExecutionLedger (3 + 3) imageT image preT pre probT prob ratioT ratio
            k hB hcap b hb himage hpre hprob hratio C_init C_loop j k₀ totalSteps tr).Le env_poly ∧
          Runs M_init (RegisteredScanInitialEmit.input W' ws V j)
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            env_poly.initialEmitTM0Steps env_poly.initialEmitTM0Steps ∧
          Runs ML (RegisteredScanConfiguredGate.request W' ws V (initial j))
            (RegisteredScanDispatcher.reply W' ws V ev₀ st₀)
            (C_loop * k₀ * env_poly.driverLoopBudgetBits ^ 3)
            (C_loop * k₀ * env_poly.driverLoopBudgetBits ^ 3) ∧
          ExternalTranscriptRunsBounded MG MM C_loop env_poly.driverLoopBudgetBits
            W' ws V j ev₀ st₀ fbs totalSteps evFinal stFinal ∧
          DenoteUnfolds prog fbs (eventStateDenote W' ws V evFinal stFinal)) ∧
        (observedWellFormed prog ∧
          (∀ ψ tr, tr ∈ observedTraces 1 prog ψ →
            tr.queries = 0 ∧
            tr.gates ≤ env_poly.quantumGates ∧
            tr.measurements ≤ env_poly.quantumMeasurements) ∧
          IsDensityOperator Y ∧
          Matrix.traceNorm (Y - I * sourceTarget π * I.conjTranspose) / 2 ≤ ε) := by
  obtain ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, hG2⟩ :=
    g2_complete_positive_height_cardinality_and_precision_endpoint
  refine ⟨q_init, M_init, C_init, qL, ML, qG, MG, qM, MM, C_loop,
    hC_init, hC_loop, ?_⟩
  intro m B R J p num den hnum hle hm hR3 hJ2 hB_lt k hB hcap b hb hb2 K hrot hround ρ hρ
  dsimp only
  have hN : 3 ≤ 2 ^ m :=
    (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hm)
  have hR : 3 + 3 ≤ 2 ^ R :=
    (by decide : 6 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hR3)
  have hJ : 3 ≤ 2 ^ J :=
    (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hJ2)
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
  have hInst := hG2
    (swapRefreshGrandRep3 num den hnum hle)
    (swapRefreshLaw3 num den hnum hle)
    (swapRefreshWeightedSlots3 num den hnum hle hJ)
    (swapRefreshFields3 num den)
    hN hR hlt.1 hlt.2 k hB hcap hden.1 hden.2
    1 0 0 (by norm_num) le_rfl le_rfl hC hexact.1 hexact.2
    b hb hb2 1 den 2 K le_rfl
    ((num : ℝ) / (den : ℝ)) 3
    (rat_div_nonneg num den) (rat_div_le_one num den hle)
    hN_ε (by norm_num) (by norm_num) hmass
    (fun x y _ => swapRefreshSource3_survival_one_le num den hnum hle x y)
    hrot (by positivity) (by positivity) hround ρ hρ
  dsimp only at hInst
  obtain ⟨⟨hj_eq, _, _, hfields, himg, hpre, hprob, hratio, _⟩,
    ⟨_, _, _, _, hwork, htraff, hpeak, hL, hW, _⟩,
    _, hTrans, hConv⟩ := hInst
  refine ⟨⟨by omega, hfields, himg, hpre, hprob, hratio, hwork, htraff, hpeak, hL, hW⟩,
    fun k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace => ?_,
    hConv⟩
  obtain ⟨hLe, hRunInit, hRunML, hTrB, _, _, hUnf, _⟩ :=
    hTrans k₀ totalSteps ev₀ evFinal st₀ stFinal fbs ψ tr h₀ htr htrace
  exact ⟨hLe, hRunInit, hRunML, hTrB, hUnf⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan
export RegisteredScanCanonicalSourceSynthesis
  (twoWayGrandRep twoWayGrandRep_probability_left twoWayGrandRep_probability_right
   twoWayGrandRep_image_left twoWayGrandRep_image_right
   twoWayWeightedSlots identityWeightedSlots coalescingGrandSlots
   lazyGrandRep lazyWeightedSlots refreshGrandRep refreshWeightedSlots
   unitNumericalFields unitNumericalFields_den_pos unitNumericalFields_lt_two_pow
   unitNumericalFields_probabilityValue_eq_one unitNumericalFields_ratioValue_eq_one
   identitySource_cardinality_polynomial_endpoint
   uniformProb uniformProb_pos uniformProb_sum
   uniformCoalescingSource uniformCoalescingLaw uniformCoalescingGrandRep
   coalescingWeightedSlots uniformCoalescingFields
   uniformCoalescingFields_den_pos uniformCoalescingFields_lt_two_pow
   uniformCoalescingFields_probabilityValue_eq uniformCoalescingFields_ratioValue_eq
   uniformCoalescingFields_exact_zero_error uniformCoalescingSource_survival_one_le
   uniformCoalescingSource_complete_g2_endpoint
   swapWeightedSlots3 swapNumericalFields3
   swapNumericalFields3_den_pos swapNumericalFields3_lt_two_pow
   swapNumericalFields3_probabilityValue_eq swapNumericalFields3_ratioValue_eq
   swapNumericalFields3_exact_zero_error swapSource3_cardinality_polynomial_endpoint
   rat_div_nonneg rat_div_le_one
   swapRefreshSource3 swapRefreshLaw3 swapRefreshGrandRep3 swapRefreshWeightedSlots3
   swapRefreshFields3 swapRefreshFields3_den_pos swapRefreshFields3_lt_two_pow
   swapRefreshFields3_probabilityValue_eq swapRefreshFields3_ratioValue_eq
   swapRefreshFields3_exact_zero_error swapRefreshSource3_survival_one_le
   swapRefreshSource3_complete_g2_endpoint)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScan

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
export RegisteredScanCanonicalSourceSynthesis
  (twoWayGrandRep twoWayGrandRep_probability_left twoWayGrandRep_probability_right
   twoWayGrandRep_image_left twoWayGrandRep_image_right
   twoWayWeightedSlots identityWeightedSlots coalescingGrandSlots
   lazyGrandRep lazyWeightedSlots refreshGrandRep refreshWeightedSlots
   unitNumericalFields unitNumericalFields_den_pos unitNumericalFields_lt_two_pow
   unitNumericalFields_probabilityValue_eq_one unitNumericalFields_ratioValue_eq_one
   identitySource_cardinality_polynomial_endpoint
   uniformProb uniformProb_pos uniformProb_sum
   uniformCoalescingSource uniformCoalescingLaw uniformCoalescingGrandRep
   coalescingWeightedSlots uniformCoalescingFields
   uniformCoalescingFields_den_pos uniformCoalescingFields_lt_two_pow
   uniformCoalescingFields_probabilityValue_eq uniformCoalescingFields_ratioValue_eq
   uniformCoalescingFields_exact_zero_error uniformCoalescingSource_survival_one_le
   uniformCoalescingSource_complete_g2_endpoint
   swapWeightedSlots3 swapNumericalFields3
   swapNumericalFields3_den_pos swapNumericalFields3_lt_two_pow
   swapNumericalFields3_probabilityValue_eq swapNumericalFields3_ratioValue_eq
   swapNumericalFields3_exact_zero_error swapSource3_cardinality_polynomial_endpoint
   rat_div_nonneg rat_div_le_one
   swapRefreshSource3 swapRefreshLaw3 swapRefreshGrandRep3 swapRefreshWeightedSlots3
   swapRefreshFields3 swapRefreshFields3_den_pos swapRefreshFields3_lt_two_pow
   swapRefreshFields3_probabilityValue_eq swapRefreshFields3_ratioValue_eq
   swapRefreshFields3_exact_zero_error swapRefreshSource3_survival_one_le
   swapRefreshSource3_complete_g2_endpoint)
end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization
export QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCanonicalSourceSynthesis
  (twoWayGrandRep twoWayGrandRep_probability_left twoWayGrandRep_probability_right
   twoWayGrandRep_image_left twoWayGrandRep_image_right
   twoWayWeightedSlots identityWeightedSlots coalescingGrandSlots
   lazyGrandRep lazyWeightedSlots refreshGrandRep refreshWeightedSlots
   unitNumericalFields unitNumericalFields_den_pos unitNumericalFields_lt_two_pow
   unitNumericalFields_probabilityValue_eq_one unitNumericalFields_ratioValue_eq_one
   identitySource_cardinality_polynomial_endpoint
   uniformProb uniformProb_pos uniformProb_sum
   uniformCoalescingSource uniformCoalescingLaw uniformCoalescingGrandRep
   coalescingWeightedSlots uniformCoalescingFields
   uniformCoalescingFields_den_pos uniformCoalescingFields_lt_two_pow
   uniformCoalescingFields_probabilityValue_eq uniformCoalescingFields_ratioValue_eq
   uniformCoalescingFields_exact_zero_error uniformCoalescingSource_survival_one_le
   uniformCoalescingSource_complete_g2_endpoint
   swapWeightedSlots3 swapNumericalFields3
   swapNumericalFields3_den_pos swapNumericalFields3_lt_two_pow
   swapNumericalFields3_probabilityValue_eq swapNumericalFields3_ratioValue_eq
   swapNumericalFields3_exact_zero_error swapSource3_cardinality_polynomial_endpoint
   rat_div_nonneg rat_div_le_one
   swapRefreshSource3 swapRefreshLaw3 swapRefreshGrandRep3 swapRefreshWeightedSlots3
   swapRefreshFields3 swapRefreshFields3_den_pos swapRefreshFields3_lt_two_pow
   swapRefreshFields3_probabilityValue_eq swapRefreshFields3_ratioValue_eq
   swapRefreshFields3_exact_zero_error swapRefreshSource3_survival_one_le
   swapRefreshSource3_complete_g2_endpoint)
end QuantumAlgorithmResearch.CouplingCPCharacterization
