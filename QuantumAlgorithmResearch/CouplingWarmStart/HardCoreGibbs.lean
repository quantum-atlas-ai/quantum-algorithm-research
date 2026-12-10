import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreModel
import QuantumAlgorithmResearch.CouplingWarmStart.HardCoreWeights
import QuantumAlgorithmResearch.CouplingWarmStart.LocalKernel
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# The actual hard-core Gibbs weights consume the physical local source lift

Frozen contract `SW-HC-GIBBS`: normalize the literal occupation product over
`HCConfig G` as a mathematical specification. The partition sum is never an
input table or an executed preprocessing routine. Its positivity follows from
the actual empty legal state. The previously proved one-bit product identity
then supplies the free/blocked weights for the actual `localSplit G v`.

For every given mathematical equivalence `e : Fin N ≃ HCConfig G`, the
per-site map is the encoded original `hcUpdate`, with the same shared coin.
Its `couplingLift` is proved equal on every complex matrix to the physical
local SWAP map. Positivity, trace preservation, and per-site stationarity are
proved, not assumed as output specifications. No ranking oracle, independent-
set enumeration algorithm, graph gate compiler, or finite-bit cost is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators ComplexOrder

variable {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The mathematical partition function over actual legal configurations. -/
noncomputable def hcPartition (lam : ℝ) : ℝ :=
  ∑ x : HCConfig G, hcRawWeight lam x.val

/-- The actual hard-core Gibbs law, not a supplied stationary probability oracle. -/
noncomputable def hcGibbs (lam : ℝ) (x : HCConfig G) : ℝ :=
  hcRawWeight lam x.val / hcPartition G lam

theorem hcPartition_pos (lam : ℝ) (hlam : 0 < lam) : 0 < hcPartition G lam := by
  apply Finset.sum_pos
  · intro x _
    exact hcRawWeight_pos lam hlam x.val
  · exact ⟨hcEmpty G, Finset.mem_univ _⟩

theorem hcGibbs_pos (lam : ℝ) (hlam : 0 < lam) (x : HCConfig G) : 0 < hcGibbs G lam x :=
  div_pos (hcRawWeight_pos lam hlam x.val) (hcPartition_pos G lam hlam)

theorem hcGibbs_sum (lam : ℝ) (hlam : 0 < lam) : (∑ x : HCConfig G, hcGibbs G lam x) = 1 := by
  unfold hcGibbs
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (hcPartition_pos G lam hlam))

/-- The product specification is exactly the usual `lam` to the occupied-vertex count. -/
theorem hcGibbs_eq_occupation_power (lam : ℝ) (x : HCConfig G) :
    hcGibbs G lam x = lam ^ ((Finset.univ.filter (fun i : Fin n => x.val i = true)).card) /
      hcPartition G lam := by
  unfold hcGibbs hcRawWeight
  rw [Finset.prod_ite]
  simp

/-- Numeric labels only transport the mathematical law; they are not a runtime data structure. -/
noncomputable def hcGibbsCode (e : Fin N ≃ HCConfig G) (lam : ℝ) (i : Fin N) : ℝ :=
  hcGibbs G lam (e i)

theorem hcGibbsCode_pos (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) (i : Fin N) :
    0 < hcGibbsCode G e lam i := hcGibbs_pos G lam hlam (e i)

theorem hcGibbsCode_sum (e : Fin N ≃ HCConfig G) (lam : ℝ) (hlam : 0 < lam) :
    (∑ i : Fin N, hcGibbsCode G e lam i) = 1 := by
  unfold hcGibbsCode
  rw [e.sum_comp, hcGibbs_sum G lam hlam]

/-- A free pair has the context product times `1+lam`, with the same common normalization. -/
noncomputable def hcFreeContextWeight (lam : ℝ) (v : Fin n) (z : HCFreeContext G v) : ℝ :=
  (1 + lam) * hcOffVertexWeight lam v z.val.val / hcPartition G lam

/-- A blocked context carries exactly the weight of its legal, already empty local bit. -/
noncomputable def hcBlockedContextWeight (lam : ℝ) (v : Fin n) (z : HCBlockedContext G v) : ℝ :=
  hcRawWeight lam z.val.val / hcPartition G lam

theorem hcFreeContextWeight_pos (lam : ℝ) (hlam : 0 < lam) (v : Fin n)
    (z : HCFreeContext G v) : 0 < hcFreeContextWeight G lam v z := by
  apply div_pos _ (hcPartition_pos G lam hlam)
  exact mul_pos (by linarith) (hcOffVertexWeight_pos lam hlam v z.val.val)

theorem hcBlockedContextWeight_pos (lam : ℝ) (hlam : 0 < lam) (v : Fin n)
    (z : HCBlockedContext G v) : 0 < hcBlockedContextWeight G lam v z :=
  div_pos (hcRawWeight_pos lam hlam z.val.val) (hcPartition_pos G lam hlam)

/-- The Boolean raw coin and the finite local-source coin have identical orientation. -/
theorem hcHeatBathBitProbability_fin (lam : ℝ) (a : Fin 2) :
    hcHeatBathBitProbability lam (boolEquivFin2.symm a) =
      localBitProbability (hcFugacityProbability lam) a := by
  fin_cases a <;> simp [hcHeatBathBitProbability, localBitProbability]

/-- The actual normalized Gibbs weights have the local-source factorization. -/
theorem hcGibbs_localSplit (lam : ℝ) (hlam : 0 < lam) (v : Fin n)
    (s : Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState (HCFreeContext G v) (HCBlockedContext G v)) :
    hcGibbs G lam ((localSplit G v).symm s) =
      localStationaryWeight (hcFugacityProbability lam)
        (hcFreeContextWeight G lam v) (hcBlockedContextWeight G lam v) s := by
  rcases s with ⟨z, a⟩ | z
  · change hcRawWeight lam (Function.update z.val.val v (boolEquivFin2.symm a)) /
        hcPartition G lam = hcFreeContextWeight G lam v z *
          localBitProbability (hcFugacityProbability lam) a
    rw [hcRawWeight_normalized_update_heatBath lam (hcPartition G lam) hlam,
      hcHeatBathBitProbability_fin]
    unfold hcFreeContextWeight
    ring
  · rfl

/-- The actual one-vertex update in numeric labels; `b=1` is the occupation coin. -/
def hcSiteUpdate (e : Fin N ≃ HCConfig G) (v : Fin n) (b : Fin 2) (i : Fin N) : Fin N :=
  e.symm (hcUpdate G v (boolEquivFin2.symm b) (e i))

/-- The real pair kernel for one fixed vertex and the same shared Bernoulli coin. -/
noncomputable def hcSiteCoupling (e : Fin N ≃ HCConfig G) (lam : ℝ) (v : Fin n) :
    CouplingMatrix N :=
  grandKernel (localBitProbability (hcFugacityProbability lam)) (hcSiteUpdate G e v)

/-- The real single-copy heat-bath kernel for the selected vertex. -/
noncomputable def hcSiteMarginal (e : Fin N ≃ HCConfig G) (lam : ℝ) (v : Fin n) :
    Matrix (Fin N) (Fin N) ℝ :=
  grandMarginal (localBitProbability (hcFugacityProbability lam)) (hcSiteUpdate G e v)

/-- The Gibbs factorization transports through the actual legal-state equivalence. -/
theorem hcGibbsCode_eq_localEncodedWeight (e : Fin N ≃ HCConfig G)
    (lam : ℝ) (hlam : 0 < lam) (v : Fin n) :
    hcGibbsCode G e lam = localEncodedWeight (e.trans (localSplit G v))
      (hcFugacityProbability lam) (hcFreeContextWeight G lam v) (hcBlockedContextWeight G lam v) := by
  funext i
  have h := hcGibbs_localSplit G lam hlam v ((localSplit G v) (e i))
  simpa only [Equiv.symm_apply_apply, hcGibbsCode, localEncodedWeight, Equiv.trans_apply] using h

/-- This is the original raw graph update, not a new local reset substituted by hypothesis. -/
theorem hcSiteUpdate_eq_localEncodedUpdate (e : Fin N ≃ HCConfig G) (v : Fin n) :
    hcSiteUpdate G e v = localEncodedUpdate (e.trans (localSplit G v)) := by
  funext b i
  change e.symm (hcUpdate G v (boolEquivFin2.symm b) (e i)) =
    e.symm ((localSplit G v).symm (localClassicalUpdate b ((localSplit G v) (e i))))
  congr 1
  apply (localSplit G v).injective
  rw [Equiv.apply_symm_apply]
  exact localSplit_conjugates_hcUpdate G v b (e i)

theorem hcSiteCoupling_eq_localEncodedCoupling (e : Fin N ≃ HCConfig G)
    (lam : ℝ) (v : Fin n) :
    hcSiteCoupling G e lam v =
      localEncodedCoupling (e.trans (localSplit G v)) (hcFugacityProbability lam) := by
  unfold hcSiteCoupling localEncodedCoupling
  rw [hcSiteUpdate_eq_localEncodedUpdate]

/-- The same per-site source lift equals the physical local SWAP on every complex matrix. -/
theorem hcSiteLift_eq_localSwapMap (e : Fin N ≃ HCConfig G)
    (lam : ℝ) (hlam : 0 < lam) (v : Fin n) (A : Operator N) :
    couplingLift (hcGibbsCode G e lam) (hcSiteCoupling G e lam v) A =
      (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability lam))
        (A.submatrix (e.trans (localSplit G v)).symm (e.trans (localSplit G v)).symm)).submatrix
          (e.trans (localSplit G v)) (e.trans (localSplit G v)) := by
  rw [hcGibbsCode_eq_localEncodedWeight G e lam hlam v,
    hcSiteCoupling_eq_localEncodedCoupling]
  exact localEncodedLift_eq_localSwapMap _ _ _ _
    (hcFugacityProbability_pos lam hlam) (hcFugacityProbability_lt_one lam hlam)
    (hcFreeContextWeight_pos G lam hlam v) (hcBlockedContextWeight_pos G lam hlam v) A

/-- The real graph update has the original prepare-SWAP-discard realization after mathematical relabeling. -/
theorem hcSiteLift_physical (e : Fin N ≃ HCConfig G)
    (lam : ℝ) (hlam : 0 < lam) (v : Fin n) (A : Operator N) :
    let eLocal := e.trans (localSplit G v)
    let V := Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localConditionalSwap (F := HCFreeContext G v) (B := HCBlockedContext G v) *
      Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.prepareLocalEnvironment (F := HCFreeContext G v) (B := HCBlockedContext G v)
        (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment (hcFugacityProbability lam))
    couplingLift (hcGibbsCode G e lam) (hcSiteCoupling G e lam v) A =
      (Matrix.traceRight (V * A.submatrix eLocal.symm eLocal.symm * Vᴴ)).submatrix eLocal eLocal := by
  dsimp only
  rw [hcGibbsCode_eq_localEncodedWeight G e lam hlam v,
    hcSiteCoupling_eq_localEncodedCoupling]
  exact localEncodedLift_physical _ _ _ _
    (hcFugacityProbability_pos lam hlam) (hcFugacityProbability_lt_one lam hlam)
    (hcFreeContextWeight_pos G lam hlam v) (hcBlockedContextWeight_pos G lam hlam v) A

theorem hcSiteLift_completelyPositive (e : Fin N ≃ HCConfig G)
    (lam : ℝ) (hlam : 0 < lam) (v : Fin n) :
    CompletelyPositive (couplingLift (hcGibbsCode G e lam) (hcSiteCoupling G e lam v)) :=
  grandKernel_lift_completelyPositive _ _ _ (fun b =>
    (localBitProbability_pos _ (hcFugacityProbability_pos lam hlam)
      (hcFugacityProbability_lt_one lam hlam) b).le)

/-- The graph's per-site source map is TP by its actual physical realization. -/
theorem hcSiteLift_tracePreserving (e : Fin N ≃ HCConfig G)
    (lam : ℝ) (hlam : 0 < lam) (v : Fin n) :
    TracePreserving (couplingLift (hcGibbsCode G e lam) (hcSiteCoupling G e lam v)) := by
  rw [hcGibbsCode_eq_localEncodedWeight G e lam hlam v,
    hcSiteCoupling_eq_localEncodedCoupling]
  exact localEncodedLift_tracePreserving _ _ _ _
    (hcFugacityProbability_pos lam hlam) (hcFugacityProbability_lt_one lam hlam)
    (hcFreeContextWeight_pos G lam hlam v) (hcBlockedContextWeight_pos G lam hlam v)

/-- Testing TP on the scaled diagonal matrix unit recovers actual classical stationarity. -/
private theorem grand_stationary_of_lift_tp {R : Type} [Fintype R]
    (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i) (w : R → ℝ) (F : R → Fin N → Fin N)
    (htp : TracePreserving (couplingLift π (grandKernel w F))) : grandMarginal w F *ᵥ π = π := by
  funext a
  let A : Operator N := Matrix.diagonal (fun j => if j = a then (π j : ℂ) else 0)
  have hquot (j : Fin N) : A j j / stationaryWeight π j j = if j = a then (1 : ℂ) else 0 := by
    rw [stationaryWeight_diag π (fun i => (hπ i).le)]
    by_cases hja : j = a
    · subst j
      simp [A, ne_of_gt (hπ a)]
    · simp [A, hja]
  have hentry (i : Fin N) : couplingLift π (grandKernel w F) A i i =
      (π i : ℂ) * (grandMarginal w F a i : ℂ) := by
    rw [couplingLift_grandKernel_apply, stationaryWeight_diag π (fun i => (hπ i).le)]
    simp_rw [hquot]
    simp [grandMarginal, Complex.ofReal_sum, apply_ite Complex.ofReal, mul_ite, eq_comm]
  have htrace := htp A
  have hAtrace : Matrix.trace A = (π a : ℂ) := by simp [A]
  rw [hAtrace] at htrace
  simp only [Matrix.trace, Matrix.diag, hentry] at htrace
  have hreal : (∑ i : Fin N, π i * grandMarginal w F a i) = π a := by
    exact_mod_cast htrace
  simpa only [Matrix.mulVec, dotProduct, mul_comm] using hreal

/-- The actual one-site heat bath preserves the derived Gibbs law; stationarity is not assumed. -/
theorem hcSiteMarginal_stationary (e : Fin N ≃ HCConfig G)
    (lam : ℝ) (hlam : 0 < lam) (v : Fin n) :
    hcSiteMarginal G e lam v *ᵥ hcGibbsCode G e lam = hcGibbsCode G e lam :=
  grand_stationary_of_lift_tp _ (hcGibbsCode_pos G e lam hlam) _ _
    (hcSiteLift_tracePreserving G e lam hlam v)

/-- Actual graph-state source channel, with CP and TP already proved. -/
noncomputable def hcSiteChannel (e : Fin N ≃ HCConfig G)
    (lam : ℝ) (hlam : 0 < lam) (v : Fin n) : QuantumChannel N N where
  map := couplingLift (hcGibbsCode G e lam) (hcSiteCoupling G e lam v)
  completelyPositive := hcSiteLift_completelyPositive G e lam hlam v
  tracePreserving := hcSiteLift_tracePreserving G e lam hlam v

end QuantumAlgorithmResearch.CouplingWarmStart
