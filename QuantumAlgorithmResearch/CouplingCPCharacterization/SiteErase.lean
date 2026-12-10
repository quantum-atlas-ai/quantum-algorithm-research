import QuantumAlgorithmResearch.CouplingCPCharacterization.SiteSemantics
import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelRetrySemantics
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # The actual measured/reset environment of a complete site word -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open LocalRecipe
open Matrix
open scoped BigOperators Classical

def siteEnvironment {N : ℕ} (wire : Fin 9 → Fin N) : List (Fin N) := [wire 2, wire 3, wire 4]

private theorem environment_nodup {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire) :
    (siteEnvironment wire).Nodup := by
  simpa only [siteEnvironment,List.map_cons,List.map_nil] using
    (List.Nodup.map hinj (by decide : ([2, 3, 4] : List (Fin 9)).Nodup))

private theorem environment_history {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside : Reg N) (j : Fin 3) (r : Fin 8) :
    labelBitHistory (siteEnvironment wire) (embed wire outside (basis false j r)) =
      labelNumberHistory 3 r := by
  simp [labelBitHistory, siteEnvironment, labelReadWire, embed_on wire hinj, basis, labelNumberHistory]
  fin_cases r <;> decide

private theorem environment_cleared {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside : Reg N) (j : Fin 3) (r : Fin 8) :
    labelCleared (siteEnvironment wire) (embed wire outside (basis false j r)) =
      embed wire outside (basis false j 0) := by
  funext w
  by_cases hw : w ∈ Set.range wire
  · obtain ⟨i, rfl⟩ := hw
    simp only [labelCleared, siteEnvironment, List.mem_cons, List.not_mem_nil, or_false,
      hinj.eq_iff, embed_on wire hinj]
    fin_cases i <;> simp [basis]
  · have he : w ∉ siteEnvironment wire := by
      simp only [siteEnvironment, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hw ⟨2, h.symm⟩, fun h => hw ⟨3, h.symm⟩, fun h => hw ⟨4, h.symm⟩⟩
    rw [labelCleared, if_neg he, embed_off wire outside _ w hw, embed_off wire outside _ w hw]

private theorem pair_smul_cross {N : ℕ} (c d : ℂ) (u v : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    labelPair (c • u) (d • v) = (c * star d) • labelPair u v := by
  ext a b
  simp only [labelPair, Matrix.vecMulVec_apply, relabelState_apply,
    Pi.smul_apply, smul_eq_mul, star_mul, Matrix.smul_apply]
  ring

/-- Prescribed local Kraus column with the physical environment and flag clean. -/
noncomputable def siteKrausColumn {N : ℕ} (wire : Fin 9 → Fin N) (outside : Reg N)
    (a : Fin 4) (r : Fin 8) : Qatlib.Foundations.PureStateMath.QState (Reg N) :=
  ∑ j : Fin 3, (positiveAmplitude a j r : ℂ) • Qatlib.Foundations.PureStateMath.Ket (embed wire outside (basis false j 0))

/-- Summing every actual environment leaf gives the shared-environment Kraus
pair. Distinct measured labels vanish; no fine history is dropped by hand. -/
theorem siteTarget_erasure {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside outside' : Reg N) (a b : Fin 4) :
    (labelEraseChannel (siteEnvironment wire)).map
      (labelPair (siteTarget wire outside a) (siteTarget wire outside' b)) =
        ∑ r : Fin 8, labelPair (siteKrausColumn wire outside a r) (siteKrausColumn wire outside' b r) := by
  let raw (o : Reg N) (c : Fin 4) (r : Fin 8) : Qatlib.Foundations.PureStateMath.QState (Reg N) :=
    ∑ j : Fin 3, (positiveAmplitude c j r : ℂ) • Qatlib.Foundations.PureStateMath.Ket (embed wire o (basis false j r))
  have hterm (r s : Fin 8) (j k : Fin 3) :
      (labelEraseChannel (siteEnvironment wire)).map
        (labelPair ((positiveAmplitude a j r : ℂ) • Qatlib.Foundations.PureStateMath.Ket (embed wire outside (basis false j r)))
          ((positiveAmplitude b k s : ℂ) • Qatlib.Foundations.PureStateMath.Ket (embed wire outside' (basis false k s)))) =
      if r = s then
        labelPair ((positiveAmplitude a j r : ℂ) • Qatlib.Foundations.PureStateMath.Ket (embed wire outside (basis false j 0)))
          ((positiveAmplitude b k s : ℂ) • Qatlib.Foundations.PureStateMath.Ket (embed wire outside' (basis false k 0))) else 0 := by
    rw [pair_smul_cross, labelPair_ket, map_smul,
      labelEraseChannel_matrixUnit _ (environment_nodup wire hinj),
      environment_history wire hinj, environment_history wire hinj,
      environment_cleared wire hinj, environment_cleared wire hinj]
    simp only [(labelNumberHistory_injective 3).eq_iff]
    by_cases h : r = s
    · simp only [h, if_true, pair_smul_cross, labelPair_ket]
    · simp only [h, if_false, smul_zero]
  have hraw (r s : Fin 8) :
      (labelEraseChannel (siteEnvironment wire)).map (labelPair (raw outside a r) (raw outside' b s)) =
        if r = s then labelPair (siteKrausColumn wire outside a r) (siteKrausColumn wire outside' b s) else 0 := by
    unfold raw
    rw [labelPair_sum, map_sum]
    simp only [map_sum]
    simp_rw [hterm]
    by_cases h : r = s
    · simp only [h, if_true]
      exact (labelPair_sum _ _).symm
    · simp [h]
  have hx : siteTarget wire outside a = ∑ r : Fin 8, raw outside a r := Finset.sum_comm
  have hy : siteTarget wire outside' b = ∑ s : Fin 8, raw outside' b s := Finset.sum_comm
  rw [hx, hy, labelPair_sum, map_sum]
  simp only [map_sum]
  simp_rw [hraw]
  simp

noncomputable def siteErasedProgram {N : ℕ} (wire : Fin 9 → Fin N) (cs ws : List (Fin N)) :
    ObservedCircuit (Reg N) :=
  labelPrepend (siteWord wire cs ws) (labelErase (siteEnvironment wire) (.halt true))

theorem siteErasedProgram_wellFormed {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (cs ws : List (Fin N)) (hd : (wire 5 :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length) :
    observedWellFormed (siteErasedProgram wire cs ws) :=
  labelPrepend_wellFormed _ _ (siteWord_legal wire hinj cs ws hd hw)
    (labelErase_wellFormed _ _ True.intro)

noncomputable def siteErasedChannel {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (cs ws : List (Fin N)) (hd : (wire 5 :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length) :
    QuantumChannel (2 ^ N) (2 ^ N) :=
  (observedInstrument 1 (by simp) (relabelObserved (bitVecEquiv N) (siteErasedProgram wire cs ws))
    (relabelObserved_wellFormed _ _ (siteErasedProgram_wellFormed wire hinj cs ws hd hw))).forget

/-- Actual complete CPTP site channel, with neighbour flag uncomputed and
all eight measured/reset environment histories retained on the same raw pair. -/
theorem siteErasedChannel_matrixUnit {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (cs ws : List (Fin N)) (hd : (wire 5 :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length)
    (hcs : ∀ c ∈ cs, c ∉ Set.range wire)
    (hsep : ∀ w ∈ ws, ∀ i : Fin 9, i.val < 6 → w ≠ wire i)
    (outside outside' : Reg N) (hc : ∀ w ∈ ws, outside w = false)
    (hc' : ∀ w ∈ ws, outside' w = false)
    (a b : Fin 4) (ha : cs.all outside = contextFree a) (hb : cs.all outside' = contextFree b) :
    let e := bitVecEquiv N
    (siteErasedChannel wire hinj cs ws hd hw).map
        (Matrix.single (e (siteEntry wire outside a)) (e (siteEntry wire outside' b)) 1) =
      ∑ r : Fin 8, labelPair (siteKrausColumn wire outside a r) (siteKrausColumn wire outside' b r) := by
  change labelQuantumMap (siteErasedProgram wire cs ws) _ = _
  rw [siteErasedProgram, labelQuantumMap_prepend, labelQuantumMap_erase, labelQuantumMap_halt,
    siteWord_matrixUnit wire hinj cs ws hd hw hcs hsep outside outside' hc hc' a b ha hb,
    siteTarget_erasure wire hinj outside outside' a b]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
