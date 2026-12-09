import QuantumAlgorithmResearch.CouplingCPCharacterization.SiteWord
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Actual neighbour compute/uncompute on all coherent clean site columns -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 16384
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open LocalRecipe
open Matrix
open scoped BigOperators Classical

private theorem applyGate_sum {I J : Type*} [Fintype I] [Fintype J]
    (U : Matrix I I ℂ) (ψ : J → Qatlib.Foundations.PureStateMath.QState I) : ApplyGate U (∑ j, ψ j) = ∑ j, ApplyGate U (ψ j) := by
  change U *ᵥ (∑ j, ψ j) = ∑ j, U *ᵥ ψ j
  rw [Matrix.mulVec_sum]

private theorem three_word_action (N : ℕ) (pre core post : List FiniteGateCode) (ψ : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    ApplyGate (finiteCodeWordMatrix N (pre ++ core ++ post)) ψ =
      ApplyGate (finiteCodeWordMatrix N post)
        (ApplyGate (finiteCodeWordMatrix N core) (ApplyGate (finiteCodeWordMatrix N pre) ψ)) := by
  rw [finiteWordMatrix_append, finiteWordMatrix_append, applyGate_mul, applyGate_mul]

theorem site_prefix_column {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (cs ws : List (Fin N)) (hd : (wire 5 :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length)
    (hcs : ∀ c ∈ cs, c ∉ Set.range wire)
    (hsep : ∀ w ∈ ws, ∀ i : Fin 9, i.val < 6 → w ≠ wire i)
    (outside : Reg N) (hc : ∀ w ∈ ws, outside w = false)
    (a : Fin 4) (hcontext : cs.all outside = contextFree a) :
    ApplyGate (finiteCodeWordMatrix N (multiX (wire 5) cs ws)) (Qatlib.Foundations.PureStateMath.Ket (siteEntry wire outside a)) =
      Qatlib.Foundations.PureStateMath.Ket (embed wire outside (input a)) := by
  have hclean := embedded_work_zero wire hinj outside ws hsep hc false (contextSpin a) 0
  have hact := multiX_action (wire 5) cs ws hd hw (siteEntry wire outside a) hclean
  have hflag : siteEntry wire outside a (wire 5) = false := by
    rw [siteEntry, embed_on wire hinj]
    rfl
  have hall : cs.all (siteEntry wire outside a) = contextFree a :=
    (all_embed_off wire outside cs hcs _).trans hcontext
  rw [hflag, hall, Bool.false_xor] at hact
  dsimp only [siteEntry] at hact
  rw [← embed_update wire hinj, basis_update_flag] at hact
  exact hact

/-- Every local output column feeds the genuine paid inverse with clean
work and unchanged neighbour controls. The flag is derived to return to 0. -/
theorem site_inverse_column {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (cs ws : List (Fin N)) (hd : (wire 5 :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length)
    (hcs : ∀ c ∈ cs, c ∉ Set.range wire)
    (hsep : ∀ w ∈ ws, ∀ i : Fin 9, i.val < 6 → w ≠ wire i)
    (outside : Reg N) (hc : ∀ w ∈ ws, outside w = false)
    (a : Fin 4) (hcontext : cs.all outside = contextFree a) (j : Fin 3) (r : Fin 8) :
    ApplyGate (finiteCodeWordMatrix N (finiteWordAdjoint (multiX (wire 5) cs ws)))
        (Qatlib.Foundations.PureStateMath.Ket (embed wire outside (basis (contextFree a) j r))) =
      Qatlib.Foundations.PureStateMath.Ket (embed wire outside (basis false j r)) := by
  have hclean := embedded_work_zero wire hinj outside ws hsep hc (contextFree a) j r
  have hact := multiX_paid_inverse_action (wire 5) cs ws hd hw _ hclean
  have hflag : embed wire outside (basis (contextFree a) j r) (wire 5) = contextFree a := by
    rw [embed_on wire hinj]
    rfl
  rw [hflag, all_embed_off wire outside cs hcs, hcontext, Bool.xor_self] at hact
  rw [← embed_update wire hinj, basis_update_flag] at hact
  exact hact

/-- Complete literal site-word columns: the neighbour flag is computed,
used coherently, and actually uncomputed, with the same common phase. -/
theorem siteWord_columns {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (cs ws : List (Fin N)) (hd : (wire 5 :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length)
    (hcs : ∀ c ∈ cs, c ∉ Set.range wire)
    (hsep : ∀ w ∈ ws, ∀ i : Fin 9, i.val < 6 → w ≠ wire i)
    (outside : Reg N) (hc : ∀ w ∈ ws, outside w = false)
    (a : Fin 4) (hcontext : cs.all outside = contextFree a) :
    Run 1 (finiteCodeCircuit N (siteWord wire cs ws)) (Qatlib.Foundations.PureStateMath.Ket (siteEntry wire outside a)) =
      commonPhase • siteTarget wire outside a := by
  have hp := site_prefix_column wire hinj cs ws hd hw hcs hsep outside hc a hcontext
  have hl := columns_common_phase wire hinj outside a
  rw [finite_phase_word_run] at hl
  rw [finite_phase_word_run]
  refine (three_word_action N (multiX (wire 5) cs ws) (LocalRecipe.word wire)
    (finiteWordAdjoint (multiX (wire 5) cs ws)) _).trans ?_
  have hmid := (congrArg (ApplyGate (finiteCodeWordMatrix N (LocalRecipe.word wire))) hp).trans hl
  refine (congrArg (ApplyGate (finiteCodeWordMatrix N
    (finiteWordAdjoint (multiX (wire 5) cs ws)))) hmid).trans ?_
  rw [reflectionApplyGate_smul]
  apply congrArg (fun ψ => commonPhase • ψ)
  unfold target siteTarget
  simp_rw [applyGate_sum, reflectionApplyGate_smul,
    site_inverse_column wire hinj cs ws hd hw hcs hsep outside hc a hcontext]

/-- No neighbour/free-context measurement is inserted. This uses the same
actual U on arbitrary outside ket/bra and possibly different legal contexts. -/
theorem siteWord_matrixUnit {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (cs ws : List (Fin N)) (hd : (wire 5 :: (cs ++ ws)).Nodup) (hw : cs.length - 1 ≤ ws.length)
    (hcs : ∀ c ∈ cs, c ∉ Set.range wire)
    (hsep : ∀ w ∈ ws, ∀ i : Fin 9, i.val < 6 → w ≠ wire i)
    (outside outside' : Reg N) (hc : ∀ w ∈ ws, outside w = false)
    (hc' : ∀ w ∈ ws, outside' w = false)
    (a b : Fin 4) (ha : cs.all outside = contextFree a) (hb : cs.all outside' = contextFree b) :
    let e := bitVecEquiv N
    let U := relabelGate e (finiteCodeWordMatrix N (siteWord wire cs ws))
    U * Matrix.single (e (siteEntry wire outside a)) (e (siteEntry wire outside' b)) 1 * U.conjTranspose =
      labelPair (siteTarget wire outside a) (siteTarget wire outside' b) := by
  dsimp only
  rw [← labelPair_ket, labelPair_conjugate]
  have hx := siteWord_columns wire hinj cs ws hd hw hcs hsep outside hc a ha
  have hy := siteWord_columns wire hinj cs ws hd hw hcs hsep outside' hc' b hb
  rw [finite_phase_word_run] at hx hy
  rw [hx, hy, labelPair_smul, commonPhase_amplitudes.1, one_smul]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
