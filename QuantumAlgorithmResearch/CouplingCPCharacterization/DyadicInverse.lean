import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicBlock
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual native inverses, before literal lowering

Native Z, CZ and CCX are self-adjoint, although the literal positive-T/CCX
lowerings need not be their own syntactically reversed adjoint lists.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 1500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix

private theorem literal_selfadjoint {N : ℕ} (code : List FiniteGateCode)
    (hl : finiteWordLegal N code = true) (ha : finiteWordAdjoint code = code) :
    (finiteCodeWordMatrix N code)ᴴ = finiteCodeWordMatrix N code := by
  rw [← finiteWordMatrix_adjoint N code hl, ha]

/-- Reverse native phase instructions, keeping each positive native lowering. -/
def inversePhaseCode {N : ℕ} (c t : Fin N) (kind : Fin 4) : List FiniteGateCode :=
  match kind.val with
  | 0 => []
  | 1 => zCode c
  | 2 => [.cx c.val t.val] ++ czCode c t
  | _ => zCode c ++ [.cx c.val t.val] ++ czCode c t

theorem inversePhaseCode_matrix {N : ℕ} (c t : Fin N) (hct : c ≠ t) (kind : Fin 4) :
    finiteCodeWordMatrix N (inversePhaseCode c t kind) =
      (finiteCodeWordMatrix N (phaseCode c t kind))ᴴ := by
  have hctv : c.val ≠ t.val := fun h => hct (Fin.ext h)
  have hz : (finiteCodeWordMatrix N (zCode c))ᴴ = finiteCodeWordMatrix N (zCode c) := by
    rw [zCode_matrix, wireGate_conjTranspose]
    congr 1
    ext a b
    cases a <;> cases b <;> simp [PauliZ]
  have hcz : (finiteCodeWordMatrix N (czCode c t))ᴴ = finiteCodeWordMatrix N (czCode c t) :=
    literal_selfadjoint _
      (by simp [czCode, finiteWordLegal, finiteCodeLegal, c.isLt, t.isLt, hctv]) rfl
  have hcx : (finiteCodeWordMatrix N [.cx c.val t.val])ᴴ =
      finiteCodeWordMatrix N [.cx c.val t.val] :=
    literal_selfadjoint _ (by simp [finiteWordLegal, finiteCodeLegal, c.isLt, t.isLt, hctv]) rfl
  fin_cases kind <;>
    simp only [inversePhaseCode, phaseCode, finiteWordMatrix_append,
      Matrix.conjTranspose_mul, hz, hcz, hcx, Matrix.mul_assoc]
  simp [finiteCodeWordMatrix]

theorem inversePhaseCode_legal {N : ℕ} (c t : Fin N) (hct : c ≠ t) (kind : Fin 4) :
    finiteWordLegal N (inversePhaseCode c t kind) = true := by
  have hctv : c.val ≠ t.val := fun h => hct (Fin.ext h)
  fin_cases kind <;>
    simp [inversePhaseCode, zCode, czCode, finiteWordLegal, finiteCodeLegal, c.isLt, t.isLt, hctv]

theorem inversePhaseCode_length {N : ℕ} (c t : Fin N) (kind : Fin 4) :
    (inversePhaseCode c t kind).length = phaseCost kind := by
  fin_cases kind <;> rfl

/-- Reversing the actual native uncompute re-emits the original compute. -/
def inverseSignedIntervalCode {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (lo hi : ℕ) (kind : Fin 4) : List FiniteGateCode :=
  if kind.val = 0 ∨ lo = hi then [] else
    intervalCompute label flag ws lo hi ++ inversePhaseCode flag target kind ++
      intervalUncompute label flag ws lo hi

theorem inverseSignedIntervalCode_matrix {q N : ℕ} (label : Fin q → Fin N)
    (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (lo hi : ℕ) (kind : Fin 4) :
    finiteCodeWordMatrix N (inverseSignedIntervalCode label flag target ws lo hi kind) =
      (finiteCodeWordMatrix N (signedIntervalCode label flag target ws lo hi kind))ᴴ := by
  have hft : flag ≠ target := by intro h; subst flag; exact hd.notMem (by simp)
  have hu : finiteCodeWordMatrix N (intervalUncompute label flag ws lo hi) =
      (finiteCodeWordMatrix N (intervalCompute label flag ws lo hi))ᴴ := by
    simp only [intervalUncompute, intervalCompute, finiteWordMatrix_append,
      inverseComparatorCode_matrix label flag ws hd.of_cons hw, Matrix.conjTranspose_mul]
  unfold inverseSignedIntervalCode signedIntervalCode
  split
  · simp [finiteCodeWordMatrix]
  · simp only [finiteWordMatrix_append, hu, inversePhaseCode_matrix flag target hft,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem inverseSignedIntervalCode_legal {q N : ℕ} (label : Fin q → Fin N)
    (flag target : Fin N) (ws : List (Fin N))
    (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (lo hi : ℕ) (kind : Fin 4) :
    finiteWordLegal N (inverseSignedIntervalCode label flag target ws lo hi kind) = true := by
  have hft : flag ≠ target := by intro h; subst flag; exact hd.notMem (by simp)
  have hh := comparatorCode_legal label flag ws hd.of_cons hw hi
  have hl := comparatorCode_legal label flag ws hd.of_cons hw lo
  have ih := inverseComparatorCode_legal label flag ws hd.of_cons hw hi
  have il := inverseComparatorCode_legal label flag ws hd.of_cons hw lo
  have hp := inversePhaseCode_legal flag target hft kind
  unfold inverseSignedIntervalCode
  split
  · rfl
  · simpa only [intervalCompute, intervalUncompute, finiteWordLegal, List.all_append,
      Bool.and_eq_true] using And.intro (And.intro (And.intro hh hl) hp) (And.intro il ih)

theorem inverseSignedIntervalCode_length {q N : ℕ} (label : Fin q → Fin N)
    (flag target : Fin N) (ws : List (Fin N)) (hw : q - 1 ≤ ws.length)
    (lo hi : ℕ) (kind : Fin 4) :
    (inverseSignedIntervalCode label flag target ws lo hi kind).length =
      signedIntervalCost label lo hi kind := by
  unfold inverseSignedIntervalCode signedIntervalCost
  split
  · rfl
  · simp only [intervalCompute, intervalUncompute, List.length_append,
      comparatorCode_length label flag ws hw, inverseComparatorCode_length label flag ws hw,
      inversePhaseCode_length]
    omega

def inverseSelectCode {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (e₀ e₁ e₂ e₃ : ℕ) : List FiniteGateCode :=
  inverseSignedIntervalCode label flag target ws e₂ e₃ 3 ++
    inverseSignedIntervalCode label flag target ws e₁ e₂ 2 ++
      inverseSignedIntervalCode label flag target ws e₀ e₁ 1

theorem inverseSelectCode_matrix {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ e₃ : ℕ) :
    finiteCodeWordMatrix N (inverseSelectCode label flag target ws e₀ e₁ e₂ e₃) =
      (finiteCodeWordMatrix N (selectCode label flag target ws e₀ e₁ e₂ e₃))ᴴ := by
  simp only [inverseSelectCode, selectCode, finiteWordMatrix_append,
    inverseSignedIntervalCode_matrix label flag target ws hd hw, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem inverseSelectCode_legal {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ e₃ : ℕ) :
    finiteWordLegal N (inverseSelectCode label flag target ws e₀ e₁ e₂ e₃) = true := by
  have h1 := inverseSignedIntervalCode_legal label flag target ws hd hw e₀ e₁ 1
  have h2 := inverseSignedIntervalCode_legal label flag target ws hd hw e₁ e₂ 2
  have h3 := inverseSignedIntervalCode_legal label flag target ws hd hw e₂ e₃ 3
  simpa only [inverseSelectCode, finiteWordLegal, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro h3 h2) h1

theorem inverseSelectCode_length {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ e₃ : ℕ) :
    (inverseSelectCode label flag target ws e₀ e₁ e₂ e₃).length =
      selectCost label e₀ e₁ e₂ e₃ := by
  simp only [inverseSelectCode, List.length_append,
    inverseSignedIntervalCode_length label flag target ws hw, selectCost]
  omega

/-- Reverse the native H order too, rather than silently using its commutation. -/
def inverseBlockCode {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (e₀ e₁ e₂ : ℕ) : List FiniteGateCode :=
  (labelFairWord label).reverse ++ inverseSelectCode label flag target ws e₀ e₁ e₂ (2 ^ q) ++
    (labelFairWord label).reverse

theorem inverseBlockCode_matrix {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ) :
    finiteCodeWordMatrix N (inverseBlockCode label flag target ws e₀ e₁ e₂) =
      (finiteCodeWordMatrix N (blockCode label flag target ws e₀ e₁ e₂))ᴴ := by
  have hh : (labelFairWord label).reverse = finiteWordAdjoint (labelFairWord label) := by
    simp [labelFairWord, finiteWordAdjoint, List.map_map, List.map_reverse, finiteCodeAdjoint]
  simp only [inverseBlockCode, blockCode, finiteWordMatrix_append, hh,
    finiteWordMatrix_adjoint N _ (labelFairWord_legal label),
    inverseSelectCode_matrix label flag target ws hd hw, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem inverseBlockCode_legal {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hd : (target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ) :
    finiteWordLegal N (inverseBlockCode label flag target ws e₀ e₁ e₂) = true := by
  have hh : finiteWordLegal N (labelFairWord label).reverse = true := by
    simpa only [finiteWordLegal, List.all_reverse] using labelFairWord_legal label
  have hs := inverseSelectCode_legal label flag target ws hd hw e₀ e₁ e₂ (2 ^ q)
  simpa only [inverseBlockCode, finiteWordLegal, List.all_append, Bool.and_eq_true] using
    And.intro (And.intro hh hs) hh

theorem inverseBlockCode_length {q N : ℕ} (label : Fin q → Fin N) (flag target : Fin N)
    (ws : List (Fin N)) (hw : q - 1 ≤ ws.length) (e₀ e₁ e₂ : ℕ) :
    (inverseBlockCode label flag target ws e₀ e₁ e₂).length =
      2 * q + selectCost label e₀ e₁ e₂ (2 ^ q) := by
  simp only [inverseBlockCode, List.length_append, List.length_reverse, labelFairWord_length,
    inverseSelectCode_length label flag target ws hw]
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
