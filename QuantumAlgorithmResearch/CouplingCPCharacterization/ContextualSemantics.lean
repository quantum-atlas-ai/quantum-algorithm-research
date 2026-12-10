import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualColumns
import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualEncoding
import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualTransport
import QuantumAlgorithmResearch.CouplingCPCharacterization.GibbsEdgeSource
import QuantumAlgorithmResearch.CouplingCPCharacterization.ObservedMapLaws
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Exact raw-matrix semantics of the actual ideal contextual program

The input-label projector and both environment measurements/resets remain the
actual observed constructors. Their eight branches are kept in measurement
order; the environment index is low bit plus twice the high bit.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

open Matrix FixedWord

open scoped BigOperators Classical

private def siteBit (s : Fin 2) : Bool := decide (s ≠ 0)
private def envIndex (a b : Fin 2) : Fin 4 := ⟨a.val + 2 * b.val, by omega⟩

private noncomputable def wireProjector (w : Fin 11) (o : Fin 2) :
    Matrix (Reg 11) (Reg 11) ℂ :=
  Projector (Finset.univ.filter (fun x => readWire w x = o))

private noncomputable def resetGate (w : Fin 11) (o : Fin 2) :
    Matrix (Reg 11) (Reg 11) ℂ :=
  if o = 0 then 1 else wireGate 11 w PauliX

private noncomputable def envBranch (a b : Fin 2) : Matrix (Reg 11) (Reg 11) ℂ :=
  resetGate 6 b * wireProjector 6 b * resetGate 5 a * wireProjector 5 a

private noncomputable def physicalBranch (s a b : Fin 2) : Matrix (Reg 11) (Reg 11) ℂ :=
  envBranch a b * idealPrefix (siteBit s) * wireProjector 4 s

/-- The eight logical branch operators preserve pure output-label coherence. -/
noncomputable def logicalKraus (site : Bool) (r : Fin 4) : Matrix Logical Logical ℂ :=
  fun x a => if a.2 = site then GibbsEdge.kraus site r x.1 a.1 / (Real.sqrt 2 : ℂ) else 0

private theorem projector_basis (w : Fin 11) (o : Fin 2) (v : Reg 11) :
    ApplyGate (wireProjector w o) (Qatlib.Foundations.PureStateMath.Ket v) = if readWire w v = o then Qatlib.Foundations.PureStateMath.Ket v else 0 := by
  change Collapse (Qatlib.Foundations.PureStateMath.Ket v) (Finset.univ.filter (fun x => readWire w x = o)) = _
  funext p
  rw [collapse_apply]
  by_cases h : p = v
  · subst p
    by_cases hv : readWire w v = o <;> simp [Qatlib.Foundations.PureStateMath.Ket, hv]
  · by_cases hv : readWire w v = o <;> simp [Qatlib.Foundations.PureStateMath.Ket, h, hv]

private theorem x_basis (w : Fin 11) (v : Reg 11) :
    ApplyGate (wireGate 11 w PauliX) (Qatlib.Foundations.PureStateMath.Ket v) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update v w (!(v w))) := by
  rw [applyGate_wireGate_ket]
  cases h : v w <;> simp [PauliX, permMatrix]

private def flipLow (r : Fin 4) : Fin 4 := ![1, 0, 3, 2] r
private def flipHigh (r : Fin 4) : Fin 4 := ![2, 3, 0, 1] r

private theorem encode_flip_low (x : GibbsEdge.State) (l : Bool) (r : Fin 4) :
    Function.update (encode x l r) 5 (!(encode x l r 5)) = encode x l (flipLow r) := by
  funext w
  fin_cases w <;> fin_cases r <;> rfl

private theorem encode_flip_high (x : GibbsEdge.State) (l : Bool) (r : Fin 4) :
    Function.update (encode x l r) 6 (!(encode x l r 6)) = encode x l (flipHigh r) := by
  funext w
  fin_cases w <;> fin_cases r <;> rfl

private theorem read_encode_low (x : GibbsEdge.State) (l : Bool) (r : Fin 4) :
    readWire 5 (encode x l r) = if decide (r.val % 2 = 1) then 1 else 0 := rfl
private theorem read_encode_high (x : GibbsEdge.State) (l : Bool) (r : Fin 4) :
    readWire 6 (encode x l r) = if decide (2 ≤ r.val) then 1 else 0 := rfl
private theorem read_encode_label (x : GibbsEdge.State) (l : Bool) (r : Fin 4) :
    readWire 4 (encode x l r) = if l then 1 else 0 := rfl

private theorem apply_zero (U : Matrix (Reg 11) (Reg 11) ℂ) : ApplyGate U 0 = 0 := by
  exact Matrix.mulVec_zero U

private theorem envBranch_basis (a b : Fin 2) (x : GibbsEdge.State) (l : Bool) (r : Fin 4) :
    ApplyGate (envBranch a b) (Qatlib.Foundations.PureStateMath.Ket (encode x l r)) =
      if r = envIndex a b then Qatlib.Foundations.PureStateMath.Ket (encode x l 0) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases r <;>
    simp [envBranch, resetGate, applyGate_mul, projector_basis,
      apply_zero, x_basis, encode_flip_low, encode_flip_high,
      read_encode_low, read_encode_high, flipLow, flipHigh, envIndex, Fin.ext_iff]

private theorem branch_basis (s a b : Fin 2) (q : Logical) :
    ApplyGate (physicalBranch s a b) (Qatlib.Foundations.PureStateMath.Ket (encode q.1 q.2 0)) =
      ∑ x : GibbsEdge.State, ∑ l : Bool,
        logicalKraus (siteBit s) (envIndex a b) (x,l) q • Qatlib.Foundations.PureStateMath.Ket (encode x l 0) := by
  obtain ⟨q, k⟩ := q
  have hlabel : (if k then (1 : Fin 2) else 0) = s ↔ k = siteBit s := by
    cases k <;> fin_cases s <;> decide
  rw [physicalBranch, applyGate_mul, applyGate_mul, projector_basis, read_encode_label]
  by_cases hk : k = siteBit s
  · rw [if_pos (hlabel.mpr hk)]
    subst k
    rw [contextual_columns]
    simp only [ApplyGate, Matrix.mulVec_sum, Matrix.mulVec_smul]
    change (∑ x : GibbsEdge.State, ∑ r : Fin 4, ∑ l : Bool,
      (GibbsEdge.kraus (siteBit s) r x q / (Real.sqrt 2 : ℂ)) •
        ApplyGate (envBranch a b) (Qatlib.Foundations.PureStateMath.Ket (encode x l r))) = _
    simp [envBranch_basis, logicalKraus, smul_ite]
  · rw [if_neg (fun h => hk (hlabel.mp h)), apply_zero, apply_zero]
    simp [logicalKraus, hk]

private theorem branch_embedding (s a b : Fin 2) :
    relabelGate (bitVecEquiv 11) (physicalBranch s a b) * embedding =
      embedding * logicalKraus (siteBit s) (envIndex a b) := by
  ext p q
  have h := congrFun (branch_basis s a b q) ((bitVecEquiv 11).symm p)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  have hcol : (relabelGate (bitVecEquiv 11) (physicalBranch s a b) * embedding) p q =
      ApplyGate (physicalBranch s a b) (Qatlib.Foundations.PureStateMath.Ket (encode q.1 q.2 0))
        ((bitVecEquiv 11).symm p) := by
    simp [Matrix.mul_apply, embedding, relabelGate, ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  rw [hcol, h]
  simp [Matrix.mul_apply, embedding, Qatlib.Foundations.PureStateMath.Ket, Fintype.sum_prod_type,
    Equiv.symm_apply_eq, mul_comm]

private theorem projector_relabel (w : Fin 11) (o : Fin 2) :
    Projector (Finset.univ.filter (fun i : Fin 2048 => readWire w ((bitVecEquiv 11).symm i) = o)) =
      relabelGate (bitVecEquiv 11) (wireProjector w o) := by
  ext p q
  by_cases h : p = q
  · subst q
    simp [Projector, wireProjector, relabelGate]
  · have h' : (bitVecEquiv 11).symm p ≠ (bitVecEquiv 11).symm q :=
      fun he => h ((bitVecEquiv 11).symm.injective he)
    simp [Projector, wireProjector, relabelGate, h, h']

private theorem programMap_halt (A : Operator 2048) : programMap (.halt true) A = A :=
  leafMap_halt true A

private theorem programMap_reset (w : Fin 11) (o : Fin 2)
    (p : ObservedCircuit (Reg 11)) (A : Operator 2048) :
    programMap (resetMeasured w.val o p) A = programMap p
      (relabelGate (bitVecEquiv 11) (resetGate w o) * A *
        (relabelGate (bitVecEquiv 11) (resetGate w o)).conjTranspose) := by
  by_cases ho : o = 0
  · simp [resetMeasured, resetGate, ho, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_one]
  · simp only [resetMeasured, ho, if_false, prependWord, List.foldr_cons, List.foldr_nil,
      programMap_gate, resetGate]
    simp [finiteCodeMatrix, w.isLt]

private theorem reset_five (o : Fin 2) (p : ObservedCircuit (Reg 11)) (A : Operator 2048) :
    programMap (resetMeasured 5 o p) A = programMap p
      (relabelGate (bitVecEquiv 11) (resetGate 5 o) * A *
        (relabelGate (bitVecEquiv 11) (resetGate 5 o)).conjTranspose) :=
  programMap_reset 5 o p A

private theorem reset_six (o : Fin 2) (p : ObservedCircuit (Reg 11)) (A : Operator 2048) :
    programMap (resetMeasured 6 o p) A = programMap p
      (relabelGate (bitVecEquiv 11) (resetGate 6 o) * A *
        (relabelGate (bitVecEquiv 11) (resetGate 6 o)).conjTranspose) :=
  programMap_reset 6 o p A

private theorem programMap_ideal_branches (A : Operator 2048) :
    programMap idealProgram A = ∑ s : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
      relabelGate (bitVecEquiv 11) (physicalBranch s a b) * A *
        (relabelGate (bitVecEquiv 11) (physicalBranch s a b)).conjTranspose := by
  simp only [idealProgram, programMap_measure, programMap_gate, eraseEnvironment,
    reset_five, reset_six, programMap_halt, projector_relabel]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [physicalBranch, envBranch, siteBit, Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel.relabelGate_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem sqrt2_square : (Real.sqrt 2 : ℂ)^2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem divided_conjugation (u v w : ℂ) :
    (u / (Real.sqrt 2 : ℂ)) * v * star (w / (Real.sqrt 2 : ℂ)) =
      (u * v * star w) / 2 := by
  rw [star_div₀]
  simp only [RCLike.star_def, Complex.conj_ofReal, div_eq_mul_inv]
  ring_nf
  rw [_root_.inv_pow, sqrt2_square]
  ring

private def inputBlock (A : Matrix Logical Logical ℂ) (site : Bool) : Operator 5 :=
  Matrix.of fun a b => A (a,site) (b,site)

private theorem logical_conjugation_entry (site : Bool) (r : Fin 4)
    (A : Matrix Logical Logical ℂ) (x y : Logical) :
    (logicalKraus site r * A * (logicalKraus site r).conjTranspose) x y =
      (GibbsEdge.kraus site r * inputBlock A site *
        (GibbsEdge.kraus site r).conjTranspose) x.1 y.1 / 2 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    inputBlock, Matrix.of_apply]
  simp_rw [Finset.sum_mul]
  cases site <;>
    simp only [logicalKraus, Fintype.sum_bool, Bool.true_eq_false, Bool.false_eq_true,
      if_true, if_false, zero_mul, mul_zero, star_zero, Finset.sum_const_zero, add_zero, zero_add] <;>
    simp_rw [divided_conjugation, ← Finset.sum_div]

private theorem logical_source (A : Matrix Logical Logical ℂ) :
    (∑ site : Bool, ∑ r : Fin 4,
      logicalKraus site r * A * (logicalKraus site r).conjTranspose) = taggedWeightedLift A := by
  ext x y
  simp only [Matrix.sum_apply, logical_conjugation_entry]
  simp_rw [← Finset.sum_div]
  have h0 := congrFun (congrFun (GibbsEdge.source_krausForm false (inputBlock A false)) x.1) y.1
  have h1 := congrFun (congrFun (GibbsEdge.source_krausForm true (inputBlock A true)) x.1) y.1
  change GibbsEdge.sourceLift false (inputBlock A false) x.1 y.1 = _ at h0
  change GibbsEdge.sourceLift true (inputBlock A true) x.1 y.1 = _ at h1
  simp only [Matrix.sum_apply] at h0 h1
  rw [Fintype.sum_bool, ← h1, ← h0, taggedWeightedLift_eq_blocks,
    GibbsEdge.weightedLift_eq_sourceLift, GibbsEdge.weightedLift_eq_sourceLift]
  change (GibbsEdge.sourceLift true (inputBlock A true) x.1 y.1 +
    GibbsEdge.sourceLift false (inputBlock A false) x.1 y.1) / 2 =
    (GibbsEdge.sourceLift false (inputBlock A false) x.1 y.1 +
      GibbsEdge.sourceLift true (inputBlock A true) x.1 y.1) / 2
  ring

private theorem sum_environments {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    (∑ a : Fin 2, ∑ b : Fin 2, f (envIndex a b)) = ∑ r : Fin 4, f r := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change (f 0 + f 2) + (f 1 + f 3) = f 0 + (f 1 + (f 2 + f 3))
  ac_rfl

private theorem sum_sites {M : Type*} [AddCommMonoid M] (f : Bool → M) :
    (∑ s : Fin 2, f (siteBit s)) = ∑ site : Bool, f site := by
  simp only [Fin.sum_univ_two, Fintype.sum_bool]
  change f false + f true = f true + f false
  exact add_comm _ _

private theorem embed_sum {I : Type*} [Fintype I] (f : I → Matrix Logical Logical ℂ) :
    embed (∑ i, f i) = ∑ i, embed (f i) := by
  simp [embed, Matrix.mul_sum, Matrix.sum_mul]

private theorem branch_embed (s a b : Fin 2) (A : Matrix Logical Logical ℂ) :
    relabelGate (bitVecEquiv 11) (physicalBranch s a b) * embed A *
      (relabelGate (bitVecEquiv 11) (physicalBranch s a b)).conjTranspose =
    embed (logicalKraus (siteBit s) (envIndex a b) * A *
      (logicalKraus (siteBit s) (envIndex a b)).conjTranspose) := by
  let L := relabelGate (bitVecEquiv 11) (physicalBranch s a b)
  let K := logicalKraus (siteBit s) (envIndex a b)
  change L * (embedding * A * embedding.conjTranspose) * L.conjTranspose =
    embedding * (K * A * K.conjTranspose) * embedding.conjTranspose
  calc
    _ = (L * embedding) * A * (L * embedding).conjTranspose := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (embedding * K) * A * (embedding * K).conjTranspose := by
      rw [show L * embedding = embedding * K from branch_embedding s a b]
    _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Exact third frozen conjunct, on every raw complex logical matrix. The
existing label measurement and both reset measurements are the actual program. -/
theorem ideal_program_source (A : Matrix Logical Logical ℂ) :
    programMap idealProgram (embed A) = embed (taggedWeightedLift A) := by
  rw [programMap_ideal_branches]
  calc
    _ = ∑ s : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
        embed (logicalKraus (siteBit s) (envIndex a b) * A *
          (logicalKraus (siteBit s) (envIndex a b)).conjTranspose) := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact branch_embed s a b A
    _ = embed (∑ s : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
        logicalKraus (siteBit s) (envIndex a b) * A *
          (logicalKraus (siteBit s) (envIndex a b)).conjTranspose) := by
      simp only [embed_sum]
    _ = _ := by
      apply congrArg embed
      calc
        _ = ∑ s : Fin 2, ∑ r : Fin 4,
            logicalKraus (siteBit s) r * A * (logicalKraus (siteBit s) r).conjTranspose := by
          apply Finset.sum_congr rfl
          intro s _
          exact sum_environments (fun r =>
            logicalKraus (siteBit s) r * A * (logicalKraus (siteBit s) r).conjTranspose)
        _ = ∑ site : Bool, ∑ r : Fin 4,
            logicalKraus site r * A * (logicalKraus site r).conjTranspose :=
          sum_sites (fun site => ∑ r : Fin 4,
            logicalKraus site r * A * (logicalKraus site r).conjTranspose)
        _ = _ := logical_source A

end QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource
