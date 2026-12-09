import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LSBQFTData
import Qatlib.Concepts.MatrixAccess.KnownFrameSynth.KnownFrameLocalSynthesis
import Qatlib.Concepts.BlockEncoding.LinearCombination
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.CircuitImpl.ReflectionCompile.CleanZeroReflection
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CircuitImpl.ReflectionCompile

/-!
# Actual LSB-first local Fourier compilation

The existing finite QFT source is expanded into actual one-qubit/CNOT
instructions with statically reversed addresses. The source's final swaps
and the reverse-adjoint word both retain their full instruction charges.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator
set_option autoImplicit false

private def lqRev (n : ℕ) : Reg n ≃ Reg n where
  toFun x i := x (Fin.rev i)
  invFun x i := x (Fin.rev i)
  left_inv := reg_rev_involutive n
  right_inv := reg_rev_involutive n

private theorem lq_h_matrix (n : ℕ) (a : Fin n) (x y : Reg n) :
    reflectionProgramMatrix (q1LSBQFTGateSteps n (.h a)) x y =
      localGateMatrix (.h a) (fun i => x (Fin.rev i)) (fun i => y (Fin.rev i)) := by
  have hs : (∀ i : Fin n, i ≠ Fin.rev a → x i = y i) ↔
      (∀ i : Fin n, i ≠ a → x (Fin.rev i) = y (Fin.rev i)) := by
    constructor
    · intro h i hi
      apply h
      intro he
      apply hi
      simpa using congrArg Fin.rev he
    · intro h i hi
      have he : Fin.rev i ≠ a := by
        intro he
        apply hi
        simpa using congrArg Fin.rev he
      simpa using h (Fin.rev i) he
  simp only [q1LSBQFTGateSteps, reflectionProgramMatrix, reflectionGateMatrix, one_mul,
    wireGate_apply, localGateMatrix, Matrix.of_apply, hs]

private theorem lq_swap_matrix (n : ℕ) (a c : Fin n) (hac : a ≠ c) (x y : Reg n) :
    reflectionProgramMatrix (q1LSBQFTGateSteps n (.swap a c)) x y =
      localGateMatrix (.swap a c) (fun i => x (Fin.rev i)) (fun i => y (Fin.rev i)) := by
  have hrev : Fin.rev a ≠ Fin.rev c := by
    intro he
    apply hac
    simpa using congrArg Fin.rev he
  have hw : q1LSBQFTGateSteps n (.swap a c) = knownSwapSteps (Fin.rev a) (Fin.rev c) := by
    simp [q1LSBQFTGateSteps, knownSwapSteps, hrev]
  have hk := (knownSwapSteps_spec (Fin.rev a) (Fin.rev c)).2.2 y
  rw [← hw] at hk
  have hentry := congrFun hk x
  simp only [run_reflectionCompile, ApplyGate, mulVec_ket_apply] at hentry
  have hs : lqRev n (y ∘ Equiv.swap (Fin.rev a) (Fin.rev c)) =
      (lqRev n y) ∘ Equiv.swap a c := by
    funext i
    exact congrArg y ((Fin.rev_involutive.injective).map_swap a c i).symm
  rw [hentry]
  change (if x = y ∘ Equiv.swap (Fin.rev a) (Fin.rev c) then (1 : ℂ) else 0) =
    if lqRev n x = (lqRev n y) ∘ Equiv.swap a c then 1 else 0
  simp only [← hs, (lqRev n).injective.eq_iff]

private theorem cr_rz_ket (n : ℕ) (w : Fin n) (θ : ℝ) (z : Reg n) :
    ApplyGate (wireGate n w (Rz θ)) (Qatlib.Foundations.PureStateMath.Ket z) =
      (if z w then Complex.exp ((θ : ℂ)*Complex.I) else 1) • Qatlib.Foundations.PureStateMath.Ket z := by
  rw [applyGate_wireGate_ket]
  cases h : z w
  · have hup : Function.update z w false = z := by
      simpa only [h] using Function.update_eq_self w z
    simp [Rz,hup]
  · have hup : Function.update z w true = z := by
      simpa only [h] using Function.update_eq_self w z
    simp [Rz,hup]

private theorem cr_cp_ket (n : ℕ) (a c : Fin n) (k : ℕ) (neg : Bool)
    (hac : a ≠ c) (z : Reg n) :
    ApplyGate (reflectionProgramMatrix (q1LSBQFTGateSteps n (.cp a c k neg))) (Qatlib.Foundations.PureStateMath.Ket z) =
      (if z (Fin.rev a) && z (Fin.rev c) then
        Complex.exp ((dyadicPhaseAngle k neg : ℂ)*Complex.I) else 1) • Qatlib.Foundations.PureStateMath.Ket z := by
  have hrev : Fin.rev a ≠ Fin.rev c := fun h => hac (Fin.rev_injective h)
  simp only [q1LSBQFTGateSteps, reflectionProgramMatrix, reflectionGateMatrix,
    Matrix.one_mul, applyGate_mul, cr_rz_ket, reflectionApplyGate_smul,
    applyGate_cnotGate_ket n (Fin.rev a) (Fin.rev c) hrev, smul_smul]
  have hi := cnotUpdate_involutive n (Fin.rev a) (Fin.rev c) hrev z
  change Function.update (Function.update z (Fin.rev c) (z (Fin.rev c) ^^ z (Fin.rev a)))
    (Fin.rev c) ((Function.update z (Fin.rev c) (z (Fin.rev c) ^^ z (Fin.rev a))) (Fin.rev c) ^^
      (Function.update z (Fin.rev c) (z (Fin.rev c) ^^ z (Fin.rev a))) (Fin.rev a)) = z at hi
  rw [hi]
  simp only [Function.update_self]
  have hneg : dyadicPhaseAngle (k+1) (!neg) = -dyadicPhaseAngle (k+1) neg := by
    cases neg <;> simp [dyadicPhaseAngle]
  have hcancel : Complex.exp ((dyadicPhaseAngle (k+1) neg : ℂ)*Complex.I) *
      Complex.exp ((dyadicPhaseAngle (k+1) (!neg) : ℂ)*Complex.I) = 1 := by
    rw [← Complex.exp_add,hneg,Complex.ofReal_neg,neg_mul,add_neg_cancel,Complex.exp_zero]
  have htwice : (dyadicPhaseAngle (k+1) neg : ℂ)*Complex.I +
      (dyadicPhaseAngle (k+1) neg : ℂ)*Complex.I =
        (dyadicPhaseAngle k neg : ℂ)*Complex.I := by
    cases neg <;> simp [dyadicPhaseAngle,pow_succ] <;> field_simp <;> ring
  have hdouble : Complex.exp ((dyadicPhaseAngle (k+1) neg : ℂ)*Complex.I) *
      Complex.exp ((dyadicPhaseAngle (k+1) neg : ℂ)*Complex.I) =
        Complex.exp ((dyadicPhaseAngle k neg : ℂ)*Complex.I) := by
    rw [← Complex.exp_add,htwice]
  cases ha : z (Fin.rev a) <;> cases hc : z (Fin.rev c) <;> simp [hcancel,hdouble]

private theorem cr_cp_matrix (n : ℕ) (a c : Fin n) (k : ℕ) (neg : Bool)
    (hac : a ≠ c) (x y : Reg n) :
    reflectionProgramMatrix (q1LSBQFTGateSteps n (.cp a c k neg)) x y =
      localGateMatrix (.cp a c k neg) (fun i => x (Fin.rev i))
        (fun i => y (Fin.rev i)) := by
  have h := congrFun (cr_cp_ket n a c k neg hac y) x
  simp only [ApplyGate,mulVec_ket_apply,Pi.smul_apply,smul_eq_mul,Qatlib.Foundations.PureStateMath.Ket] at h
  have he : (fun i => x (Fin.rev i)) = (fun i => y (Fin.rev i)) ↔ x=y := by
    constructor
    · intro heq
      funext j
      have hj := congrFun heq (Fin.rev j)
      simpa only [Fin.rev_rev] using hj
    · intro heq
      subst y
      rfl
  rw [localGateMatrix_cp]
  simp only [he]
  by_cases hxy : x=y
  · subst x
    simpa using h
  · simpa [hxy] using h


private theorem lq_gate_legal (n : ℕ) (g : LocalQFTGate n) (hg : g ∈ localQFT n) :
    reflectionLegal (q1LSBQFTGateSteps n g) := by
  cases g with
  | h a =>
    simpa [q1LSBQFTGateSteps, reflectionLegal, reflectionGateLegal] using hadamard_unitary
  | cp a c k neg =>
    have hac : Fin.rev a ≠ Fin.rev c := by
      intro he
      have h := (mem_localQFT_cp n a c k neg hg).1
      have he' : a = c := by simpa using congrArg Fin.rev he
      subst c
      exact (Nat.lt_irrefl _ h)
    simp [q1LSBQFTGateSteps, reflectionLegal, reflectionGateLegal, rz_unitary, hac]
  | swap a c =>
    have hac : Fin.rev a ≠ Fin.rev c := by
      intro he
      have h := (mem_localQFT_swap n a c hg).1
      have he' : a = c := by simpa using congrArg Fin.rev he
      subst c
      exact (Nat.lt_irrefl _ h)
    simp [q1LSBQFTGateSteps, reflectionLegal, reflectionGateLegal, hac, Ne.symm hac]

/-- Every actual expansion implements the original source gate with reversed wire addresses. -/
theorem q1_lsb_qft_compiler :
  ∀ n : ℕ, ∀ g ∈ localQFT n,
    reflectionLegal (q1LSBQFTGateSteps n g) ∧
    ∀ x y : Reg n,
      reflectionProgramMatrix (q1LSBQFTGateSteps n g) x y =
        localGateMatrix g (fun i => x (Fin.rev i)) (fun i => y (Fin.rev i)) := by
  intro n g hg
  refine ⟨lq_gate_legal n g hg, ?_⟩
  intro x y
  cases g with
  | h a => exact lq_h_matrix n a x y
  | cp a c k neg =>
    have hac : a ≠ c := by
      intro he
      have h := (mem_localQFT_cp n a c k neg hg).1
      subst c
      exact Nat.lt_irrefl _ h
    exact cr_cp_matrix n a c k neg hac x y
  | swap a c =>
    have hac : a ≠ c := by
      intro he
      have h := (mem_localQFT_swap n a c hg).1
      subst c
      exact Nat.lt_irrefl _ h
    exact lq_swap_matrix n a c hac x y

private theorem lq_length (n : ℕ) (gs : List (LocalQFTGate n)) :
    (gs.flatMap (q1LSBQFTGateSteps n)).length =
      gs.countP (fun g => match g with | .h _ => true | _ => false) +
      5*gs.countP (fun g => match g with | .cp _ _ _ _ => true | _ => false) +
      3*gs.countP (fun g => match g with | .swap _ _ => true | _ => false) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    cases g <;> simp [List.flatMap_cons, q1LSBQFTGateSteps, ih] <;> omega

/-- The actual expanded word is legal and pays for every elementary instruction. -/
theorem q1_lsb_qft_resources :
  (∀ n : ℕ,
    reflectionLegal (q1LSBQFTSteps n) ∧
    IsUnitaryCircuit (reflectionCompile (q1LSBQFTSteps n)) ∧
    reflectionProgramMatrix (q1LSBQFTSteps n) ∈ Matrix.unitaryGroup (Reg n) ℂ ∧
    (q1LSBQFTSteps n).length = q1LSBQFTGateBudget n ∧
    GateCount (reflectionCompile (q1LSBQFTSteps n)) = q1LSBQFTGateBudget n ∧
    QueryCount (reflectionCompile (q1LSBQFTSteps n)) = 0) ∧
  q1LSBQFTSteps 0 = [] ∧
  q1LSBQFTSteps 1 = [.inl (⟨0, by decide⟩, Hadamard)] ∧
  (q1LSBQFTSteps 2).length = 10 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro n
  have hl : reflectionLegal (q1LSBQFTSteps n) := by
    intro g hg
    obtain ⟨src, hsrc, hg⟩ := List.mem_flatMap.mp hg
    exact lq_gate_legal n src hsrc g hg
  have hc := local_reflection_gate_support_unitarity_counts n (q1LSBQFTSteps n) hl
  have hlen : (q1LSBQFTSteps n).length = q1LSBQFTGateBudget n := by
    obtain ⟨hh, hcp, hsw⟩ := localQFT_class_counts n
    exact (lq_length n (localQFT n)).trans
      (congrArg₂ Nat.add (congrArg₂ Nat.add hh (congrArg (5*·) hcp))
        (congrArg (3*·) hsw))
  exact ⟨hl, hc.1, reflectionProgramMatrix_unitary _ hl, hlen,
    (gateCount_reflectionCompile _).trans hlen, queryCount_reflectionCompile _⟩

private theorem lq_program_matrix (n : ℕ) (gs : List (LocalQFTGate n))
    (hg : ∀ g ∈ gs, reflectionProgramMatrix (q1LSBQFTGateSteps n g) =
      (localGateMatrix g).submatrix (lqRev n) (lqRev n)) :
    reflectionProgramMatrix (gs.flatMap (q1LSBQFTGateSteps n)) =
      (localProgramMatrix gs).submatrix (lqRev n) (lqRev n) := by
  induction gs with
  | nil =>
    simpa only [List.flatMap_nil, reflectionProgramMatrix, localProgramMatrix] using
      (Matrix.submatrix_one_equiv (lqRev n)).symm
  | cons g gs ih =>
    rw [List.flatMap_cons, reflectionProgramMatrix_append, ih
      (fun d hd => hg d (List.mem_cons_of_mem _ hd)), hg g List.mem_cons_self,
      Matrix.submatrix_mul_equiv, localProgramMatrix]

private theorem lq_positive_if (n : ℕ)
    (hg : ∀ g ∈ localQFT n, ∀ x y : Reg n,
      reflectionProgramMatrix (q1LSBQFTGateSteps n g) x y =
        localGateMatrix g (fun i => x (Fin.rev i)) (fun i => y (Fin.rev i))) :
    reflectionProgramMatrix (q1LSBQFTSteps n) = q1LSBQFTTarget n := by
  have he : ∀ g ∈ localQFT n, reflectionProgramMatrix (q1LSBQFTGateSteps n g) =
      (localGateMatrix g).submatrix (lqRev n) (lqRev n) := by
    intro g hmem
    ext x y
    exact hg g hmem x y
  rw [q1LSBQFTSteps, lq_program_matrix n _ he, localProgramMatrix_localQFT]
  ext x y
  simp only [Matrix.submatrix_apply, relabelGate, Matrix.reindex_apply,
    Equiv.symm_symm, q1LSBQFTTarget, q1LSBQFTIndex, lqRev, Equiv.coe_fn_mk]

private theorem lq_adjoint_if (n : ℕ)
    (hmatrix : reflectionProgramMatrix (q1LSBQFTSteps n) = q1LSBQFTTarget n) :
    reflectionLegal (q1LSBQFTAdjointSteps n) ∧
    IsUnitaryCircuit (reflectionCompile (q1LSBQFTAdjointSteps n)) ∧
    reflectionProgramMatrix (q1LSBQFTAdjointSteps n) = (q1LSBQFTTarget n)ᴴ ∧
    (q1LSBQFTAdjointSteps n).length = q1LSBQFTGateBudget n ∧
    GateCount (reflectionCompile (q1LSBQFTAdjointSteps n)) = q1LSBQFTGateBudget n ∧
    QueryCount (reflectionCompile (q1LSBQFTAdjointSteps n)) = 0 ∧
    reflectionProgramMatrix (q1LSBQFTAdjointSteps n) *
        reflectionProgramMatrix (q1LSBQFTSteps n) = 1 ∧
    reflectionProgramMatrix (q1LSBQFTSteps n) *
        reflectionProgramMatrix (q1LSBQFTAdjointSteps n) = 1 ∧
    GateCount (reflectionCompile
      (q1LSBQFTSteps n ++ q1LSBQFTAdjointSteps n)) = 2*q1LSBQFTGateBudget n := by
  have h := q1_lsb_qft_resources.1 n
  have hl : reflectionLegal (q1LSBQFTAdjointSteps n) := reflectionAdjoint_legal _ h.1
  have hi : reflectionProgramMatrix (q1LSBQFTAdjointSteps n) =
      (reflectionProgramMatrix (q1LSBQFTSteps n))ᴴ := reflectionAdjoint_matrix _ h.1
  have hlen : (q1LSBQFTAdjointSteps n).length = q1LSBQFTGateBudget n :=
    (reflectionAdjoint_length _).trans h.2.2.2.1
  refine ⟨hl, (local_reflection_gate_support_unitarity_counts n _ hl).1,
    hi.trans (congrArg Matrix.conjTranspose hmatrix), hlen,
    (gateCount_reflectionCompile _).trans hlen, queryCount_reflectionCompile _, ?_, ?_, ?_⟩
  · rw [hi]
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp h.2.2.1
  · rw [hi]
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp h.2.2.1
  · rw [gateCount_reflectionCompile, List.length_append, hlen, h.2.2.2.1]
    omega

/-- The entire actual word is the positive Fourier transform on the existing LSB labels. -/
theorem q1_lsb_qft_positive_matrix :
  ∀ n : ℕ,
    reflectionProgramMatrix (q1LSBQFTSteps n) = q1LSBQFTTarget n ∧
    (∀ x : Reg n, (q1LSBQFTIndex n x).val = booleanWordLSBValue n x) ∧
    (∀ j : Fin (2^n),
      q1LSBQFTIndex n (booleanWordLSBFromNat n j.val) = j) ∧
    (∀ j k : Fin (2^n),
      reflectionProgramMatrix (q1LSBQFTSteps n)
        (booleanWordLSBFromNat n j.val) (booleanWordLSBFromNat n k.val) =
          QFTMatrix (2^n) j k) ∧
    ∀ ψ : Qatlib.Foundations.PureStateMath.QState (Reg n),
      Run (1 : Matrix (Reg n) (Reg n) ℂ)
        (reflectionCompile (q1LSBQFTSteps n)) ψ = ApplyGate (q1LSBQFTTarget n) ψ := by
  intro n
  have hm := lq_positive_if n (fun g hg => (q1_lsb_qft_compiler n g hg).2)
  have hw : ∀ j : Fin (2^n), q1LSBQFTIndex n (booleanWordLSBFromNat n j.val) = j := by
    intro j
    simp [q1LSBQFTIndex, booleanWordLSBFromNat, Nat.mod_eq_of_lt j.isLt]
  refine ⟨hm, fun _ => rfl, hw, ?_, ?_⟩
  · intro j k
    rw [hm]
    change QFTMatrix (2^n) (q1LSBQFTIndex n (booleanWordLSBFromNat n j.val))
      (q1LSBQFTIndex n (booleanWordLSBFromNat n k.val)) = QFTMatrix (2^n) j k
    rw [hw, hw]
  · intro ψ
    rw [run_reflectionCompile, hm]

/-- The same actual word reversed and adjointed is an equally charged inverse. -/
theorem q1_lsb_qft_adjoint :
  ∀ n : ℕ,
    reflectionLegal (q1LSBQFTAdjointSteps n) ∧
    IsUnitaryCircuit (reflectionCompile (q1LSBQFTAdjointSteps n)) ∧
    reflectionProgramMatrix (q1LSBQFTAdjointSteps n) = (q1LSBQFTTarget n)ᴴ ∧
    (q1LSBQFTAdjointSteps n).length = q1LSBQFTGateBudget n ∧
    GateCount (reflectionCompile (q1LSBQFTAdjointSteps n)) = q1LSBQFTGateBudget n ∧
    QueryCount (reflectionCompile (q1LSBQFTAdjointSteps n)) = 0 ∧
    reflectionProgramMatrix (q1LSBQFTAdjointSteps n) *
        reflectionProgramMatrix (q1LSBQFTSteps n) = 1 ∧
    reflectionProgramMatrix (q1LSBQFTSteps n) *
        reflectionProgramMatrix (q1LSBQFTAdjointSteps n) = 1 ∧
    GateCount (reflectionCompile
      (q1LSBQFTSteps n ++ q1LSBQFTAdjointSteps n)) = 2*q1LSBQFTGateBudget n := by
  intro n
  exact lq_adjoint_if n (q1_lsb_qft_positive_matrix n).1

/-- Fourier conjugation through the actual two paid words preserves L2 error. -/
theorem q1_lsb_qft_error_transport :
  ∀ n : ℕ, ∀ A B : Matrix (Reg n) (Reg n) ℂ,
    ‖reflectionProgramMatrix (q1LSBQFTAdjointSteps n) * A *
        reflectionProgramMatrix (q1LSBQFTSteps n) -
      reflectionProgramMatrix (q1LSBQFTAdjointSteps n) * B *
        reflectionProgramMatrix (q1LSBQFTSteps n)‖ = ‖A-B‖ ∧
    ‖reflectionProgramMatrix (q1LSBQFTSteps n) * A *
        reflectionProgramMatrix (q1LSBQFTAdjointSteps n) -
      reflectionProgramMatrix (q1LSBQFTSteps n) * B *
        reflectionProgramMatrix (q1LSBQFTAdjointSteps n)‖ = ‖A-B‖ := by
  intro n A B
  have hF := (q1_lsb_qft_resources.1 n).2.2.1
  have hR := reflectionProgramMatrix_unitary (q1LSBQFTAdjointSteps n)
    (reflectionAdjoint_legal _ (q1_lsb_qft_resources.1 n).1)
  constructor
  · rw [← sub_mul, ← mul_sub, CStarRing.norm_mul_mem_unitary _ hF,
      CStarRing.norm_mem_unitary_mul _ hR]
  · rw [← sub_mul, ← mul_sub, CStarRing.norm_mul_mem_unitary _ hR,
      CStarRing.norm_mem_unitary_mul _ hF]

end QuantumAlgorithmResearch.RitzQuantumAccess
