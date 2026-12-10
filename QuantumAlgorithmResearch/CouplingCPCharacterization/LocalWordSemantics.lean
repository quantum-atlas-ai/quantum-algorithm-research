import QuantumAlgorithmResearch.CouplingCPCharacterization.LocalCoordinates
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Sound sparse evaluation of the paid local word at arbitrary wire positions -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.LocalRecipe
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Classical

theorem atomCode_legal {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (g : Atom) (hg : atomLegal g = true) : finiteWordLegal N (atomCode wire g) = true := by
  cases g with
  | x t | h t | t t | tdg t => simp [atomCode, finiteWordLegal, finiteCodeLegal, (wire t).isLt]
  | cx c t =>
    have hct : c ≠ t := by simpa [atomLegal] using hg
    have hh : (wire c).val ≠ (wire t).val := fun h => hct (hinj (Fin.ext h))
    simp [atomCode, finiteWordLegal, finiteCodeLegal, (wire c).isLt, (wire t).isLt, hh]
  | ch c t =>
    exact controlledHCode_legal N (wire c) (wire t) (fun h =>
      (show c ≠ t by simpa [atomLegal] using hg) (hinj h))
  | ccx a b t inverse =>
    have h : a ≠ b ∧ a ≠ t ∧ b ≠ t := by simpa [atomLegal] using hg
    have hc := toffoliCode_legal N (wire a) (wire b) (wire t)
      (fun he => h.1 (hinj he)) (fun he => h.2.1 (hinj he)) (fun he => h.2.2 (hinj he))
    cases inverse
    · exact hc
    · exact (finite_gate_word_paid_adjoint_semantics N _ (0 : Qatlib.Foundations.PureStateMath.QState (Reg N)) hc).1

theorem word_legal {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire) :
    finiteWordLegal N (word wire) = true := by
  unfold word finiteWordLegal
  rw [List.all_flatMap]
  apply List.all_eq_true.mpr
  intro g hg
  exact atomCode_legal wire hinj g (List.all_eq_true.mp atoms_legal g hg)

private theorem inverse_toffoli_action {N : ℕ} (a b t : Fin N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Reg N) :
    ApplyGate (finiteCodeWordMatrix N (finiteWordAdjoint (toffoliCode a.val b.val t.val))) (Qatlib.Foundations.PureStateMath.Ket x) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x t (x t ^^ (x a && x b))) := by
  let y := Function.update x t (x t ^^ (x a && x b))
  have hb : Function.update y t (y t ^^ (y a && y b)) = x := by
    dsimp [y]
    ext j
    by_cases hj : j = t
    · subst j
      simp [Function.update, hat, hbt]
    · simp [Function.update, hj]
  have hf := toffoliCode_run N a b t hab hat hbt y
  rw [finite_phase_word_run, hb] at hf
  have hc := (finite_gate_word_paid_adjoint_semantics N _ (Qatlib.Foundations.PureStateMath.Ket y)
    (toffoliCode_legal N a b t hab hat hbt)).2.2.1
  simp only [finite_phase_word_run, finiteWordMatrix_append, applyGate_mul] at hc
  rw [hf] at hc
  exact hc

private theorem sqrt_two_inverse : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) / 2 := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    have hsq := sqrt2_sq
    rw [h] at hsq
    norm_num at hsq
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  calc
    (Real.sqrt 2 : ℂ)⁻¹ * 2 = (Real.sqrt 2 : ℂ)⁻¹ *
        ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by rw [← pow_two, sqrt2_sq]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

private theorem t_phase_value : Complex.exp (((Real.pi : ℂ) / 4) * Complex.I) = zeta := by
  have h := Complex.exp_ofReal_mul_I (Real.pi / 4)
  norm_num [Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  exact h

private theorem tdg_phase_value :
    Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) = star zeta := by
  rw [← t_phase_value, RCLike.star_def, ← Complex.exp_conj]
  simp [Complex.conj_ofNat]

private theorem singleton_matrix {N : ℕ} (g : FiniteGateCode) :
    finiteCodeWordMatrix N [g] = finiteCodeMatrix N g := by
  rw [finite_phase_word_cons]
  exact Matrix.one_mul _

private theorem basisH_sound {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside : Reg N) (t : Fin 9) (p : Reg 9 × Coeff) :
    ApplyGate (wireGate N (wire t) Hadamard) (cv p.2 • Qatlib.Foundations.PureStateMath.Ket (embed wire outside p.1)) =
      sv (fun z => Qatlib.Foundations.PureStateMath.Ket (embed wire outside z)) (basisH t p) := by
  rw [reflectionApplyGate_smul, applyGate_wireGate_ket]
  simp_rw [embed_on wire hinj, ← embed_update wire hinj]
  cases h : p.1 t <;>
    simp [basisH, sv, cv_hscale, cv_neg, Hadamard, sqrt_two_inverse, h, smul_add, smul_smul]
  all_goals funext y; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem x_basis {N : ℕ} (t : Fin N) (x : Reg N) :
    ApplyGate (wireGate N t PauliX) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!x t)) := by
  rw [applyGate_wireGate_ket]
  cases h : x t <;> simp [PauliX, permMatrix]

theorem basisAct_sound {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside : Reg N) (g : Atom) (hg : atomLegal g = true) (p : Reg 9 × Coeff) :
    ApplyGate (finiteCodeWordMatrix N (atomCode wire g)) (cv p.2 • Qatlib.Foundations.PureStateMath.Ket (embed wire outside p.1)) =
      sv (fun z => Qatlib.Foundations.PureStateMath.Ket (embed wire outside z)) (basisAct g p) := by
  cases g with
  | x t =>
    simp only [atomCode, singleton_matrix, finiteCodeMatrix, dif_pos (wire t).isLt]
    rw [reflectionApplyGate_smul, x_basis, embed_on wire hinj, ← embed_update wire hinj]
    simp [basisAct, sv]
  | h t =>
    simp only [atomCode, singleton_matrix, finiteCodeMatrix, dif_pos (wire t).isLt, basisAct]
    exact basisH_sound wire hinj outside t p
  | t t =>
    simp only [atomCode, singleton_matrix, finiteCodeMatrix, dif_pos (wire t).isLt]
    rw [reflectionApplyGate_smul, applyGate_wireGate_ket]
    rw [embed_on wire hinj]
    have hfix (b : Bool) (hb : p.1 t = b) :
        Function.update (embed wire outside p.1) (wire t) b = embed wire outside p.1 := by
      rw [← hb, ← embed_on wire hinj outside p.1 t]
      exact Function.update_eq_self _ _
    cases ht : p.1 t <;>
      simp [basisAct, sv, tGate, Rz, t_phase_value, ht, cv_tscale, smul_smul, hfix _ ht]
    all_goals congr 1; ring
  | tdg t =>
    simp only [atomCode, singleton_matrix, finiteCodeMatrix, dif_pos (wire t).isLt]
    rw [reflectionApplyGate_smul, applyGate_wireGate_ket]
    rw [embed_on wire hinj]
    have hfix (b : Bool) (hb : p.1 t = b) :
        Function.update (embed wire outside p.1) (wire t) b = embed wire outside p.1 := by
      rw [← hb, ← embed_on wire hinj outside p.1 t]
      exact Function.update_eq_self _ _
    cases ht : p.1 t <;>
      simp [basisAct, sv, tGateAdj, Rz, ht, cv_dscale, smul_smul, hfix _ ht]
    all_goals congr 1; ring_nf
    have hexp : Complex.exp ((Real.pi : ℂ) * Complex.I * (-1 / 4)) = star zeta := by
      calc
        _ = Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
        _ = _ := tdg_phase_value
    rw [hexp]
    simp [zeta, Complex.conj_ofNat]
  | cx c t =>
    have hct : c ≠ t := by simpa [atomLegal] using hg
    have hh : (wire c).val ≠ (wire t).val := fun h => hct (hinj (Fin.ext h))
    simp only [atomCode, singleton_matrix, finiteCodeMatrix,
      dif_pos (show (wire c).val < N ∧ (wire t).val < N ∧ (wire c).val ≠ (wire t).val
        from ⟨(wire c).isLt, (wire t).isLt, hh⟩)]
    rw [reflectionApplyGate_smul, applyGate_cnotGate_ket N (wire c) (wire t) (fun h => hct (hinj h))]
    simp_rw [embed_on wire hinj, ← embed_update wire hinj]
    simp [basisAct, sv]
  | ccx a b t inverse =>
    have h : a ≠ b ∧ a ≠ t ∧ b ≠ t := by simpa [atomLegal] using hg
    have hab : wire a ≠ wire b := fun he => h.1 (hinj he)
    have hat : wire a ≠ wire t := fun he => h.2.1 (hinj he)
    have hbt : wire b ≠ wire t := fun he => h.2.2 (hinj he)
    have hk : ApplyGate (finiteCodeWordMatrix N (atomCode wire (.ccx a b t inverse)))
        (Qatlib.Foundations.PureStateMath.Ket (embed wire outside p.1)) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update (embed wire outside p.1) (wire t)
        (embed wire outside p.1 (wire t) ^^
          (embed wire outside p.1 (wire a) && embed wire outside p.1 (wire b)))) := by
      cases inverse
      · exact (finite_phase_word_run N _ _).symm.trans (toffoliCode_run N _ _ _ hab hat hbt _)
      · exact inverse_toffoli_action _ _ _ hab hat hbt _
    rw [reflectionApplyGate_smul, hk]
    simp_rw [embed_on wire hinj, ← embed_update wire hinj]
    simp [basisAct, sv]
  | ch c t =>
    have hct : c ≠ t := by simpa [atomLegal] using hg
    have hk := controlledHCode_run N (wire c) (wire t) (fun h => hct (hinj h)) (embed wire outside p.1)
    rw [finite_phase_word_run] at hk
    rw [reflectionApplyGate_smul]
    change cv p.2 • ApplyGate (finiteCodeWordMatrix N (controlledHCode (wire c).val (wire t).val))
      (Qatlib.Foundations.PureStateMath.Ket (embed wire outside p.1)) = _
    rw [hk]
    simp_rw [embed_on wire hinj, ← embed_update wire hinj]
    cases h : p.1 c
    · simp [basisAct, h, sv]
    · simp only [h, if_true, basisAct]
      rw [← basisH_sound wire hinj outside t p]
      rw [reflectionApplyGate_smul, applyGate_wireGate_ket]
      simp_rw [embed_on wire hinj, ← embed_update wire hinj]
      simp [add_comm, smul_add]

theorem sparseStep_sound {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside : Reg N) (g : Atom) (hg : atomLegal g = true) (v : Sparse) :
    ApplyGate (finiteCodeWordMatrix N (atomCode wire g)) (sv (fun z => Qatlib.Foundations.PureStateMath.Ket (embed wire outside z)) v) =
      sv (fun z => Qatlib.Foundations.PureStateMath.Ket (embed wire outside z)) (sparseStep v g) := by
  unfold sparseStep
  rw [sv_collect]
  induction v with
  | nil => simp [sv, ApplyGate]
  | cons p v ih =>
    rw [sv_cons, reflectionApplyGate_add, basisAct_sound wire hinj outside g hg p,
      ih, List.flatMap_cons, sv_append]

theorem sparseRun_sound {N : ℕ} (wire : Fin 9 → Fin N) (hinj : Function.Injective wire)
    (outside : Reg N) (code : List Atom) (hc : code.all atomLegal = true) (v : Sparse) :
    ApplyGate (finiteCodeWordMatrix N (code.flatMap (atomCode wire)))
        (sv (fun z => Qatlib.Foundations.PureStateMath.Ket (embed wire outside z)) v) =
      sv (fun z => Qatlib.Foundations.PureStateMath.Ket (embed wire outside z)) (sparseRun code v) := by
  induction code generalizing v with
  | nil => simp [sparseRun, finiteCodeWordMatrix, ApplyGate]
  | cons g code ih =>
    have hh : atomLegal g = true ∧ code.all atomLegal = true := by simpa using hc
    simp only [List.flatMap_cons, finiteWordMatrix_append, applyGate_mul, sparseRun, List.foldl_cons]
    rw [sparseStep_sound wire hinj outside g hh.1]
    exact ih hh.2 (sparseStep v g)

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle.LocalRecipe
