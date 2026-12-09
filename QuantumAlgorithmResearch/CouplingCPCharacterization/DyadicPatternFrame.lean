import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicPattern
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Actual pattern test on the invariant comparison-work frame

The physical test is not replaced by an ideal permutation on dirty work.
Only its proved clean-work columns are used to restrict the right factor.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
open scoped Classical BigOperators

noncomputable def patternMatrix {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) : Matrix (Reg N) (Reg N) ℂ := finiteCodeWordMatrix N (patternCode c cs value ws)

def patternUpdate {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ) (x : Reg N) : Reg N :=
  Function.update x c (x c ^^ patternMatches cs value x)

theorem patternMatrix_action {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length-1 ≤ ws.length)
    (x : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    ApplyGate (patternMatrix c cs value ws) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (patternUpdate c cs value x) :=
  patternCode_action c cs value ws hd hw x hc

theorem patternMatrix_columns {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length-1 ≤ ws.length)
    (x y : Reg N) (hc : ∀ w ∈ ws, x w = false) :
    patternMatrix c cs value ws y x = Qatlib.Foundations.PureStateMath.Ket (patternUpdate c cs value x) y := by
  have h := congrFun (patternCode_action c cs value ws hd hw x hc) y
  simpa only [native_matrix_ket_entry, patternMatrix, patternUpdate] using h

theorem patternUpdate_work {N : ℕ} (flag c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hfc : flag ≠ c) (hcw : c ∉ ws) (x : Reg N)
    (hx : CleanWorkFrame flag ws x) : CleanWorkFrame flag ws (patternUpdate c cs value x) := by
  constructor
  · simpa [patternUpdate, Function.update_of_ne hfc] using hx.1
  · intro w hw
    have hwc : w ≠ c := fun he => hcw (he ▸ hw)
    simpa [patternUpdate, Function.update_of_ne hwc] using hx.2 w hw

theorem patternMatrix_preserves_work {N : ℕ} (flag c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup) (hfc : flag ≠ c)
    (hw : cs.length-1 ≤ ws.length) : PreservesWork flag ws (patternMatrix c cs value ws) := by
  intro x y hx hy
  rw [patternMatrix_columns c cs value ws hd hw x y hx.2]
  have hcw : c ∉ ws := fun h => hd.notMem (List.mem_append_right _ h)
  have hxy : y ≠ patternUpdate c cs value x := fun h =>
    hy (h ▸ patternUpdate_work flag c cs value ws hfc hcw x hx)
  simp [Qatlib.Foundations.PureStateMath.Ket, hxy]

theorem patternMatrix_unitary {N : ℕ} (c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length-2 ≤ ws.length) :
    patternMatrix c cs value ws ∈ Matrix.unitaryGroup (Reg N) ℂ :=
  (finite_code_word_determinant_invariant N _ (patternCode_legal c cs value ws hd hw)).1

theorem patternFrame_unitary {N : ℕ} (flag c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup) (hfc : flag ≠ c)
    (hw : cs.length-1 ≤ ws.length) :
    workMatrix flag ws (patternMatrix c cs value ws) ∈ Matrix.unitaryGroup (WorkBasis flag ws) ℂ :=
  workMatrix_unitary flag ws _ (patternMatrix_unitary c cs value ws hd (by omega))
    (patternMatrix_preserves_work flag c cs value ws hd hfc hw)

private theorem frame_commutes_diagonal {N : ℕ} (flag c : Fin N) (cs : List (Fin N)) (value : ℕ)
    (ws : List (Fin N)) (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length-1 ≤ ws.length)
    (f : Reg N → ℂ) (hf : ∀ x b, f (Function.update x c b) = f x) :
    workMatrix flag ws (patternMatrix c cs value ws) * Matrix.diagonal (fun x => f x.val) =
      Matrix.diagonal (fun x => f x.val) * workMatrix flag ws (patternMatrix c cs value ws) := by
  ext y x
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, workMatrix, Matrix.toBlock_apply]
  rw [patternMatrix_columns c cs value ws hd hw x.val y.val x.property.2]
  by_cases hy : y.val = patternUpdate c cs value x.val
  · have he : f y.val = f x.val := by rw [hy]; exact hf _ _
    rw [he]
    ring
  · simp [Qatlib.Foundations.PureStateMath.Ket, hy]

theorem patternFrame_commutes_selector {q N : ℕ} (label : Fin q → Fin N)
    (flag c : Fin N) (cs : List (Fin N)) (value : ℕ) (ws : List (Fin N))
    (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length-1 ≤ ws.length)
    (hlc : ∀ i, label i ≠ c) :
    workMatrix flag ws (patternMatrix c cs value ws) * workZeroProjector label flag ws =
      workZeroProjector label flag ws * workMatrix flag ws (patternMatrix c cs value ws) := by
  apply frame_commutes_diagonal flag c cs value ws hd hw
    (fun x => if labelValue label x = 0 then 1 else 0)
  intro x b
  have he : labelValue label (Function.update x c b) = labelValue label x := by
    have hf : (fun i => Function.update x c b (label i)) = (fun i => x (label i)) :=
      funext (fun i => Function.update_of_ne (hlc i) _ _)
    exact congrArg (fun f : Fin q → Bool => (BitVec.ofBoolListLE (List.ofFn f)).toNat) hf
  rw [he]

theorem patternFrame_commutes_extra {N : ℕ} (flag c extra : Fin N)
    (cs : List (Fin N)) (value : ℕ) (ws : List (Fin N))
    (hd : (c :: (cs ++ ws)).Nodup) (hw : cs.length-1 ≤ ws.length) (hec : extra ≠ c) :
    workMatrix flag ws (patternMatrix c cs value ws) * workExtraProjector flag ws extra =
      workExtraProjector flag ws extra * workMatrix flag ws (patternMatrix c cs value ws) := by
  apply frame_commutes_diagonal flag c cs value ws hd hw
    (fun x => if x extra = false then 1 else 0)
  intro x b
  simp only [Function.update_of_ne hec]

/-- Full output rows; support is required only for the right factor. -/
theorem workColumns_mul_right {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (D T : Matrix (Reg N) (Reg N) ℂ) (hT : PreservesWork flag ws T) :
    workColumns flag ws (D*T) = workColumns flag ws D * workMatrix flag ws T := by
  ext y x
  simp only [workColumns, workMatrix, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.toBlock_apply, id_eq]
  have h := Fintype.sum_subtype_add_sum_subtype (CleanWorkFrame flag ws) (fun z => D y z * T z x.val)
  have hz : ∑ z : {z : Reg N // ¬CleanWorkFrame flag ws z}, D y z.val * T z.val x.val = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    rw [hT x.val z.val x.property z.property, mul_zero]
  rw [hz, add_zero] at h
  exact h.symm

@[simp] theorem workColumns_mul_left {N : ℕ} (flag : Fin N) (ws : List (Fin N))
    (T D : Matrix (Reg N) (Reg N) ℂ) :
    workColumns flag ws (T*D) = T * workColumns flag ws D := by
  ext y x
  simp only [workColumns, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
