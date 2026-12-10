module

public import QuantumAlgorithmResearch.Concepts.QuantumCircuit.NormalizedTargetPrecision
public import Qatlib.Concepts.MbqcFlow.FlowDecision.QuantumGibbs
public import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Concepts.CoherentSim.ResetDiscard.Equation16Simu
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Precision of a shared readout after two nearby unitary evolutions

The same ancilla label is selected after the actual and ideal unitary. The
joint input is arbitrary and the reference is tensored with the identity.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.ResetDiscard
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator

/-- Selecting the same ancilla block on two equal-trace states jointly
controls trace-norm error and the change in selected mass. -/
public theorem common_fiber_joint_budget {r m n : ℕ} (o : Fin m)
    (Z W : Matrix (Fin r × (Fin m × Fin n)) (Fin r × (Fin m × Fin n)) ℂ)
    (hZ : Z.PosSemidef) (hW : W.PosSemidef) (htrace : (Matrix.trace Z).re = (Matrix.trace W).re) :
    let f := fun i : Fin r × Fin n => (i.1, (o, i.2))
    let A := Z.submatrix f f
    let B := W.submatrix f f
    Matrix.traceNorm (A - B) + |(Matrix.trace A).re - (Matrix.trace B).re|
      ≤ Matrix.traceNorm (Z - W) := by
  let f := fun i : Fin r × Fin n => (i.1, (o, i.2))
  let T : Matrix (Fin r × (Fin m × Fin n)) (Fin r × (Fin m × Fin n)) ℂ →ₗ[ℂ]
      Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ :=
    { toFun := fun C => C.submatrix f f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have htni (C : Matrix (Fin r × (Fin m × Fin n)) (Fin r × (Fin m × Fin n)) ℂ)
      (hC : C.PosSemidef) : (Matrix.trace (T C)).re ≤ (Matrix.trace C).re := by
    change (Matrix.trace (C.submatrix f f)).re ≤ (Matrix.trace C).re
    simp only [Matrix.trace, Fintype.sum_prod_type, Complex.re_sum]
    apply Finset.sum_le_sum
    intro a _
    exact Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg fun i _ =>
        (RCLike.nonneg_iff.mp (hC.diag_nonneg (i := (a, (j, i))))).1)
      (Finset.mem_univ o)
  have h := positive_tni_trace_zero_budget T (fun C hC => hC.submatrix f) htni
    (Z - W) (hZ.isHermitian.sub hW.isHermitian)
    (by rw [Matrix.trace_sub, Complex.sub_re, htrace, sub_self])
  rw [map_sub, Matrix.trace_sub, Complex.sub_re] at h
  exact h

/-- Conjugating through an isometric embedding preserves the full trace. -/
private theorem trace_isometry_conjugation {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (E : Matrix J I ℂ) (hE : Eᴴ * E = 1) (X : Matrix I I ℂ) :
    Matrix.trace (E * X * Eᴴ) = Matrix.trace X := by
  rw [Matrix.trace_mul_cycle, hE, Matrix.one_mul]

/-- Conjugating through an isometric embedding preserves the trace norm. -/
private theorem traceNorm_isometry_conjugation {I J : Type}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (E : Matrix J I ℂ) (hE : Eᴴ * E = 1) (X : Matrix I I ℂ) :
    Matrix.traceNorm (E * X * Eᴴ) = Matrix.traceNorm X := by
  let : DecidableEq I := Classical.decEq I
  have hIso : E.Isometry := by
    change Eᴴ * E = 1
    convert! hE using 1
    apply Matrix.ext
    intro i j
    simp [Matrix.one_apply]
  rw [Matrix.traceNorm_isometry_right hIso, Matrix.traceNorm_isometry_left hIso]

/-- Restricting a conjugated state to the selected coordinate block equals
the physical readout branch of the system-ancilla unitary. -/
public theorem amplified_readout_eq_submatrix {r m n : ℕ}
    (U : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ) (a o : Fin m)
    (X : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ) :
    let E := (1 : Operator r) ⊗ₖ encodingFiber (I := Fin n) a
    let V := TensorGate (1 : Operator r) U
    let f := fun i : Fin r × Fin n => (i.1, (o, i.2))
    ChannelAmplification ((readoutInstrument U hU a).branch o) r X =
      (V * (E * X * Eᴴ) * Vᴴ).submatrix f f := by
  intro E V f
  let L := (1 : Operator r) ⊗ₖ (U * encodingFiber (I := Fin n) a)
  let K := (1 : Operator r) ⊗ₖ readoutKraus U a o
  have hVE : V * E = L := by
    change ((1 : Operator r) ⊗ₖ U) * ((1 : Operator r) ⊗ₖ encodingFiber a) =
      (1 : Operator r) ⊗ₖ (U * encodingFiber a)
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hstate : V * (E * X * Eᴴ) * Vᴴ = L * X * Lᴴ := by
    rw [← hVE, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hentry (i j : Fin r × Fin n) : L (f i) j = K i j := by
    have hrow : (U * encodingFiber (I := Fin n) a) (o, i.2) j.2 = U (o, i.2) (a, j.2) := by
      simp only [Matrix.mul_apply, encodingFiber_apply]
      exact sum_fiber_mul_right (a, j.2) _
    change ((1 : Operator r) ⊗ₖ (U * encodingFiber a)) (f i) j =
      ((1 : Operator r) ⊗ₖ readoutKraus U a o) i j
    simp only [Matrix.kroneckerMap_apply]
    change (1 : Operator r) i.1 j.1 * (U * encodingFiber (I := Fin n) a) (o, i.2) j.2 =
      (1 : Operator r) i.1 j.1 * readoutKraus U a o i.2 j.2
    rw [hrow, readoutKraus]
  have hrestrict : (L * X * Lᴴ).submatrix f f = K * X * Kᴴ := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hentry]
  change ChannelAmplification (conjBranch (readoutKraus U a o)) r X =
    (V * (E * X * Eᴴ) * Vᴴ).submatrix f f
  rw [hstate, hrestrict, channelAmplification_conjBranch] <;> rfl

/-- For two unitary implementations with the same initialized ancilla and
readout label, the actual readout branch has mass and conditioned error
budget equal to half the input error plus the unitary operator-norm error. -/
public theorem common_readout_target_precision {r m n : ℕ}
    (U V : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin m × Fin n) ℂ) (a o : Fin m)
    (X Y : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (hX1 : Matrix.trace X = 1) (hY1 : Matrix.trace Y = 1)
    (η ξ : ℝ) (hprep : Matrix.traceNorm (X - Y) ≤ η) (hgate : ‖U - V‖ ≤ ξ) :
    let A := ChannelAmplification ((readoutInstrument U hU a).branch o) r X
    let B := ChannelAmplification ((readoutInstrument V hV a).branch o) r Y
    let p := (Matrix.trace A).re
    let q := (Matrix.trace B).re
    let b := η / 2 + ξ
    p ≤ 1 ∧ Matrix.traceNorm (A - B) + |p - q| ≤ 2 * b ∧ |p - q| ≤ b ∧
      (q = 0 → B = 0 ∧ normalizedPositiveBranch B = 0 ∧ p ≤ b) ∧
      (b < q → q - b ≤ p ∧ 0 < p ∧
        Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) / 2
          ≤ b / max p q) := by
  intro A B p q b
  let E := (1 : Operator r) ⊗ₖ encodingFiber (I := Fin n) a
  let Uref := TensorGate (1 : Operator r) U
  let Vref := TensorGate (1 : Operator r) V
  let EX := E * X * Eᴴ
  let EY := E * Y * Eᴴ
  let ZX := Uref * EX * Urefᴴ
  let ZY := Vref * EY * Vrefᴴ
  have hE0 : (encodingFiber (I := Fin n) a)ᴴ * encodingFiber (I := Fin n) a =
      (1 : Operator n) := by
    exact encodingFiber_isIsometry (I := Fin n) a
  have hE : Eᴴ * E = 1 := by
    dsimp only [E]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, hE0, Matrix.one_kronecker_one]
  have hUref : Uref ∈ Matrix.unitaryGroup (Fin r × (Fin m × Fin n)) ℂ :=
    tensorGate_unitary (Matrix.unitaryGroup (Fin r) ℂ).one_mem hU
  have hVref : Vref ∈ Matrix.unitaryGroup (Fin r × (Fin m × Fin n)) ℂ :=
    tensorGate_unitary (Matrix.unitaryGroup (Fin r) ℂ).one_mem hV
  have hUiso : Urefᴴ * Uref = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hUref)
  have hViso : Vrefᴴ * Vref = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hVref)
  have hZX : ZX.PosSemidef := (hX.mul_mul_conjTranspose_same E).mul_mul_conjTranspose_same Uref
  have hZY : ZY.PosSemidef := (hY.mul_mul_conjTranspose_same E).mul_mul_conjTranspose_same Vref
  have hTraceX : Matrix.trace ZX = 1 :=
    (trace_isometry_conjugation Uref hUiso EX).trans
      ((trace_isometry_conjugation E hE X).trans hX1)
  have hTraceY : Matrix.trace ZY = 1 :=
    (trace_isometry_conjugation Vref hViso EY).trans
      ((trace_isometry_conjugation E hE Y).trans hY1)
  have htrace : (Matrix.trace ZX).re = (Matrix.trace ZY).re := by rw [hTraceX, hTraceY]
  have hEmbedDiff : EX - EY = E * (X - Y) * Eᴴ := by
    change E * X * Eᴴ - E * Y * Eᴴ = E * (X - Y) * Eᴴ
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hInput : Matrix.traceNorm (Uref * (EX - EY) * Urefᴴ) ≤ η := by
    rw [traceNorm_isometry_conjugation Uref hUiso, hEmbedDiff, traceNorm_isometry_conjugation E hE]
    exact hprep
  have hYN : Matrix.traceNorm EY = 1 := by
    change Matrix.traceNorm (E * Y * Eᴴ) = 1
    rw [traceNorm_isometry_conjugation E hE, posSemidef_traceNorm_eq_re hY, hY1, Complex.one_re]
  have hGateRef : ‖Uref - Vref‖ ≤ ξ := by
    change ‖TensorGate (1 : Operator r) U - TensorGate (1 : Operator r) V‖ ≤ ξ
    rw [tensorGate_sub_right, l2_norm_tensorGate]
    calc
      _ ≤ 1 * ‖U - V‖ := mul_le_mul_of_nonneg_right l2_norm_one_le (norm_nonneg _)
      _ ≤ ξ := by rw [one_mul]; exact hgate
  have hGateOut : Matrix.traceNorm (Uref * EY * Urefᴴ - Vref * EY * Vrefᴴ) ≤ 2 * ξ := by
    have h := oaa_traceNorm_conjugation_error Uref Vref EY
      (l2_norm_unitary_le_one hUref) (l2_norm_unitary_le_one hVref)
    rw [hYN, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hGateRef (by norm_num))
  have hSplit : ZX - ZY = Uref * (EX - EY) * Urefᴴ +
      (Uref * EY * Urefᴴ - Vref * EY * Vrefᴴ) := by
    simp only [ZX, ZY, mul_sub, sub_mul]
    abel
  have hPre : Matrix.traceNorm (ZX - ZY) ≤ η + 2 * ξ := by
    rw [hSplit]
    exact (Matrix.traceNorm_add_le _ _).trans (add_le_add hInput hGateOut)
  let f := fun i : Fin r × Fin n => (i.1, (o, i.2))
  have hAread : A = ZX.submatrix f f := amplified_readout_eq_submatrix U hU a o X
  have hBread : B = ZY.submatrix f f := amplified_readout_eq_submatrix V hV a o Y
  have hJoint := (common_fiber_joint_budget o ZX ZY hZX hZY htrace).trans hPre
  change Matrix.traceNorm (ZX.submatrix f f - ZY.submatrix f f) +
    |(Matrix.trace (ZX.submatrix f f)).re - (Matrix.trace (ZY.submatrix f f)).re| ≤ η + 2 * ξ at hJoint
  rw [← hAread, ← hBread] at hJoint
  change Matrix.traceNorm (A - B) + |p - q| ≤ η + 2 * ξ at hJoint
  have hJoint' : Matrix.traceNorm (A - B) + |p - q| ≤ 2 * b := by
    change Matrix.traceNorm (A - B) + |p - q| ≤ 2 * (η / 2 + ξ)
    linarith only [hJoint]
  have htraceNorm : |p - q| ≤ Matrix.traceNorm (A - B) := by
    change |(Matrix.trace A).re - (Matrix.trace B).re| ≤ Matrix.traceNorm (A - B)
    rw [← Complex.sub_re, ← Matrix.trace_sub]
    exact (Complex.abs_re_le_norm _).trans (Matrix.abs_trace_le_traceNorm _)
  have hmass : |p - q| ≤ b := by linarith only [htraceNorm, hJoint']
  have hA : A.PosSemidef := by rw [hAread]; exact hZX.submatrix f
  have hB : B.PosSemidef := by rw [hBread]; exact hZY.submatrix f
  have htni := amplification_trace_nonincreasing ((readoutInstrument U hU a).branch o)
    ((readoutInstrument U hU a).tni o) X hX
  rw [hX1, Complex.one_re] at htni
  refine ⟨htni, hJoint', hmass, ?_, ?_⟩
  · intro hzero
    have him : (Matrix.trace B).im = 0 := (RCLike.nonneg_iff.mp hB.trace_nonneg).2
    have hraw := hB.trace_eq_zero_iff.mp (Complex.ext hzero him)
    exact ⟨hraw, by simp [normalizedPositiveBranch, hraw],
      by linarith only [hzero, (abs_le.mp hmass).2]⟩
  · intro hgap
    have hfloor : q - b ≤ p := by linarith only [(abs_le.mp hmass).1]
    have hp : 0 < p := (sub_pos.mpr hgap).trans_le hfloor
    have hb : 0 ≤ b := (abs_nonneg (p - q)).trans hmass
    have hq : 0 < q := hb.trans_lt hgap
    have hnorm := normalized_positive_branch_distance (Fin r × Fin n) A B hA hB hp hq
    change Matrix.traceNorm (normalizedPositiveBranch A - normalizedPositiveBranch B) ≤
      (Matrix.traceNorm (A - B) + |p - q|) / max p q at hnorm
    have hout := hnorm.trans
      (div_le_div_of_nonneg_right hJoint' ((le_of_lt hq).trans (le_max_right p q)))
    refine ⟨hfloor, hp, ?_⟩
    calc
      _ ≤ ((2 * b) / max p q) / 2 := by linarith only [hout]
      _ = b / max p q := by ring

/-- A left inverse with bounded operator norm gives a uniform raw mass lower
bound on every joint density, including mixed or entangled inputs. -/
public theorem conjugation_mass_lower_of_left_inverse {n r : ℕ}
    (K L : Operator n) (C : ℝ) (hC : 0 < C) (hL : ‖L‖ ≤ C) (hLK : L * K = 1)
    (X : Matrix (Fin r × Fin n) (Fin r × Fin n) ℂ) (hX : X.PosSemidef)
    (htrace : Matrix.trace X = 1) :
    1 / C ^ 2 ≤ (Matrix.trace (ChannelAmplification (conjBranch K) r X)).re := by
  let Kref := TensorGate (1 : Operator r) K
  let Lref := TensorGate (1 : Operator r) L
  let A := ChannelAmplification (conjBranch K) r X
  have hA : A.PosSemidef := completelyPositive_conjBranch K r X hX
  have hAeq : A = Kref * X * Krefᴴ := channelAmplification_conjBranch K r X
  have hinv : Lref * Kref = 1 := by
    change TensorGate (1 : Operator r) L * TensorGate (1 : Operator r) K = 1
    rw [tensorGate_mul, Matrix.one_mul, hLK, tensorGate_one]
  have hinvAdj : Krefᴴ * Lrefᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hinv, Matrix.conjTranspose_one]
  have hrec : Lref * A * Lrefᴴ = X := by
    calc
      _ = (Lref * Kref) * X * (Krefᴴ * Lrefᴴ) := by
        rw [hAeq]
        simp only [Matrix.mul_assoc]
      _ = X := by rw [hinv, hinvAdj, Matrix.one_mul, Matrix.mul_one]
  have hnorm : ‖Lref‖ ≤ C := by
    dsimp only [Lref]
    rw [l2_norm_tensorGate]
    calc
      _ ≤ 1 * ‖L‖ := mul_le_mul_of_nonneg_right l2_norm_one_le (norm_nonneg _)
      _ = ‖L‖ := one_mul _
      _ ≤ C := hL
  have hnormAdj : ‖Lrefᴴ‖ ≤ C := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hnorm
  have hTrX : Matrix.traceNorm X = 1 := by
    rw [posSemidef_traceNorm_eq_re hX, htrace, Complex.one_re]
  have hbound : 1 ≤ C ^ 2 * Matrix.traceNorm A := by
    calc
      1 = Matrix.traceNorm (Lref * A * Lrefᴴ) := by rw [hrec, hTrX]
      _ ≤ Matrix.traceNorm (Lref * A) * ‖Lrefᴴ‖ :=
        Matrix.traceNorm_mul_le_traceNorm_opNorm _ _
      _ ≤ (‖Lref‖ * Matrix.traceNorm A) * ‖Lrefᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.traceNorm_mul_le_opNorm_traceNorm _ _) (norm_nonneg _)
      _ ≤ (C * Matrix.traceNorm A) * C :=
        mul_le_mul (mul_le_mul_of_nonneg_right hnorm (Matrix.traceNorm_nonneg _))
          hnormAdj (norm_nonneg _) (mul_nonneg hC.le (Matrix.traceNorm_nonneg _))
      _ = _ := by ring
  rw [posSemidef_traceNorm_eq_re hA] at hbound
  exact (div_le_iff₀ (sq_pos_of_pos hC)).mpr (by simpa only [mul_comm] using hbound)

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
