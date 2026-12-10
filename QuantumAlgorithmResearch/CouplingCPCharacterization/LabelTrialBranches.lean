import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelTrialSemantics
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Exact raw-input maps of the actual accepted/failed label trial -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Classical

/-- Cross rank-one operator, with the same physical-to-numeric coordinate map on both factors. -/
noncomputable def labelPair {N : ℕ} (u v : Qatlib.Foundations.PureStateMath.QState (Reg N)) : Operator (2 ^ N) :=
  Matrix.vecMulVec (relabelState (bitVecEquiv N) u)
    (fun i => star (relabelState (bitVecEquiv N) v i))

@[simp] theorem labelPair_zero_left {N : ℕ} (v : Qatlib.Foundations.PureStateMath.QState (Reg N)) : labelPair 0 v = 0 := by
  ext a b
  simp [labelPair, Matrix.vecMulVec_apply, relabelState_apply]

@[simp] theorem labelPair_zero_right {N : ℕ} (u : Qatlib.Foundations.PureStateMath.QState (Reg N)) : labelPair u 0 = 0 := by
  ext a b
  simp [labelPair, Matrix.vecMulVec_apply, relabelState_apply]

theorem labelPair_ket {N : ℕ} (x y : Reg N) :
    labelPair (Qatlib.Foundations.PureStateMath.Ket x) (Qatlib.Foundations.PureStateMath.Ket y) = Matrix.single (bitVecEquiv N x) (bitVecEquiv N y) 1 := by
  have hk (z : Reg N) : relabelState (bitVecEquiv N) (Qatlib.Foundations.PureStateMath.Ket z) = Qatlib.Foundations.PureStateMath.Ket (bitVecEquiv N z) := by
    funext i
    simp [relabelState_apply, Qatlib.Foundations.PureStateMath.Ket, Equiv.symm_apply_eq]
  unfold labelPair
  rw [hk, hk]
  ext a b
  by_cases ha : a = bitVecEquiv N x <;> by_cases hb : b = bitVecEquiv N y <;>
    simp [Matrix.vecMulVec_apply, Qatlib.Foundations.PureStateMath.Ket, Matrix.single, ha, hb, eq_comm]

private theorem pair_conjugate {D : ℕ} (U : Operator D) (u v : Qatlib.Foundations.PureStateMath.QState (Fin D)) :
    U * Matrix.vecMulVec u (fun i => star (v i)) * U.conjTranspose =
      Matrix.vecMulVec (U *ᵥ u) (fun i => star ((U *ᵥ v) i)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  congr 1
  funext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

theorem labelPair_conjugate {N : ℕ} (U : Matrix (Reg N) (Reg N) ℂ) (u v : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    relabelGate (bitVecEquiv N) U * labelPair u v * (relabelGate (bitVecEquiv N) U).conjTranspose =
      labelPair (ApplyGate U u) (ApplyGate U v) := by
  unfold labelPair
  rw [pair_conjugate]
  congr 1
  · exact applyGate_relabelGate _ _ _
  · funext i
    rw [show relabelGate (bitVecEquiv N) U *ᵥ relabelState (bitVecEquiv N) v =
      relabelState (bitVecEquiv N) (ApplyGate U v) from applyGate_relabelGate _ _ _]

theorem labelPair_smul {N : ℕ} (c : ℂ) (u v : Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    labelPair (c • u) (c • v) = (c * star c) • labelPair u v := by
  ext a b
  simp only [labelPair, Matrix.vecMulVec_apply, relabelState_apply,
    Pi.smul_apply, smul_eq_mul, star_mul, Matrix.smul_apply]
  ring

theorem labelPair_sum {N : ℕ} {J K : Type*} [Fintype J] [Fintype K]
    (u : J → Qatlib.Foundations.PureStateMath.QState (Reg N)) (v : K → Qatlib.Foundations.PureStateMath.QState (Reg N)) :
    labelPair (∑ j, u j) (∑ k, v k) = ∑ j, ∑ k, labelPair (u j) (v k) := by
  ext a b
  simp [labelPair, Matrix.vecMulVec_apply, relabelState_apply, Finset.sum_apply,
    Matrix.sum_apply, Finset.sum_mul_sum]

private theorem label_fair_mass (q : ℕ) :
    (((Real.sqrt 2 : ℂ)⁻¹) ^ q) * star (((Real.sqrt 2 : ℂ)⁻¹) ^ q) =
      ((2 ^ q : ℕ) : ℂ)⁻¹ := by
  have hs : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  rw [star_pow, hs, ← mul_pow]
  have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← _root_.mul_inv_rev, ← pow_two, sqrt2_sq]
  rw [h2, inv_pow]
  norm_cast

/-- A selected fiber is an unnormalized sum, not a free preparation instruction. -/
noncomputable def labelSelectedFiber {q N : ℕ} (label : Fin q → Fin N)
    (x : Reg N) (n : ℕ) (o : Fin 2) : Qatlib.Foundations.PureStateMath.QState (Reg N) :=
  ∑ j : Fin (2 ^ q), if (if j.val < n then (1 : Fin 2) else 0) = o
    then Qatlib.Foundations.PureStateMath.Ket (labelFill label x j) else 0

private theorem flagPair {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn : n ≤ 2 ^ q) (x y : Reg N)
    (hxl : ∀ i, x (label i) = false) (hxf : x flag = false) (hxc : ∀ w ∈ work, x w = false)
    (hyl : ∀ i, y (label i) = false) (hyf : y flag = false) (hyc : ∀ w ∈ work, y w = false)
    (o : Fin 2) :
    labelPair
      (labelResetState flag o (Collapse
        (Run 1 (finiteCodeCircuit N (labelTrialWord label flag work n)) (Qatlib.Foundations.PureStateMath.Ket x))
        (Finset.univ.filter (fun z => labelReadWire flag z = o))))
      (labelResetState flag o (Collapse
        (Run 1 (finiteCodeCircuit N (labelTrialWord label flag work n)) (Qatlib.Foundations.PureStateMath.Ket y))
        (Finset.univ.filter (fun z => labelReadWire flag z = o)))) =
      ((2 ^ q : ℕ) : ℂ)⁻¹ • labelPair (labelSelectedFiber label x n o) (labelSelectedFiber label y n o) := by
  rw [labelTrialFlag_vector label hinj flag work hd hw n hn x hxl hxf hxc,
    labelTrialFlag_vector label hinj flag work hd hw n hn y hyl hyf hyc,
    labelPair_smul, label_fair_mass]
  rfl

/-- Both branches of the same actual one-trial instrument, on arbitrary clean-frame matrix units. -/
theorem labelTrialBranch_selected_pair {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn : n ≤ 2 ^ q) (x y : Reg N)
    (hxl : ∀ i, x (label i) = false) (hxf : x flag = false) (hxc : ∀ w ∈ work, x w = false)
    (hyl : ∀ i, y (label i) = false) (hyf : y flag = false) (hyc : ∀ w ∈ work, y w = false) :
    let e := bitVecEquiv N
    labelTrialBranch label flag work n false (Matrix.single (e x) (e y) 1) =
      ((2 ^ q : ℕ) : ℂ)⁻¹ • (labelEraseChannel ((List.finRange q).map label)).map
        (labelPair (labelSelectedFiber label x n 0) (labelSelectedFiber label y n 0)) ∧
      labelTrialBranch label flag work n true (Matrix.single (e x) (e y) 1) =
        ((2 ^ q : ℕ) : ℂ)⁻¹ • labelPair (labelSelectedFiber label x n 1) (labelSelectedFiber label y n 1) := by
  let U := finiteCodeWordMatrix N (labelTrialWord label flag work n)
  let vx := Run 1 (finiteCodeCircuit N (labelTrialWord label flag work n)) (Qatlib.Foundations.PureStateMath.Ket x)
  let vy := Run 1 (finiteCodeCircuit N (labelTrialWord label flag work n)) (Qatlib.Foundations.PureStateMath.Ket y)
  have hu : relabelGate (bitVecEquiv N) U * labelPair (Qatlib.Foundations.PureStateMath.Ket x) (Qatlib.Foundations.PureStateMath.Ket y) *
      (relabelGate (bitVecEquiv N) U).conjTranspose = labelPair vx vy := by
    simpa only [U, vx, vy, finite_phase_word_run] using labelPair_conjugate U (Qatlib.Foundations.PureStateMath.Ket x) (Qatlib.Foundations.PureStateMath.Ket y)
  have hp (o : Fin 2) : relabelGate (bitVecEquiv N) (labelFlagProjector flag o) * labelPair vx vy *
      (relabelGate (bitVecEquiv N) (labelFlagProjector flag o)).conjTranspose =
      labelPair (Collapse vx (Finset.univ.filter (fun z => labelReadWire flag z = o)))
        (Collapse vy (Finset.univ.filter (fun z => labelReadWire flag z = o))) :=
    labelPair_conjugate (labelFlagProjector flag o) vx vy
  have hsplit := labelTrialBranch_split label flag work n (labelPair (Qatlib.Foundations.PureStateMath.Ket x) (Qatlib.Foundations.PureStateMath.Ket y))
  dsimp only at hsplit
  rw [hu, hp 0, hp 1] at hsplit
  have hzero := flagPair label hinj flag work hd hw n hn x y hxl hxf hxc hyl hyf hyc 0
  have hone := flagPair label hinj flag work hd hw n hn x y hxl hxf hxc hyl hyf hyc 1
  simp only [labelResetState, if_true] at hzero
  simp only [labelResetState, if_neg (by decide : ¬(1 : Fin 2) = 0)] at hone
  rw [labelPair_ket] at hsplit
  dsimp only
  constructor
  · rw [hsplit.1, hzero, LinearMap.map_smul]
  · rw [hsplit.2, labelPair_conjugate, hone]

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
