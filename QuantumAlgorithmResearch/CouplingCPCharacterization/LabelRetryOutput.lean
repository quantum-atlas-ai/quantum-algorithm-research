import QuantumAlgorithmResearch.CouplingCPCharacterization.LabelRetrySemantics
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Uniform raw-matrix output of the actual bounded measured/reset label retry -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 2000000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Classical

/-- The CPTP channel of the same literal program, forgetting its internal
classical record but retaining every syntax-generated Kraus leaf. -/
noncomputable def labelRetryChannel {q N : ℕ} (label : Fin q → Fin N)
    (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n k : ℕ) : QuantumChannel (2 ^ N) (2 ^ N) :=
  (observedInstrument 1 (by simp)
    (relabelObserved (bitVecEquiv N) (labelRetryProgram label flag work n k))
    (relabelObserved_wellFormed _ _
      (labelRetryProgram_wellFormed label flag work hd hw n k))).forget

theorem labelRetryChannel_map {q N : ℕ} (label : Fin q → Fin N)
    (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n k : ℕ) :
    (labelRetryChannel label flag work hd hw n k).map =
      labelQuantumMap (labelRetryProgram label flag work n k) := rfl

/-- Every actual failed attempt returns the same clean frame, so its scalar
mass can be propagated through the genuine continuation map. -/
theorem labelRetryCore_raw_output {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 2 ^ q) (k : ℕ) (x y : Reg N)
    (hxl : ∀ i, x (label i) = false) (hxf : x flag = false) (hxc : ∀ w ∈ work, x w = false)
    (hyl : ∀ i, y (label i) = false) (hyf : y flag = false) (hyc : ∀ w ∈ work, y w = false) :
    let e := bitVecEquiv N
    let f : ℂ := ((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)
    labelQuantumMap (labelRetryCore label flag work n k) (Matrix.single (e x) (e y) 1) =
      ((1 - f ^ k) / (n : ℂ)) • labelPair (labelSelectedFiber label x n 1) (labelSelectedFiber label y n 1) +
        f ^ k • Matrix.single (e x) (e y) 1 := by
  let E : Operator (2 ^ N) := Matrix.single (bitVecEquiv N x) (bitVecEquiv N y) 1
  let B := labelPair (labelSelectedFiber label x n 1) (labelSelectedFiber label y n 1)
  let f : ℂ := ((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)
  let mass : ℂ := ((2 ^ q : ℕ) : ℂ)⁻¹
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn0)
  have hm' : (((2 ^ q : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (pow_pos (by decide : 0 < 2) q))
  have hrel : (n : ℂ) * mass = 1 - f := by
    dsimp only [mass, f]
    rw [Nat.cast_sub hn]
    field_simp
    ring
  obtain ⟨hfalse, htrue⟩ := labelTrialBranch_raw_endpoint label hinj flag work hd hw n hn x y
    hxl hxf hxc hyl hyf hyc
  change labelTrialBranch label flag work n false E = f • E at hfalse
  change labelTrialBranch label flag work n true E = mass • B at htrue
  change labelQuantumMap (labelRetryCore label flag work n k) E =
    ((1 - f ^ k) / (n : ℂ)) • B + f ^ k • E
  induction k with
  | zero => simp [labelRetryCore]
  | succ k ih =>
    have hcoef : mass + f * ((1 - f ^ k) / (n : ℂ)) = (1 - f ^ (k + 1)) / (n : ℂ) := by
      apply (eq_div_iff hn').mpr
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hn', mul_comm mass (n : ℂ), hrel, pow_succ]
      ring
    rw [labelRetryCore_map_succ, htrue, hfalse, map_smul, ih, smul_add, smul_smul, smul_smul,
      ← add_assoc, ← add_smul, hcoef, ← pow_succ']

/-- The actual power-of-two early return is the emitted H word with no trial measurements. -/
theorem labelPowerLabel_raw_output {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (x y : Reg N)
    (hx : ∀ i, x (label i) = false) (hy : ∀ i, y (label i) = false) :
    labelQuantumMap (labelPrepend (labelFairWord label) (.halt true))
      (Matrix.single (bitVecEquiv N x) (bitVecEquiv N y) 1) =
      ((2 ^ q : ℕ) : ℂ)⁻¹ • labelPair
        (labelSelectedFiber label x (2 ^ q) 1) (labelSelectedFiber label y (2 ^ q) 1) := by
  rw [labelQuantumMap_prepend, labelQuantumMap_halt, ← labelPair_ket, labelPair_conjugate]
  have hvec (z : Reg N) (hz : ∀ i, z (label i) = false) :
      ApplyGate (finiteCodeWordMatrix N (labelFairWord label)) (Qatlib.Foundations.PureStateMath.Ket z) =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ q • labelSelectedFiber label z (2 ^ q) 1 := by
    simpa [finite_phase_word_run, labelSelectedFiber] using labelFairWord_vector label hinj z hz
  rw [hvec x hx, hvec y hy, labelPair_smul]
  congr 1
  have hs : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  rw [star_pow, hs, ← mul_pow, ← _root_.mul_inv_rev, ← pow_two, sqrt2_sq, inv_pow]
  norm_cast

/-- Complete bounded-retry output for every effective label size and valid retry
count, including ultimate failure, arbitrary outside raw matrix units and q=0. -/
theorem labelRetryProgram_raw_output {q N : ℕ} (label : Fin q → Fin N)
    (hinj : Function.Injective label) (flag : Fin N) (work : List (Fin N))
    (hd : (flag :: ((List.finRange q).map label ++ work)).Nodup)
    (hw : q - 1 ≤ work.length) (n : ℕ) (hn0 : 0 < n) (hn : n ≤ 2 ^ q)
    (k : ℕ) (hk : 0 < k) (x y : Reg N)
    (hxl : ∀ i, x (label i) = false) (hxf : x flag = false) (hxc : ∀ w ∈ work, x w = false)
    (hyl : ∀ i, y (label i) = false) (hyf : y flag = false) (hyc : ∀ w ∈ work, y w = false) :
    let e := bitVecEquiv N
    let f : ℂ := ((2 ^ q - n : ℕ) : ℂ) / ((2 ^ q : ℕ) : ℂ)
    labelQuantumMap (labelRetryProgram label flag work n k) (Matrix.single (e x) (e y) 1) =
      ((1 - f ^ k) / (n : ℂ)) • labelPair (labelSelectedFiber label x n 1) (labelSelectedFiber label y n 1) +
        f ^ k • Matrix.single (e x) (e y) 1 := by
  by_cases hp : n = 2 ^ q
  · subst n
    simpa [labelRetryProgram, zero_pow (Nat.ne_of_gt hk), div_eq_mul_inv] using
      labelPowerLabel_raw_output label hinj x y hxl hyl
  · unfold labelRetryProgram
    rw [if_neg hp]
    exact labelRetryCore_raw_output label hinj flag work hd hw n hn0 hn k x y
      hxl hxf hxc hyl hyf hyc

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
