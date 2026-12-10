import Qatlib.Concepts.QsvtCore.QueryLowerBound.ScalarSignalAccess
import Qatlib.Concepts.BlockEncoding.LCU
import Qatlib.Concepts.GateVocabulary.GateVocab.GateVocabulary
import Mathlib.Analysis.Matrix.PosDef
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.BlockEncoding.EncodingCore.CoordinateFiber
import Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.RefTraceError

/-!
A supplied four-dimensional Halmos oracle for a genuinely one-site Hamiltonian.
The two inputs have the same actual Hamiltonian norm `a` and the same declared
normalization `2*a`.  This is a strictly local specialization of the existing
Proposition 6 mechanism, not a new lower-bound principle.

These are proof-side matrices of a supplied unknown oracle.  No known-word
constructor, classical access to the unknown `h` or offset `a-h`, evolution,
query lower bound, or G5 completion is asserted here.  The scalar identity term
belongs to the general one-site Hamiltonian contract, rather than the current
`PauliChain.full` X/ZZ input grammar.  The physical index order is
`Bool × Bool = ancilla × data`; ancilla `false` is the encoded corner.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosOracle

open Matrix Qatlib
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator

noncomputable def hamiltonian (a h : ℝ) : Matrix Bool Bool ℂ :=
  ((a-h : ℝ) : ℂ) • 1 + (h : ℂ) • PauliX

def normalization (a : ℝ) : ℝ := 2*a

noncomputable def normalizedH (a h : ℝ) : Matrix Bool Bool ℂ :=
  (((normalization a)⁻¹ : ℝ) : ℂ) • hamiltonian a h

/-- The fixed Hadamard basis has eigenvalues `a` and `a-2*h`. -/
def energy (a h : ℝ) (d : Bool) : ℝ := if d then a-2*h else a

noncomputable def energyDiagonal (a h : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun d => (energy a h d : ℂ)

noncomputable def signal (a h : ℝ) (d : Bool) : ℝ :=
  if d then 1/2-h/a else 1/2

noncomputable def signalDiagonal (a h : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun d => (signal a h d : ℂ)

/-- This full direct sum is then put in the actual ancilla-first coordinates. -/
noncomputable def diagonalOracle (a h : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun x y => if x.2=y.2 then
    scalarSignalReflection (signal a h x.2) x.1 y.1 else 0

noncomputable def basisChange : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  TensorGate (1 : Matrix Bool Bool ℂ) Hadamard

noncomputable def oracle (a h : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  basisChange * diagonalOracle a h * basisChangeᴴ

/-- The positive complementary Halmos block, not an arbitrary unitary completion. -/
noncomputable def complementDiagonal (a h : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun d => (Real.sqrt (1-(signal a h d)^2) : ℂ)

noncomputable def complement (a h : ℝ) : Matrix Bool Bool ℂ :=
  Hadamard * complementDiagonal a h * Hadamardᴴ

private theorem norm_conjugate_le {I : Type*} [Fintype I] [DecidableEq I]
    (U A : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    ‖U*A*Uᴴ‖ ≤ ‖A‖ := by
  have hu : ‖U‖ ≤ 1 := l2_norm_unitary_le_one hU
  have hua : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hu
  calc
    ‖U*A*Uᴴ‖ ≤ ‖U*A‖*‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖*‖A‖)*‖Uᴴ‖ := by
      gcongr
      exact Matrix.l2_opNorm_mul _ _
    _ ≤ (1*‖A‖)*1 := by gcongr
    _ = ‖A‖ := by ring

private theorem norm_conjugate_eq {I : Type*} [Fintype I] [DecidableEq I]
    (U A : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    ‖U*A*Uᴴ‖ = ‖A‖ := by
  have hleft : Uᴴ*U=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  refine le_antisymm (norm_conjugate_le U A hU) ?_
  have h := norm_conjugate_le Uᴴ (U*A*Uᴴ) (adjoint_unitary hU)
  have he : Uᴴ*(U*A*Uᴴ)*(Uᴴ)ᴴ=A := by
    calc
      _ = (Uᴴ*U)*A*(Uᴴ*U) := by
        simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = A := by rw [hleft, Matrix.one_mul, Matrix.mul_one]
  rwa [he] at h

theorem energyDiagonal_eq (a h : ℝ) :
    energyDiagonal a h = ((a-h : ℝ) : ℂ) • 1 + (h : ℂ) • PauliZ := by
  ext i j
  cases i <;> cases j <;>
    simp [energyDiagonal, energy, PauliZ]
  all_goals ring

theorem hamiltonian_diagonalization (a h : ℝ) :
    hamiltonian a h = Hadamard * energyDiagonal a h * Hadamardᴴ := by
  rw [energyDiagonal_eq, hadamard_conjTranspose]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hadamard_mul_self, Qatlib.Concepts.GateVocabulary.GateVocab.hadamard_z_conjugation]
  rfl

theorem signal_interval (a h : ℝ) (ha : 0<a) (hh : 0≤h) (hha : h≤a/2)
    (d : Bool) : signal a h d ∈ Set.Icc (0 : ℝ) (1/2) := by
  have hq0 : 0≤h/a := div_nonneg hh ha.le
  have hq1 : h/a≤1/2 := (div_le_iff₀ ha).mpr (by linarith)
  cases d <;> simp only [signal, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> linarith

theorem hamiltonian_posSemidef (a h : ℝ) (ha : 0<a)
    (_hh : 0≤h) (hha : h≤a/2) : (hamiltonian a h).PosSemidef := by
  have hd : (energyDiagonal a h).PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro d
    have hd : 0 ≤ energy a h d := by
      cases d <;> simp only [energy, Bool.false_eq_true, if_false, if_true] <;> linarith
    apply RCLike.ofReal_nonneg.mpr
    exact hd
  rw [hamiltonian_diagonalization]
  exact hd.mul_mul_conjTranspose_same Hadamard

theorem hamiltonian_norm (a h : ℝ) (ha : 0<a)
    (hh : 0≤h) (hha : h≤a/2) : ‖hamiltonian a h‖=a := by
  rw [hamiltonian_diagonalization, norm_conjugate_eq _ _ hadamard_unitary,
    energyDiagonal, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg ha.le).mpr
    intro d
    change ‖(energy a h d : ℂ)‖≤a
    rw [Complex.norm_real, Real.norm_eq_abs]
    cases d <;> simp only [energy, Bool.false_eq_true, if_false, if_true] <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hl := norm_le_pi_norm (fun d : Bool => (energy a h d : ℂ)) false
    simpa only [energy, Bool.false_eq_true, if_false, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ha.le] using hl

theorem signalDiagonal_eq_scaled_energy (a h : ℝ) (ha : 0<a) :
    signalDiagonal a h = (((normalization a)⁻¹ : ℝ) : ℂ) • energyDiagonal a h := by
  ext i j
  cases i <;> cases j <;>
    simp [signalDiagonal, energyDiagonal, signal, energy, normalization]
  all_goals apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  all_goals field_simp [ne_of_gt ha]

theorem normalizedH_diagonalization (a h : ℝ) (ha : 0<a) :
    normalizedH a h = Hadamard * signalDiagonal a h * Hadamardᴴ := by
  rw [normalizedH, hamiltonian_diagonalization,
    signalDiagonal_eq_scaled_energy a h ha]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

theorem diagonalOracle_eq_select (a h : ℝ) :
    diagonalOracle a h = relabelGate (Equiv.prodComm Bool Bool)
      (select fun d : Bool => scalarSignalReflection (signal a h d)) := rfl

theorem diagonalOracle_hermitian (a h : ℝ) : (diagonalOracle a h).IsHermitian := by
  change (diagonalOracle a h)ᴴ=diagonalOracle a h
  ext ⟨s,i⟩ ⟨t,j⟩
  by_cases hij : i=j
  · subst j
    simpa only [diagonalOracle, if_true, Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix Bool Bool ℂ => M s t)
        (scalarSignalReflection_hermitian (signal a h i)).eq
  · simp [diagonalOracle, Matrix.conjTranspose_apply, hij, Ne.symm hij]

theorem diagonalOracle_unitary (a h : ℝ) (ha : 0<a)
    (hh : 0≤h) (hha : h≤a/2) :
    diagonalOracle a h ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [diagonalOracle_eq_select]
  apply relabelGate_mem_unitary
  apply select_unitary
  intro d
  have hd := signal_interval a h ha hh hha d
  exact (scalar_signal_actual_encoding (signal a h d)
    ⟨by linarith [hd.1], by linarith [hd.2]⟩).2.1

theorem basisChange_unitary : basisChange ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
  tensorGate_unitary (Matrix.unitaryGroup Bool ℂ).one_mem hadamard_unitary

theorem oracle_unitary (a h : ℝ) (ha : 0<a) (hh : 0≤h) (hha : h≤a/2) :
    oracle a h ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
  (Matrix.unitaryGroup (Bool × Bool) ℂ).mul_mem
    ((Matrix.unitaryGroup (Bool × Bool) ℂ).mul_mem basisChange_unitary
      (diagonalOracle_unitary a h ha hh hha))
    (adjoint_unitary basisChange_unitary)

theorem oracle_selfAdjoint (a h : ℝ) : (oracle a h).IsHermitian := by
  change (oracle a h)ᴴ=oracle a h
  simp only [oracle, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (diagonalOracle_hermitian a h).eq, Matrix.mul_assoc]

theorem oracle_involution (a h : ℝ) (ha : 0<a) (hh : 0≤h) (hha : h≤a/2) :
    oracle a h * oracle a h=1 := by
  have hu := Matrix.mem_unitaryGroup_iff'.mp (oracle_unitary a h ha hh hha)
  simpa only [Matrix.star_eq_conjTranspose, (oracle_selfAdjoint a h).eq] using hu

/-- Every entry of the full supplied oracle, retaining both ancilla sectors. -/
theorem oracle_entry (a h : ℝ) (s t i j : Bool) :
    oracle a h (s,i) (t,j) =
      (Hadamard * Matrix.diagonal (fun d : Bool =>
        scalarSignalReflection (signal a h d) s t) * Hadamardᴴ) i j := by
  cases t <;> simp [oracle, basisChange, diagonalOracle, TensorGate, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, mul_ite, ite_mul]

theorem complement_posSemidef (a h : ℝ) : (complement a h).PosSemidef := by
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro d
  exact RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg _)

/-- Both diagonal signs and the same positive off-diagonal Halmos block. -/
theorem oracle_block (a h : ℝ) (ha : 0<a) (s t i j : Bool) :
    oracle a h (s,i) (t,j) =
      if s=t then (if s then -(normalizedH a h i j) else normalizedH a h i j)
      else complement a h i j := by
  rw [oracle_entry]
  cases s <;> cases t
  · simpa only [scalarSignalReflection, if_true, Bool.false_eq_true, if_false,
      signalDiagonal] using congrArg (fun M : Matrix Bool Bool ℂ => M i j)
        (normalizedH_diagonalization a h ha).symm
  · rfl
  · rfl
  · have hn : Matrix.diagonal (fun d : Bool =>
          scalarSignalReflection (signal a h d) true true) = -signalDiagonal a h := by
      ext k l
      by_cases hkl : k=l <;>
        simp [scalarSignalReflection, signalDiagonal, hkl]
    rw [hn, Matrix.mul_neg, Matrix.neg_mul, ← normalizedH_diagonalization a h ha]
    rfl

theorem oracle_corner (a h : ℝ) (ha : 0<a) (i j : Bool) :
    oracle a h (false,i) (false,j) =
      ((((2*a)⁻¹ : ℝ) : ℂ) • hamiltonian a h) i j := by
  simpa only [normalizedH, normalization, if_true, Bool.false_eq_true, if_false] using
    oracle_block a h ha false false i j

/-- The explicit positive complementary block squares to `I-A²`. Together
with `oracle_block`, this identifies the full supplied Halmos dilation. -/
theorem complement_square (a h : ℝ) (ha : 0<a) (hh : 0≤h) (hha : h≤a/2) :
    complement a h * complement a h =
      1-normalizedH a h * normalizedH a h := by
  have hsum : normalizedH a h * normalizedH a h +
      complement a h * complement a h = 1 := by
    ext i j
    have hi := congrArg
      (fun M : Matrix (Bool × Bool) (Bool × Bool) ℂ => M (false,i) (false,j))
      (oracle_involution a h ha hh hha)
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      oracle_block a h ha, Matrix.one_apply, add_comm] using hi
  apply eq_sub_iff_add_eq.mpr
  simpa only [add_comm] using hsum

theorem oracle_compressed_corner (a h : ℝ) (ha : 0<a) :
    compress (encodingFiber (I:=Bool) false) (oracle a h)
      (encodingFiber (I:=Bool) false) =
      ((((2*a)⁻¹ : ℝ) : ℂ) • hamiltonian a h) := by
  ext i j
  rw [compress_encodingFiber_eq]
  exact oracle_corner a h ha i j

private noncomputable def trueProjector : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun d => if d then 1 else 0

private theorem trueProjector_norm_le : ‖trueProjector‖≤1 := by
  rw [trueProjector, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ)≤1)).mpr
  intro d
  cases d <;> norm_num

/-- An equality of the entire four-dimensional difference, before conjugation. -/
theorem diagonalOracle_difference (a h : ℝ) :
    diagonalOracle a h-diagonalOracle a 0 =
      TensorGate (scalarSignalReflection (1/2-h/a)-scalarSignalReflection (1/2))
        trueProjector := by
  ext ⟨s,i⟩ ⟨t,j⟩
  cases i <;> cases j <;>
    simp [diagonalOracle, signal, TensorGate, trueProjector]

/-- Distance is transported from a full direct-sum difference, never inferred
from the encoded corner. -/
theorem oracle_distance_channel (a h : ℝ) :
    ‖oracle a h-oracle a 0‖ ≤
      ‖scalarSignalReflection (1/2-h/a)-scalarSignalReflection (1/2)‖ := by
  have he : oracle a h-oracle a 0 =
      basisChange*(diagonalOracle a h-diagonalOracle a 0)*basisChangeᴴ := by
    simp only [oracle, Matrix.mul_sub, Matrix.sub_mul]
  rw [he, norm_conjugate_eq _ _ basisChange_unitary,
    diagonalOracle_difference, l2_norm_tensorGate]
  calc
    _ ≤ ‖scalarSignalReflection (1/2-h/a)-scalarSignalReflection (1/2)‖*1 :=
      mul_le_mul_of_nonneg_left trueProjector_norm_le (norm_nonneg _)
    _ = _ := mul_one _

/-- The fixed-norm, common-normalization family has a full-oracle Lipschitz
bound throughout the closed allowed interval, including `h=0` and `h=a/2`. -/
theorem oracle_distance (a h : ℝ) (ha : 0<a) (hh : 0≤h) (hha : h≤a/2) :
    ‖oracle a h-oracle a 0‖ ≤ 2*h/a := by
  have hx := signal_interval a h ha hh hha true
  change 0≤1/2-h/a ∧ 1/2-h/a≤1/2 at hx
  have hd := scalar_signal_exact_distance_and_central_lipschitz
    (1/2-h/a) (1/2) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by norm_num)
  calc
    ‖oracle a h-oracle a 0‖ ≤
        ‖scalarSignalReflection (1/2-h/a)-scalarSignalReflection (1/2)‖ :=
      oracle_distance_channel a h
    _ = scalarSignalDistance (1/2-h/a) (1/2) := hd.1
    _ ≤ 2*|(1/2-h/a)-(1/2)| :=
      hd.2.2.2.2 (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) (by norm_num)
    _ = 2*h/a := by
      rw [show (1/2-h/a)-(1/2)=-(h/a) by ring, abs_neg,
        abs_of_nonneg (div_nonneg hh ha.le)]
      ring

end QuantumAlgorithmResearch.DenseHistory.OneSiteHalmosOracle
