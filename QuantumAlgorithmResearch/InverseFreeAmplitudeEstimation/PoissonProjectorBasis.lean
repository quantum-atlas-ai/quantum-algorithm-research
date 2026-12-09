import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonBlockGeometry
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonRankOneTransport
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge

/-! # Producing an arbitrary-rank Poisson projector basis

The spectral unitary is produced from the supplied orthogonal projector in the
original `Fin d`. Every zero eigenvalue supplies a phase coordinate; one accepted
eigenvector supplies the reference, and all remaining accepted eigenvectors are
retained as the dormant identity block. No target-identity certificate or
caller-supplied completion is assumed. The final known rotation acts only on
the active block, using the already proved explicit rank-one preparation.

The intermediate spectral and reference-basis interfaces have independent
full-type Tests as well as the final block producer.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Matrix
open scoped Classical

private theorem projector_eigenvalues_binary {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (i : Fin d) :
    (show Pi.IsHermitian from hPi.2).eigenvalues i = 0 ∨
      (show Pi.IsHermitian from hPi.2).eigenvalues i = 1 := by
  let hH : Pi.IsHermitian := hPi.isSelfAdjoint.isHermitian
  let u : Qatlib.Foundations.PureStateMath.QState (Fin d) := fun j => hH.eigenvectorBasis i j
  have he : Pi *ᵥ u = (hH.eigenvalues i : ℂ) • u := hH.mulVec_eigenvectorBasis i
  have hu : u ≠ 0 := by
    intro hz
    have heq : hH.eigenvectorBasis i = 0 := by ext j; exact congrFun hz j
    exact hH.eigenvectorBasis.orthonormal.ne_zero i heq
  have hh := congrArg (fun A : Operator d => A *ᵥ u) hPi.1
  change (Pi * Pi) *ᵥ u = Pi *ᵥ u at hh
  rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he, smul_smul] at hh
  have hs : (hH.eigenvalues i : ℂ) * (hH.eigenvalues i : ℂ) =
      (hH.eigenvalues i : ℂ) := (smul_left_injective ℂ hu) hh
  have hsR : hH.eigenvalues i ^ 2 = hH.eigenvalues i := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, pow_two] using congrArg Complex.re hs
  rcases mul_eq_zero.mp
    (show hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 by nlinarith only [hsR])
    with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- A produced unitary eigenbasis, its binary real eigenvalues, both nonempty
spectral sectors, and the actual original-space rank. -/
theorem poisson_projector_spectral_basis {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) :
    ∃ (t : Fin d → ℝ) (V : Operator d),
      V ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      (∀ i, t i = 0 ∨ t i = 1) ∧
      (∃ i, t i = 0) ∧ (∃ i, t i = 1) ∧
      Pi * V = V * Matrix.diagonal (fun i => (t i : ℂ)) ∧
      Matrix.rank Pi = Fintype.card {i : Fin d // t i ≠ 0} := by
  classical
  let hH : Pi.IsHermitian := hPi.isSelfAdjoint.isHermitian
  let t : Fin d → ℝ := hH.eigenvalues
  let V : Operator d := hH.eigenvectorUnitary
  let D : Operator d := Matrix.diagonal (fun i => (t i : ℂ))
  have hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ := hH.eigenvectorUnitary.property
  have hVV : V.conjTranspose * V = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hV
  have hVV' : V * V.conjTranspose = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hV
  have hspec : Pi = V * D * V.conjTranspose := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal, V, D, t] using hH.spectral_theorem
  have hbin : ∀ i, t i = 0 ∨ t i = 1 := projector_eigenvalues_binary Pi hPi
  have ht0 : ∃ i, t i = 0 := by
    by_contra h
    have ht : t = fun _ => 1 := by
      funext i
      exact (hbin i).resolve_left (fun hi => h ⟨i, hi⟩)
    have hD : D = 1 := by simp [D, ht]
    exact h1 (by rw [hspec, hD, Matrix.mul_one, hVV'])
  have ht1 : ∃ i, t i = 1 := by
    by_contra h
    have ht : t = 0 := by
      funext i
      exact (hbin i).resolve_right (fun hi => h ⟨i, hi⟩)
    have hD : D = 0 := by simp [D, ht]
    exact h0 (by rw [hspec, hD, Matrix.mul_zero, Matrix.zero_mul])
  refine ⟨t, V, hV, hbin, ht0, ht1, ?_, hH.rank_eq_card_non_zero_eigs⟩
  rw [hspec]
  simp only [Matrix.mul_assoc, hVV, Matrix.mul_one, D]

-- Move the distinguished `none` from the active/reference side to the accepted
-- sector, while keeping every zero and every remaining accepted coordinate.
private def referenceShuffle (n r : ℕ) :
    (Option (Fin n) ⊕ Fin r) ≃ (Fin n ⊕ Option (Fin r)) where
  toFun
    | .inl none => .inr none
    | .inl (some i) => .inl i
    | .inr i => .inr (some i)
  invFun
    | .inl i => .inl (some i)
    | .inr none => .inl none
    | .inr (some i) => .inr i
  left_inv x := by
    rcases x with x | x
    · cases x <;> rfl
    · rfl
  right_inv x := by
    rcases x with x | x
    · rfl
    · cases x <;> rfl

private theorem reference_diagonal (n : ℕ) :
    Matrix.diagonal (Fin.cases (1 : ℂ) (fun _ : Fin n => 0)) =
      outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin (n + 1))) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.diagonal_apply, outerProduct, Qatlib.Foundations.PureStateMath.Ket, eq_comm]
  · refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.diagonal_apply, outerProduct, Qatlib.Foundations.PureStateMath.Ket, eq_comm]

/-- Produce the complete reference/kernel/accepted-complement decomposition,
before rotating the reference to the Poisson anchor. `n` is the full kernel
dimension and `r + 1` is the full projector rank, for arbitrary projector rank. -/
theorem poisson_projector_reference_basis {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) :
    ∃ (n r : ℕ) (e : (Fin (n + 1) ⊕ Fin r) ≃ Fin d) (V : Operator d),
      0 < n ∧ V ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      Pi * V = V * poissonBlockGate e (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin (n + 1)))) ∧
      d = n + 1 + r ∧ Matrix.rank Pi = r + 1 := by
  classical
  obtain ⟨t, V, hV, hbin, ht0, ⟨j, hj⟩, hPV, hrank⟩ :=
    poisson_projector_spectral_basis Pi hPi h0 h1
  let Z := {i : Fin d // t i = 0}
  let A := {i : Fin d // t i ≠ 0}
  let a : A := ⟨j, by rw [hj]; exact one_ne_zero⟩
  let R := {i : A // i ≠ a}
  let n := Fintype.card Z
  let r := Fintype.card R
  let zE : Fin n ≃ Z := (Fintype.equivFin Z).symm
  let aE : Option (Fin r) ≃ A :=
    (Equiv.optionCongr (Fintype.equivFin R).symm).trans (Equiv.optionSubtypeNe a)
  let e : (Fin (n + 1) ⊕ Fin r) ≃ Fin d :=
    ((Equiv.sumCongr (finSuccEquiv n) (Equiv.refl (Fin r))).trans
      (referenceShuffle n r)).trans
      ((Equiv.sumCongr zE aE).trans (Equiv.sumCompl (fun i : Fin d => t i = 0)))
  have hn : 0 < n := by
    apply Fintype.card_pos_iff.mpr
    obtain ⟨i, hi⟩ := ht0
    exact ⟨⟨i, hi⟩⟩
  have href : t (e (.inl 0)) = 1 := by
    change t j = 1
    exact hj
  have hzero (i : Fin n) : t (e (.inl i.succ)) = 0 := by
    simpa [e, referenceShuffle, Equiv.sumCompl] using (zE i).property
  have hdorm (i : Fin r) : t (e (.inr i)) = 1 := by
    have hi : t (e (.inr i)) ≠ 0 := by
      change t ((Fintype.equivFin R).symm i).val.val ≠ 0
      exact ((Fintype.equivFin R).symm i).val.property
    exact (hbin _).resolve_left hi
  let b : (Fin (n + 1) ⊕ Fin r) → ℂ :=
    Sum.elim (Fin.cases 1 (fun _ => 0)) (fun _ => 1)
  have hvals (i : Fin (n + 1) ⊕ Fin r) : (t (e i) : ℂ) = b i := by
    rcases i with i | i
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp [href, b]
      · simp [hzero, b]
    · simp [hdorm, b]
  have hblock : Matrix.fromBlocks (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin (n + 1))))
      0 0 (1 : Operator r) = Matrix.diagonal b := by
    rw [← reference_diagonal n]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [b, Matrix.fromBlocks, Matrix.diagonal_apply, Matrix.one_apply]
  have hback : relabelGate e.symm (Matrix.diagonal (fun i => (t i : ℂ))) =
      Matrix.fromBlocks (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin (n + 1))))
        0 0 (1 : Operator r) := by
    change (Matrix.diagonal (fun i => (t i : ℂ))).submatrix e e = _
    rw [Matrix.submatrix_diagonal_equiv, hblock]
    congr 1
    funext i
    exact hvals i
  have hD : Matrix.diagonal (fun i => (t i : ℂ)) =
      poissonBlockGate e (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin (n + 1)))) := by
    unfold poissonBlockGate
    rw [← hback]
    simpa only [Equiv.symm_symm] using
      (relabelGate_relabelGate e.symm (Matrix.diagonal (fun i => (t i : ℂ)))).symm
  have hdim : d = n + 1 + r := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr e).symm
  have hcount : Fintype.card A = r + 1 := by
    simpa only [Fintype.card_option, Fintype.card_fin] using (Fintype.card_congr aE).symm
  refine ⟨n, r, e, V, hn, hV, ?_, hdim, hrank.trans hcount⟩
  rw [← hD]
  exact hPV

/-- G103: produce the full Poisson block basis of an arbitrary nonzero,
nonidentity orthogonal projector in its original data space. The active block
has the entire kernel plus one accepted reference; the dormant accepted block
has size `rank Pi - 1`. Both offset endpoints are included. -/
theorem poisson_projector_block_basis {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (m : ℝ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ∃ (n r : ℕ) (e : (Fin (n + 1) ⊕ Fin r) ≃ Fin d) (W : Operator d),
      0 < n ∧ W ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      Pi * W = W * poissonBlockGate e (poissonOffsetProjector n m) ∧
      d = n + 1 + r ∧ Matrix.rank Pi = r + 1 := by
  obtain ⟨n, r, e, V, hn, hV, hPV, hdim, hrank⟩ :=
    poisson_projector_reference_basis Pi hPi h0 h1
  let R : Operator (n + 1) := poissonRankOneRotation n m (Qatlib.Foundations.PureStateMath.Ket (0 : Fin (n + 1)))
  have hR : R ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
    (poisson_rankOne_rotation n hn m hm0 hm1 (Qatlib.Foundations.PureStateMath.Ket 0) (normalized_ket 0)).1
  have hER : outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin (n + 1))) * R =
      R * poissonOffsetProjector n m := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    simpa only [ApplyGate, Matrix.mulVec_mulVec] using
      poisson_rankOne_projected_state_transport n hn m hm0 hm1
        (Qatlib.Foundations.PureStateMath.Ket 0) (normalized_ket 0) x
  let W : Operator d := V * poissonBlockGate e R
  refine ⟨n, r, e, W, hn,
    (Matrix.unitaryGroup (Fin d) ℂ).mul_mem hV (poisson_block_gate_unitary e R hR),
    ?_, hdim, hrank⟩
  change Pi * (V * poissonBlockGate e R) =
    (V * poissonBlockGate e R) * poissonBlockGate e (poissonOffsetProjector n m)
  calc
    _ = (Pi * V) * poissonBlockGate e R := (Matrix.mul_assoc _ _ _).symm
    _ = (V * poissonBlockGate e (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin (n + 1))))) *
        poissonBlockGate e R := by rw [hPV]
    _ = V * poissonBlockGate e (outerProduct (Qatlib.Foundations.PureStateMath.Ket (0 : Fin (n + 1))) * R) := by
      rw [Matrix.mul_assoc, ← poisson_block_gate_mul]
    _ = V * poissonBlockGate e (R * poissonOffsetProjector n m) := by rw [hER]
    _ = _ := by rw [poisson_block_gate_mul, Matrix.mul_assoc]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
