module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerPhysical
public import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
public import Qatlib.Foundations.PureStateMath.BornBridge.PartialTraceCovariance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Query-free readout of the accepted conditional G14 density -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

open Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol

/-- The projector's star identity is its conjugate-transpose identity in matrix coordinates. -/
private theorem g14Projector_adjoint {d : ℕ} {M : Operator d} (hM : IsOrthogonalProjector M) :
    Mᴴ = M := hM.2

/-- The product of the two rank-one effects is zero when the two rays are orthogonal. -/
theorem g14OrthogonalEffects_mul {d : ℕ} (u v : QState (Fin d)) (hv : Inner u v = 0) :
    outerProduct u * outerProduct v = 0 := by
  ext i j
  have hcol : (outerProduct u * outerProduct v) i j =
      ((outerProduct u *ᵥ v) i) * (starRingEnd ℂ) (v j) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, outerProduct_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hcol, outerProduct_mulVec, hv]
  simp

/-- Taking the adjoint reverses which of two orthogonal effects is multiplied first. -/
theorem g14OrthogonalEffects_mul_rev {d : ℕ} (M N : Operator d)
    (hM : IsOrthogonalProjector M) (hN : IsOrthogonalProjector N) (h : M*N = 0) :
    N*M = 0 := by
  have he := congrArg Matrix.conjTranspose h
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
    g14Projector_adjoint hM, g14Projector_adjoint hN] using he

/-- The outcome that rejects both orthogonal effects is their complementary projection. -/
theorem g14OrthogonalEffects_complement {d : ℕ} (M N : Operator d)
    (hM : IsOrthogonalProjector M) (hN : IsOrthogonalProjector N) (h : M*N = 0) :
    IsOrthogonalProjector (1-M-N) := by
  have hr := g14OrthogonalEffects_mul_rev M N hM hN h
  constructor
  · change (1-M-N)*(1-M-N) = 1-M-N
    have he : (1-M-N)*(1-M-N) = 1-M-M-N-N+M*M+N*N+M*N+N*M := by noncomm_ring
    rw [he, hM.1, hN.1, h, hr]
    abel
  · change (1-M-N)ᴴ = 1-M-N
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      g14Projector_adjoint hM, g14Projector_adjoint hN]

/-- The signed projection difference has operator norm at most one. -/
theorem g14OrthogonalEffects_norm {d : ℕ} (M N : Operator d)
    (hM : IsOrthogonalProjector M) (hN : IsOrthogonalProjector N) (h : M*N = 0) :
    ‖M-N‖ ≤ 1 := by
  have hr := g14OrthogonalEffects_mul_rev M N hM hN h
  have hz : star (M-N) * (M-N) = M+N := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub,
      g14Projector_adjoint hM, g14Projector_adjoint hN]
    have he : (M-N)*(M-N) = M*M + N*N - M*N - N*M := by noncomm_ring
    rw [he, hM.1, hN.1, h, hr, sub_zero, sub_zero]
  have hs : star (M+N) * (M+N) = M+N := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add,
      g14Projector_adjoint hM, g14Projector_adjoint hN]
    have he : (M+N)*(M+N) = M*M + N*N + M*N + N*M := by noncomm_ring
    rw [he, hM.1, hN.1, h, hr, add_zero, add_zero]
  have hsn : ‖M+N‖ * ‖M+N‖ = ‖M+N‖ := by
    rw [← CStarRing.norm_star_mul_self, hs]
  have hzn : ‖M-N‖ * ‖M-N‖ = ‖M+N‖ := by
    rw [← CStarRing.norm_star_mul_self, hz]
  have h1 : ‖M+N‖ ≤ 1 := by
    by_contra hn
    have hp : 0 < ‖M+N‖ := by linarith
    exact (not_lt_of_ge (le_of_eq hsn)) (by simpa using mul_lt_mul_of_pos_left (lt_of_not_ge hn) hp)
  nlinarith [norm_nonneg (M-N)]

/-- The three outcomes distinguish the two target rays and leave the orthogonal
remainder as an explicit third outcome. -/
def g14ReadoutKraus {d : ℕ} (M N : Operator d) : Fin 3 → Operator d :=
  ![M, N, 1-M-N]

/-- All three readout matrices are orthogonal projectors. -/
theorem g14ReadoutKraus_projector {d : ℕ} (M N : Operator d)
    (hM : IsOrthogonalProjector M) (hN : IsOrthogonalProjector N) (h : M*N = 0) (o : Fin 3) :
    IsOrthogonalProjector (g14ReadoutKraus M N o) := by
  fin_cases o
  · exact hM
  · exact hN
  · exact g14OrthogonalEffects_complement M N hM hN h

/-- A physical three-outcome instrument implements the signed test at zero query cost. -/
noncomputable def g14ReadoutInstrument {d : ℕ} (M N : Operator d)
    (hM : IsOrthogonalProjector M) (hN : IsOrthogonalProjector N) (h : M*N = 0) :
    Instrument (Fin 3) d d :=
  Instrument.ofKraus (g14ReadoutKraus M N) (by
    have hs (o : Fin 3) : (g14ReadoutKraus M N o)ᴴ * g14ReadoutKraus M N o =
        g14ReadoutKraus M N o := by
      have hP := g14ReadoutKraus_projector M N hM hN h o
      rw [g14Projector_adjoint hP, hP.1]
    simp only [hs, Fin.sum_univ_three]
    change M + N + (1-M-N) = 1
    abel)

/-- In a projection outcome the branch trace is the expectation of the projector. -/
theorem g14ReadoutInstrument_trace {d : ℕ} (M N : Operator d)
    (hM : IsOrthogonalProjector M) (hN : IsOrthogonalProjector N) (h : M*N = 0)
    (o : Fin 3) (ρ : Operator d) :
    Matrix.trace ((g14ReadoutInstrument M N hM hN h).branch o ρ) =
      Matrix.trace (g14ReadoutKraus M N o * ρ) := by
  have hP := g14ReadoutKraus_projector M N hM hN h o
  rw [g14ReadoutInstrument, Instrument.ofKraus_branch]
  change Matrix.trace (g14ReadoutKraus M N o * ρ * (g14ReadoutKraus M N o)ᴴ) = _
  rw [Matrix.trace_mul_comm (g14ReadoutKraus M N o * ρ), ← mul_assoc,
    g14Projector_adjoint hP, hP.1]

/-- The score uses a fair value on a failed run. On accepted runs the two distinguished
outcomes have scores one and zero, with a fair value on their complement. -/
noncomputable def g14ReadoutWeight (accepted : Bool) (o : Fin 3) : ℝ :=
  if accepted then ![1, 0, 1/2] o else 1/2

/-- All scores are calibration probabilities between zero and one. -/
theorem g14ReadoutWeight_bounds (accepted : Bool) (o : Fin 3) :
    0 ≤ g14ReadoutWeight accepted o ∧ g14ReadoutWeight accepted o ≤ 1 := by
  cases accepted <;> fin_cases o <;> norm_num [g14ReadoutWeight]

/-- The physical instrument estimates the signed observable on success, and
returns expectation one half of the mass on failure. -/
theorem g14ReadoutWeight_trace {d : ℕ} (M N : Operator d)
    (hM : IsOrthogonalProjector M) (hN : IsOrthogonalProjector N) (h : M*N = 0)
    (ρ : Operator d) (accepted : Bool) :
    (∑ o, (Matrix.trace ((g14ReadoutInstrument M N hM hN h).branch o ρ)).re *
        g14ReadoutWeight accepted o) =
      ((Matrix.trace ρ).re + if accepted then (Matrix.trace ((M-N)*ρ)).re else 0) / 2 := by
  simp_rw [g14ReadoutInstrument_trace M N hM hN h]
  cases accepted <;>
    simp [Fin.sum_univ_three, g14ReadoutKraus, g14ReadoutWeight, Matrix.sub_mul,
      Matrix.trace_sub, Complex.sub_re] <;> ring

/-- A data-register matrix acts as identity on all spectator wires. -/
noncomputable def g14WorkspaceLift {n a d : ℕ} (layout : Fin n × Fin a ≃ Fin d)
    (T : Operator n) : Operator d :=
  relabelGate layout (TensorGate T (1 : Operator a))

/-- Lifting the actual preparation to the workspace preserves unitarity. -/
theorem g14WorkspaceLift_unitary {n a d : ℕ} (layout : Fin n × Fin a ≃ Fin d)
    (T : Operator n) (hT : T ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    g14WorkspaceLift layout T ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  (relabelGate_mem_unitaryGroup layout _).2 (tensorGate_unitary hT (Submonoid.one_mem _))

/-- A workspace of arbitrary finite dimension leaves the preparation distance bounded by
the operator distance on the data register. -/
theorem g14WorkspaceLift_distance {n a d : ℕ} (layout : Fin n × Fin a ≃ Fin d) (T W : Operator n) :
    ‖g14WorkspaceLift layout T - g14WorkspaceLift layout W‖ ≤ ‖T-W‖ := by
  rw [g14WorkspaceLift, g14WorkspaceLift, l2_norm_relabelGate_sub, TensorGate, TensorGate,
    kronecker_sub_left, l2_norm_kronecker]
  exact mul_le_of_le_one_right (norm_nonneg _) l2_norm_one_le

/-- Products are interpreted on the same data subsystem of the workspace. -/
theorem g14WorkspaceLift_mul {n a d : ℕ} (layout : Fin n × Fin a ≃ Fin d) (T W : Operator n) :
    g14WorkspaceLift layout (T*W) = g14WorkspaceLift layout T * g14WorkspaceLift layout W := by
  rw [g14WorkspaceLift, g14WorkspaceLift, g14WorkspaceLift, ← relabelGate_mul, tensorGate_mul,
    one_mul]

/-- Taking the adjoint of the lifted matrix preserves the position of the spectator. -/
theorem g14WorkspaceLift_adjoint {n a d : ℕ} (layout : Fin n × Fin a ≃ Fin d) (T : Operator n) :
    (g14WorkspaceLift layout T)ᴴ = g14WorkspaceLift layout Tᴴ := by
  unfold g14WorkspaceLift relabelGate
  rw [Matrix.conjTranspose_reindex, tensorGate_conjTranspose, Matrix.conjTranspose_one]

/-- Lifting zero gives the zero operator. -/
theorem g14WorkspaceLift_zero {n a d : ℕ} (layout : Fin n × Fin a ≃ Fin d) :
    g14WorkspaceLift layout 0 = 0 := by
  simp [g14WorkspaceLift, TensorGate, relabelGate]

/-- Lifting preserves orthogonal projections on the whole workspace. -/
theorem g14WorkspaceLift_projector {n a d : ℕ} (layout : Fin n × Fin a ≃ Fin d) (T : Operator n)
    (hT : IsOrthogonalProjector T) : IsOrthogonalProjector (g14WorkspaceLift layout T) := by
  constructor
  · change g14WorkspaceLift layout T * g14WorkspaceLift layout T = g14WorkspaceLift layout T
    rw [← g14WorkspaceLift_mul, hT.1]
  · change (g14WorkspaceLift layout T)ᴴ = g14WorkspaceLift layout T
    rw [g14WorkspaceLift_adjoint, g14Projector_adjoint hT]

/-- Readout of a data-register observable is its trace pairing with the reduced density
obtained by discarding the actual workspace. -/
theorem g14WorkspaceLift_trace {n a d : ℕ} (layout : Fin n × Fin a ≃ Fin d)
    (T : Operator n) (ρ : Operator d) :
    Matrix.trace (g14WorkspaceLift layout T * ρ) =
      Matrix.trace (T * PartialTrace (relabelGate layout.symm ρ)) := by
  have htrace : ∀ Y : Operator d, Matrix.trace (relabelGate layout.symm Y) = Matrix.trace Y :=
    fun Y => layout.sum_comp (fun i => Y i i)
  rw [← htrace (g14WorkspaceLift layout T * ρ), ← trace_partialTrace,
    relabelGate_mul, g14WorkspaceLift, relabelGate_relabelGate, partialTrace_mul_tensorLeft]

/-- The unnormalized success operator uses exactly the terminal states selected by the
classical success report, before the measurement of a comparison observable. -/
noncomputable def g14AcceptedJoint {D R : ℕ} (O : Bool → QuantumChannel D D)
    (S : ℝ → Fin R) (P : Program D R) (ρ : Operator D) (accepted : Path P → Bool) : Operator D :=
  ∑ p, if accepted p then pathMap O S P p ρ else 0

/-- The output data subdensity is the accepted joint state with the workspace discarded. -/
noncomputable def g14AcceptedData {n a d R : ℕ} (layout : Fin n × Fin a ≃ Fin d)
    (O : Bool → QuantumChannel d d) (S : ℝ → Fin R) (P : Program d R) (ρ : Operator d)
    (accepted : Path P → Bool) : Operator n :=
  PartialTrace (relabelGate layout.symm (g14AcceptedJoint O S P ρ accepted))

/-- The three-way decision readout can be appended to any completed classical path without
accessing its preparation oracle. -/
noncomputable def g14AppendReadout {d R : ℕ} (P : Program d R) (M N : Operator d)
    (hM : IsOrthogonalProjector M) (hN : IsOrthogonalProjector N) (h : M*N = 0) : Program d R :=
  bind P (fun _ => .measure (g14ReadoutInstrument M N hM hN h) (fun _ => .halt))

/-- Decode the readout of the actual enlarged program, carrying its earlier success result. -/
noncomputable def g14AppendReadoutScore {d R : ℕ} (P : Program d R)
    (accepted : Path P → Bool) (M N : Operator d)
    (hM : IsOrthogonalProjector M) (hN : IsOrthogonalProjector N) (h : M*N = 0)
    (p : Path (g14AppendReadout P M N hM hN h)) : ℝ :=
  let sp := splitPath P (fun _ => .measure (g14ReadoutInstrument M N hM hN h) (fun _ => .halt)) p
  g14ReadoutWeight (accepted sp.1) sp.2.1

/-- Appended readout scores are bounded for every terminal record. -/
theorem g14AppendReadoutScore_bounds {d R : ℕ} (P : Program d R)
    (accepted : Path P → Bool) (M N : Operator d)
    (hM : IsOrthogonalProjector M) (hN : IsOrthogonalProjector N) (h : M*N = 0)
    (p : Path (g14AppendReadout P M N hM hN h)) :
    0 ≤ g14AppendReadoutScore P accepted M N hM hN h p ∧
      g14AppendReadoutScore P accepted M N hM hN h p ≤ 1 :=
  g14ReadoutWeight_bounds _ _

/-- Appending the three projections preserves the expected number of preparation queries. -/
theorem g14AppendReadout_queries {d R : ℕ} (O : Bool → QuantumChannel d d)
    (S : ℝ → Fin R) (P : Program d R) (ρ : Operator d) (M N : Operator d)
    (hM : IsOrthogonalProjector M) (hN : IsOrthogonalProjector N) (h : M*N = 0) :
    prepProtocolQueries O S (g14AppendReadout P M N hM hN h) ρ =
      prepProtocolQueries O S P ρ := by
  let F : Path P → Program d R :=
    fun _ => .measure (g14ReadoutInstrument M N hM hN h) (fun _ => .halt)
  have hq (p : Path P) (r : Path (F p)) : (pathCharge (F p) r).1 = 0 := rfl
  unfold prepProtocolQueries prepProtocolScore g14AppendReadout
  change (∑ p : Path (bind P F),
    (Matrix.trace (pathMap O S (bind P F) p ρ)).re * (pathCharge (bind P F) p).1) = _
  rw [← (bindPathEquiv P F).sum_comp]
  simp only [bindPathEquiv, Equiv.coe_fn_mk, pathMap_bind, pathCharge_bind, LinearMap.comp_apply,
    hq, Nat.add_zero, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_mul, path_mass_total]

/-- Readout expectation equals one half of total mass plus the calibrated success-only
contrast on the same physical accepted state. -/
theorem g14AppendReadout_expectation {d R : ℕ} (O : Bool → QuantumChannel d d)
    (S : ℝ → Fin R) (P : Program d R) (ρ : Operator d) (accepted : Path P → Bool)
    (M N : Operator d) (hM : IsOrthogonalProjector M) (hN : IsOrthogonalProjector N)
    (h : M*N = 0) :
    prepProtocolScore O S (g14AppendReadout P M N hM hN h) ρ
      (g14AppendReadoutScore P accepted M N hM hN h) =
      ((Matrix.trace ρ).re +
        (Matrix.trace ((M-N) * g14AcceptedJoint O S P ρ accepted)).re) / 2 := by
  let F : Path P → Program d R :=
    fun _ => .measure (g14ReadoutInstrument M N hM hN h) (fun _ => .halt)
  unfold prepProtocolScore
  change (∑ p : Path (bind P F),
    (Matrix.trace (pathMap O S (bind P F) p ρ)).re *
      g14AppendReadoutScore P accepted M N hM hN h p) = _
  rw [← (bindPathEquiv P F).sum_comp]
  simp only [bindPathEquiv, Equiv.coe_fn_mk, pathMap_bind, LinearMap.comp_apply, Fintype.sum_sigma]
  have he (p : Path P) :
      (∑ r : Path (F p),
        (Matrix.trace (pathMap O S (F p) r (pathMap O S P p ρ))).re *
          g14AppendReadoutScore P accepted M N hM hN h (joinPath P F p r)) =
      ((Matrix.trace (pathMap O S P p ρ)).re +
        if accepted p then (Matrix.trace ((M-N) * pathMap O S P p ρ)).re else 0) / 2 := by
    have hx (r : Path (F p)) : g14AppendReadoutScore P accepted M N hM hN h
        (joinPath P F p r) = g14ReadoutWeight (accepted p) r.1 := by
      unfold g14AppendReadoutScore
      rw [split_join]
    simp_rw [hx]
    change (∑ r : (o : Fin 3) × Unit,
      (Matrix.trace ((g14ReadoutInstrument M N hM hN h).branch r.1 (pathMap O S P p ρ))).re *
        g14ReadoutWeight (accepted p) r.1) = _
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_unique]
    exact g14ReadoutWeight_trace M N hM hN h _ _
  simp_rw [he]
  rw [← Finset.sum_div, Finset.sum_add_distrib, path_mass_total, g14AcceptedJoint,
    Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  cases accepted p <;> simp

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower
