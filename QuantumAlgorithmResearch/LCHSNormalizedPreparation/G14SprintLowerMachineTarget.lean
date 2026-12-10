module

public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerLimit
public import QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLowerTarget

import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The accepted output of an unbounded adaptive preparation controller -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower

open Matrix Filter
open scoped Classical ComplexOrder Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol

/-- The success subdensity obtained at an instruction horizon, rejecting paths still unfinished. -/
noncomputable def g14MachineAcceptedPrefix {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc t : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) : Operator D :=
  let seen := machinePrefix code t pc
  g14AcceptedJoint O S seen.1 ρ seen.2

/-- Retaining accepting paths preserves positivity. -/
theorem g14MachineAcceptedPrefix_psd {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc t : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) (hρ : ρ.PosSemidef) :
    (g14MachineAcceptedPrefix code pc t O S ρ).PosSemidef := by
  unfold g14MachineAcceptedPrefix g14AcceptedJoint
  apply Matrix.posSemidef_sum
  intro p _
  split
  · exact (pathMap_cp O S _ p).positive hρ
  · exact Matrix.PosSemidef.zero

/-- Extending the horizon changes the subdensity by the positive ensemble of newly
accepted paths. -/
theorem g14MachineAcceptedPrefix_step {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc t : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) (hρ : ρ.PosSemidef) :
    (g14MachineAcceptedPrefix code pc (t+1) O S ρ -
      g14MachineAcceptedPrefix code pc t O S ρ).PosSemidef := by
  induction t generalizing pc ρ with
  | zero =>
    have hzero : g14MachineAcceptedPrefix code pc 0 O S ρ = 0 := by
      simp [g14MachineAcceptedPrefix, machinePrefix, g14AcceptedJoint]
    rw [hzero, sub_zero]
    exact g14MachineAcceptedPrefix_psd code pc 1 O S ρ hρ
  | succ t ih =>
    unfold g14MachineAcceptedPrefix
    simp only [machinePrefix]
    cases code pc with
    | halt b => simp [observeStep, sub_self, Matrix.PosSemidef.zero]
    | query b p =>
      exact ih p ((O b).map ρ) ((O b).completelyPositive.positive hρ)
    | @measure s I next =>
      change ((∑ p : (o : Fin s) × Path (machinePrefix code (t+1) (next o)).1,
        if (machinePrefix code (t+1) (next p.1)).2 p.2 then
          pathMap O S _ p.2 (I.branch p.1 ρ) else 0) -
        (∑ p : (o : Fin s) × Path (machinePrefix code t (next o)).1,
          if (machinePrefix code t (next p.1)).2 p.2 then
            pathMap O S _ p.2 (I.branch p.1 ρ) else 0)).PosSemidef
      rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_sub_distrib]
      exact Matrix.posSemidef_sum _ (fun i _ => ih (next i) (I.branch i ρ) ((I.cp i).positive hρ))
    | support angle next =>
      let I := selector (D := D) (S angle)
      change ((∑ p : (o : Fin R) × Path (machinePrefix code (t+1) (next o)).1,
        if (machinePrefix code (t+1) (next p.1)).2 p.2 then
          pathMap O S _ p.2 (I.branch p.1 ρ) else 0) -
        (∑ p : (o : Fin R) × Path (machinePrefix code t (next o)).1,
          if (machinePrefix code t (next p.1)).2 p.2 then
            pathMap O S _ p.2 (I.branch p.1 ρ) else 0)).PosSemidef
      rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_sub_distrib]
      exact Matrix.posSemidef_sum _ (fun i _ => ih (next i) (I.branch i ρ) ((I.cp i).positive hρ))

/-- The trace equals the success probability of the actual controller prefix. -/
theorem g14MachineAcceptedPrefix_trace {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc t : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) :
    (Matrix.trace (g14MachineAcceptedPrefix code pc t O S ρ)).re =
      machinePrefixScore code pc t O S ρ := by
  unfold g14MachineAcceptedPrefix g14AcceptedJoint machinePrefixScore observationScore prepProtocolScore
  rw [Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  cases h : (machinePrefix code t pc).2 p <;> simp [h]

/-- The Euclidean operator norm of a positive ensemble cannot exceed its total mass. -/
private theorem g14PositiveNorm_le_trace {D : ℕ} (A : Operator D) (hA : A.PosSemidef) :
    ‖A‖ ≤ (Matrix.trace A).re := by
  let E := hA.1.eigenvectorUnitary
  let gains := hA.1.eigenvalues
  have hE : (E : Operator D) ∈ Matrix.unitaryGroup (Fin D) ℂ := E.property
  have hEH : (E : Operator D)ᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    Qatlib.Foundations.QueryWordCore.Circuit.conjTranspose_mem_unitaryGroup hE
  have hs : A = (E : Operator D) * Matrix.diagonal (fun i => (gains i : ℂ)) * (E : Operator D)ᴴ := by
    simpa only [E, gains, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      using hA.1.spectral_theorem
  have hsum : (∑ i, gains i) = (Matrix.trace A).re := by
    have ht := congrArg Complex.re hA.1.sum_eigenvalues_eq_trace
    simpa only [gains, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] using ht
  nth_rw 1 [hs]
  rw [CStarRing.norm_mul_mem_unitary _ hEH, CStarRing.norm_mem_unitary_mul _ hE,
    Matrix.l2_opNorm_diagonal, ← hsum]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hA.eigenvalues_nonneg i)).mpr
  intro i
  rw [Complex.norm_real, Real.norm_of_nonneg (hA.eigenvalues_nonneg i)]
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- The joint success subdensity is the limit of the actual physical execution's
accepted prefix subdensities. -/
noncomputable def g14MachineAcceptedJoint {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) : Operator D :=
  limUnder atTop (fun t => g14MachineAcceptedPrefix code pc t O S ρ)

/-- The joint limit exists even when the physical controller has no uniform stopping time.
The operator-norm contribution of a late accepted ensemble is bounded by its Born mass. -/
theorem g14MachineAcceptedJoint_tendsto {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) (hρ : ρ.PosSemidef) :
    Tendsto (fun t => g14MachineAcceptedPrefix code pc t O S ρ) atTop
      (nhds (g14MachineAcceptedJoint code pc O S ρ)) := by
  let A := fun t => g14MachineAcceptedPrefix code pc t O S ρ
  let p := fun t => machinePrefixScore code pc t O S ρ
  let pmax := machineAccepted code pc O S ρ
  have ht : Tendsto p atTop (nhds pmax) := machineAccepted_tendsto code pc O S ρ hρ
  have hs : ∀ {m n : ℕ}, m ≤ n → (A n - A m).PosSemidef := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => rw [sub_self]; exact Matrix.PosSemidef.zero
    | succ n _ ih =>
      have he : A (n+1) - A m = (A (n+1) - A n) + (A n - A m) := by abel
      rw [he]
      exact (g14MachineAcceptedPrefix_step code pc n O S ρ hρ).add ih
  have hmax (n : ℕ) : p n ≤ pmax := by
    have hb : BddAbove (Set.range p) := ⟨(Matrix.trace ρ).re, fun _ ⟨t, ht⟩ =>
      ht ▸ (machinePrefixScore_bounds code pc t O S ρ hρ).2⟩
    exact le_ciSup hb n
  have hzero : Tendsto (fun t => pmax - p t) atTop (nhds 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := pmax)).sub ht
  have hc : CauchySeq A := cauchySeq_of_le_tendsto_0' (fun t => pmax - p t) (by
    intro m n hmn
    rw [dist_comm, dist_eq_norm]
    refine (g14PositiveNorm_le_trace _ (hs hmn)).trans ?_
    rw [Matrix.trace_sub, Complex.sub_re]
    change (Matrix.trace (g14MachineAcceptedPrefix code pc n O S ρ)).re -
      (Matrix.trace (g14MachineAcceptedPrefix code pc m O S ρ)).re ≤ _
    rw [g14MachineAcceptedPrefix_trace, g14MachineAcceptedPrefix_trace]
    exact sub_le_sub_right (hmax n) _) hzero
  exact hc.tendsto_limUnder

/-- The limiting joint success output is itself a positive operator. -/
theorem g14MachineAcceptedJoint_psd {D R : ℕ} (code : ℕ → PrepMachineStep D R) (pc : ℕ)
    (O : Bool → QuantumChannel D D) (S : ℝ → Fin R) (ρ : Operator D) (hρ : ρ.PosSemidef) :
    (g14MachineAcceptedJoint code pc O S ρ).PosSemidef :=
  Matrix.posSemidef_is_closed.mem_of_tendsto (g14MachineAcceptedJoint_tendsto code pc O S ρ hρ)
    (Eventually.of_forall fun t => g14MachineAcceptedPrefix_psd code pc t O S ρ hρ)

/-- The retained data register of the countable controller, with workspace discarded. -/
noncomputable def g14MachineAcceptedData {n a d R : ℕ} (layout : Fin n × Fin a ≃ Fin d)
    (code : ℕ → PrepMachineStep d R) (pc : ℕ) (O : Bool → QuantumChannel d d)
    (S : ℝ → Fin R) (ρ : Operator d) : Operator n :=
  PartialTrace (relabelGate layout.symm (g14MachineAcceptedJoint code pc O S ρ))

/-- Discarding the actual workspace of a successful execution preserves positivity. -/
theorem g14MachineAcceptedData_psd {n a d R : ℕ} (layout : Fin n × Fin a ≃ Fin d)
    (code : ℕ → PrepMachineStep d R) (pc : ℕ) (O : Bool → QuantumChannel d d)
    (S : ℝ → Fin R) (ρ : Operator d) (hρ : ρ.PosSemidef) :
    (g14MachineAcceptedData layout code pc O S ρ).PosSemidef := by
  apply partialTrace_posSemidef
  exact (g14MachineAcceptedJoint_psd code pc O S ρ hρ).submatrix layout

/-- Finite sums of diagonal coordinates are continuous in the matrix topology. -/
private theorem g14Trace_continuous {D : ℕ} :
    Continuous (fun A : Operator D => (Matrix.trace A).re) := by
  apply Complex.continuous_re.comp
  exact continuous_finsetSum _ (fun i _ => continuous_apply_apply i i)

/-- The reported success probability is the trace of the same terminal data subdensity. -/
theorem g14MachineAcceptedData_trace {n a d R : ℕ} (layout : Fin n × Fin a ≃ Fin d)
    (code : ℕ → PrepMachineStep d R) (pc : ℕ) (O : Bool → QuantumChannel d d)
    (S : ℝ → Fin R) (ρ : Operator d) (hρ : ρ.PosSemidef) :
    (Matrix.trace (g14MachineAcceptedData layout code pc O S ρ)).re =
      machineAccepted code pc O S ρ := by
  have h₁ := g14Trace_continuous.tendsto (g14MachineAcceptedJoint code pc O S ρ)
  have h₂ := h₁.comp (g14MachineAcceptedJoint_tendsto code pc O S ρ hρ)
  have h₃ := machineAccepted_tendsto code pc O S ρ hρ
  simp only [Function.comp_def, g14MachineAcceptedPrefix_trace] at h₂
  unfold g14MachineAcceptedData
  rw [trace_partialTrace]
  have htrace : ∀ Y : Operator d, Matrix.trace (relabelGate layout.symm Y) = Matrix.trace Y :=
    fun Y => layout.sum_comp (fun i => Y i i)
  rw [htrace]
  exact tendsto_nhds_unique h₂ h₃

/-- Lifted oracle access preserves the physical condition-number lower bound whenever
unitarity and the preparation distance are preserved, including controlled access. -/
theorem g14PhysicalMachineExpectedLower_lift {n a d R : ℕ} [Nontrivial (Fin n)]
    (K : Operator n) (hK : IsUnit K) (source : Fin n)
    (layout : Fin n × Fin a ≃ Fin d) (lift : Operator n → Operator d)
    (hLift : ∀ U : Operator n, U ∈ Matrix.unitaryGroup (Fin n) ℂ →
      lift U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hdist : ∀ U V : Operator n, ‖lift U - lift V‖ ≤ ‖U - V‖)
    (S : ℝ → Fin R)
    (code : ℕ → PrepMachineStep d R) (pc : ℕ) (ρ : Operator d)
    (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    {p0 ε Q : ℝ} (hp0 : 0 < p0) (hε : ε < 1)
    (hcorrect : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ),
      G14AcceptedCorrect
        (g14MachineAcceptedData layout code pc (prepQueryChannel (lift U) (hLift U hU)) S ρ)
        (g14TargetDensity K U source) p0 ε)
    (hbudget : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (t : ℕ),
      machinePrefixQueries code pc t (prepQueryChannel (lift U) (hLift U hU)) S ρ ≤ Q) :
    (p0 * (1-ε)) ^ 2 * g14Condition K / 8 ≤ Q := by
  obtain ⟨U, ray, r, hχ, hr, hU, hray, hor, he, hd⟩ := g14PhysicalHardPair K hK source
  let M := outerProduct (ray true)
  let N := outerProduct (ray false)
  let ML := g14WorkspaceLift layout M
  let NL := g14WorkspaceLift layout N
  have hM : IsOrthogonalProjector ML :=
    g14WorkspaceLift_projector layout M (isOrthogonalProjector_outerProduct (hray true))
  have hN : IsOrthogonalProjector NL :=
    g14WorkspaceLift_projector layout N (isOrthogonalProjector_outerProduct (hray false))
  have hMN : ML * NL = 0 := by
    change g14WorkspaceLift layout M * g14WorkspaceLift layout N = 0
    rw [← g14WorkspaceLift_mul, g14OrthogonalEffects_mul _ _ hor, g14WorkspaceLift_zero]
  let W (b : Bool) := lift (U b)
  have hW (b : Bool) := hLift (U b) (hU b)
  let O (b : Bool) := prepQueryChannel (W b) (hW b)
  let P (t : ℕ) := (machinePrefix code t pc).1
  let acc (t : ℕ) := (machinePrefix code t pc).2
  let T (t : ℕ) := g14AppendReadout (P t) ML NL hM hN hMN
  let f (t : ℕ) := g14AppendReadoutScore (P t) (acc t) ML NL hM hN hMN
  let g (b : Bool) (t : ℕ) := prepProtocolScore (O b) S (T t) ρ (f t)
  let A (b : Bool) := g14MachineAcceptedData layout code pc (O b) S ρ
  let val (b : Bool) := (1 + (Matrix.trace ((M-N) * A b)).re) / 2
  have ht (b : Bool) : Tendsto (g b) atTop (nhds (val b)) := by
    let read (Y : Operator d) := (1 + (Matrix.trace ((ML-NL) * Y)).re) / 2
    have hc : Continuous read :=
      (continuous_const.add (g14Trace_continuous.comp (continuous_const.mul continuous_id))).div_const _
    have hf (t : ℕ) : g b t = read (g14MachineAcceptedPrefix code pc t (O b) S ρ) := by
      unfold g T f
      rw [g14AppendReadout_expectation, htrace]
      rfl
    have hv : val b = read (g14MachineAcceptedJoint code pc (O b) S ρ) := by
      dsimp only [read, val, ML, NL, A, g14MachineAcceptedData]
      simp only [sub_mul, Matrix.trace_sub, g14WorkspaceLift_trace]
    rw [show g b = (fun t => read (g14MachineAcceptedPrefix code pc t (O b) S ρ)) from funext hf,
      hv]
    exact (hc.tendsto _).comp (g14MachineAcceptedJoint_tendsto code pc (O b) S ρ hρ)
  have hc (b : Bool) : G14AcceptedCorrect (A b) (outerProduct (ray b)) p0 ε := by
    rw [← g14TargetDensity_ray K (U b) source (ray b) (hray b) hr (he b)]
    exact hcorrect (U b) (hU b)
  have hcon := g14AcceptedContrast_gap (A true) (A false) (ray true) (ray false)
    (hray true) (hray false) hor hp0 hε (hc true) (hc false)
  have hgap : p0 * (1-ε) ≤ val true - val false := by
    change 2 * (p0 * (1-ε)) ≤ (Matrix.trace ((M-N)*(A true))).re -
      (Matrix.trace ((M-N)*(A false))).re at hcon
    dsimp only [val]
    linarith
  have hWdist := (hdist (U true) (U false)).trans hd
  have hQ (t : ℕ) : prepProtocolQueries (O true) S (T t) ρ ≤ Q := by
    dsimp only [T]
    rw [g14AppendReadout_queries]
    exact hbudget (U true) (hU true) t
  have hlow := g14OracleLower (queries := Q / 2) (zero_lt_one.trans_le hχ)
    (mul_pos hp0 (sub_pos.mpr hε)) (fun cap => by
      apply hgap.trans
      have hEq : (2 : ℝ) * (Q / 2) = Q := by ring
      rw [hEq]
      apply le_of_tendsto ((ht true).sub (ht false))
      refine Eventually.of_forall fun t => ?_
      let slots := Finset.univ.sup (fun p : Path (T t) => (pathCharge (T t) p).2)
      have hs (p : Path (T t)) : (pathCharge (T t) p).2 ≤ slots :=
        Finset.le_sup (f := fun p : Path (T t) => (pathCharge (T t) p).2) (Finset.mem_univ p)
      have hcut := prepProtocolPrefixOneTail (W true) (W false) (hW true) (hW false)
        S (T t) ρ hρ htrace (f t)
        (g14AppendReadoutScore_bounds (P t) (acc t) ML NL hM hN hMN) cap slots hs
      exact hcut.trans
        (add_le_add (mul_le_mul_of_nonneg_right hWdist (Nat.cast_nonneg _))
          (div_le_div_of_nonneg_right (hQ t) (by positivity))))
  linarith

/-- A branch-dependent normalized-state algorithm using the physical invertible filter
incurs the condition-number lower bound even without a uniform stopping time. The budget
bounds all expected physical prefix charges, including queries already made on unfinished
paths. The success contract uses the actual terminal data subdensity. -/
theorem g14PhysicalMachineExpectedLower {n a d R : ℕ} [Nontrivial (Fin n)]
    (K : Operator n) (hK : IsUnit K) (source : Fin n)
    (layout : Fin n × Fin a ≃ Fin d) (S : ℝ → Fin R)
    (code : ℕ → PrepMachineStep d R) (pc : ℕ) (ρ : Operator d)
    (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    {p0 ε Q : ℝ} (hp0 : 0 < p0) (hε : ε < 1)
    (hcorrect : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ),
      G14AcceptedCorrect
        (g14MachineAcceptedData layout code pc (prepQueryChannel (g14WorkspaceLift layout U)
          (g14WorkspaceLift_unitary layout U hU)) S ρ)
        (g14TargetDensity K U source) p0 ε)
    (hbudget : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (t : ℕ),
      machinePrefixQueries code pc t (prepQueryChannel (g14WorkspaceLift layout U)
        (g14WorkspaceLift_unitary layout U hU)) S ρ ≤ Q) :
    (p0 * (1-ε)) ^ 2 * g14Condition K / 8 ≤ Q :=
  g14PhysicalMachineExpectedLower_lift K hK source layout (g14WorkspaceLift layout)
    (g14WorkspaceLift_unitary layout) (g14WorkspaceLift_distance layout) S code pc ρ hρ htrace
    hp0 hε hcorrect hbudget

/-- Exact exponential specialization for a controller with no deterministic halt cap. -/
theorem g14PropagatorMachineExpectedLower {n a d R : ℕ} [Nontrivial (Fin n)]
    (H L : Operator n) (t : ℝ) (source : Fin n)
    (layout : Fin n × Fin a ≃ Fin d) (S : ℝ → Fin R)
    (code : ℕ → PrepMachineStep d R) (pc : ℕ) (ρ : Operator d)
    (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    {ζ ε Q : ℝ} (hζ : ζ < 1) (hε : ε < 1)
    (hcorrect : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ),
      G14AcceptedCorrect
        (g14MachineAcceptedData layout code pc (prepQueryChannel (g14WorkspaceLift layout U)
          (g14WorkspaceLift_unitary layout U hU)) S ρ)
        (g14TargetDensity (g14ExactPropagator H L t) U source) (1-ζ) ε)
    (hbudget : ∀ (U : Operator n) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (k : ℕ),
      machinePrefixQueries code pc k (prepQueryChannel (g14WorkspaceLift layout U)
        (g14WorkspaceLift_unitary layout U hU)) S ρ ≤ Q) :
    ((1-ζ) * (1-ε)) ^ 2 * g14Condition (g14ExactPropagator H L t) / 8 ≤ Q :=
  g14PhysicalMachineExpectedLower _ (g14ExactPropagator_isUnit H L t) source layout S
    code pc ρ hρ htrace (sub_pos.mpr hζ) hε hcorrect hbudget

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.G14SprintLower
