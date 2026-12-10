module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureDefs
import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelStructureKraus
public import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
import Qatlib.Concepts.ChannelTheory.TwirlChannel
public import Qatlib.Concepts.HspRecovery.SieveLaw.MixedSelectivePerturbation
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality
import Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding
import Qatlib.Foundations.PureStateMath.Tensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# A paid four-phase twirl of a success instrument

The same classical label selects the input phase and the inverse output
phase. The successful operation is the superoperator average formed by
forgetting that label after the supplied instrument has run once.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChannelTheory.TwirlChannel
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder Kronecker ENNReal

/-- The diagonal character of the four phase adjustments on the two blocks. -/
@[expose] public def quarterPhaseCharacter (j : Fin 4) (i : Fin 2) : ℂ :=
  if i = 0 then 1 else (![1, Complex.I, -1, -Complex.I] : Fin 4 → ℂ) j

/-- The phase adjustment performed on the system when label j is sampled. -/
@[expose] public def quarterPhase (j : Fin 4) : Operator 2 :=
  Matrix.diagonal (quarterPhaseCharacter j)

/-- Each phase adjustment is unitary and is allowed on an unknown input. -/
public theorem quarterPhase_unitary (j : Fin 4) :
    quarterPhase j ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply diagonal_mem_unitaryGroup
  intro i
  fin_cases j <;> fin_cases i <;> simp [quarterPhaseCharacter, Complex.norm_I]

/-- A fixed twirl branch applies the sampled phase, the supplied operation,
and then the inverse of the same phase. -/
@[expose] public noncomputable def quarterPhaseBranch
    (T : Operator 2 →ₗ[ℂ] Operator 2) (j : Fin 4) : Operator 2 →ₗ[ℂ] Operator 2 :=
  (conjBranch (quarterPhase j)ᴴ).comp (T.comp (conjBranch (quarterPhase j)))

/-- Discarding the classical phase label averages the four complete
superoperator branches. -/
@[expose] public noncomputable def quarterPhaseTwirl
    (T : Operator 2 →ₗ[ℂ] Operator 2) : Operator 2 →ₗ[ℂ] Operator 2 :=
  (1 / 4 : ℂ) • ∑ j : Fin 4, quarterPhaseBranch T j

/-- The two-bit sampler has exactly the same weights as the quantum
instrument, and has probability zero at every cost other than two. -/
public theorem quarterPhase_coin_law (j : Fin 4) (k : ℕ) :
    fairBitsCosted 2 ((bitVecEquiv 2).symm j, k) =
      if k = 2 then (1 / 4 : ℝ≥0∞) else 0 := by
  have h := fair_bit_program_joint_distribution 2 k ((bitVecEquiv 2).symm j)
  simpa [PMF.uniformOfFintype'_apply, card_reg, one_div] using h

/-- Each conditioned phase branch of a completely positive operation is
completely positive. -/
private theorem quarterPhaseBranch_cp {T : Operator 2 →ₗ[ℂ] Operator 2}
    (hT : CompletelyPositive T) (j : Fin 4) : CompletelyPositive (quarterPhaseBranch T j) :=
  (completelyPositive_conjBranch (quarterPhase j)ᴴ).comp
    (hT.comp (completelyPositive_conjBranch (quarterPhase j)))

/-- Undoing the sampled phase preserves the trace of the branch output. -/
private theorem quarterPhaseBranch_trace (T : Operator 2 →ₗ[ℂ] Operator 2)
    (j : Fin 4) (A : Operator 2) :
    Matrix.trace (quarterPhaseBranch T j A) = Matrix.trace (T (conjBranch (quarterPhase j) A)) :=
  trace_conjBranch_unitary (quarterPhase j)ᴴ (adjoint_unitary (quarterPhase_unitary j)) _

/-- Running one supplied instrument between the two phase adjustments,
with the phase and the outcome both recorded, gives a physical instrument. -/
@[expose] public noncomputable def quarterPhaseFineInstrument
    {O : Type} [Fintype O] (I : Instrument O 2 2) : Instrument (Fin 4 × O) 2 2 :=
  Instrument.ofBranches
    (fun z => (1 / 4 : ℂ) • quarterPhaseBranch (I.branch z.2) z.1)
    (fun z => by
      have h := completelyPositive_real_smul (quarterPhaseBranch_cp (I.cp z.2) z.1)
        (show 0 ≤ (1 / 4 : ℝ) by norm_num)
      simpa [Complex.ofReal_div] using h)
    (by
      intro A
      have htrace (j : Fin 4) :
          (∑ o : O, Matrix.trace (quarterPhaseBranch (I.branch o) j A)) = Matrix.trace A := by
        simp only [quarterPhaseBranch_trace]
        rw [← Matrix.trace_sum, I.total, trace_conjBranch_unitary _ (quarterPhase_unitary j)]
      calc
        _ = (1 / 4 : ℂ) * ∑ j : Fin 4, ∑ o : O,
            Matrix.trace (quarterPhaseBranch (I.branch o) j A) := by
          simp only [Fintype.sum_prod_type, LinearMap.smul_apply, Matrix.trace_sum,
            Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
        _ = Matrix.trace A := by
          simp only [htrace, Fin.sum_univ_four]
          ring)

/-- The actual twirled instrument keeps the original outcome and forgets
the single phase label shared between the pre- and post-adjustments. -/
@[expose] public noncomputable def quarterPhaseInstrument
    {O : Type} [Fintype O] [DecidableEq O] (I : Instrument O 2 2) : Instrument O 2 2 :=
  (quarterPhaseFineInstrument I).coarsen Prod.snd

/-- A coarse branch of the paid instrument equals the superoperator twirl
of the corresponding original branch. -/
public theorem quarterPhaseInstrument_branch {O : Type} [Fintype O] [DecidableEq O]
    (I : Instrument O 2 2) (o : O) :
    (quarterPhaseInstrument I).branch o = quarterPhaseTwirl (I.branch o) := by
  classical
  change (∑ z ∈ Finset.univ.filter (fun z : Fin 4 × O => z.2 = o),
      (1 / 4 : ℂ) • quarterPhaseBranch (I.branch z.2) z.1) = _
  simp [Finset.sum_filter, Fintype.sum_prod_type, quarterPhaseTwirl, Finset.smul_sum]

/-- Reference amplification commutes with composition of operator maps. -/
private theorem phase_amplification_comp {r d e f : ℕ}
    (S : Operator e →ₗ[ℂ] Operator f) (T : Operator d →ₗ[ℂ] Operator e)
    (A : Matrix (Fin r × Fin d) (Fin r × Fin d) ℂ) :
    ChannelAmplification (S.comp T) r A =
      ChannelAmplification S r (ChannelAmplification T r A) := rfl

/-- The phase gates in a labelled branch act as identity on the untouched
reference, with the same phase index used at both ends. -/
public theorem quarterPhaseBranch_reference (T : Operator 2 →ₗ[ℂ] Operator 2)
    (j : Fin 4) (r : ℕ) (A : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ) :
    let V := TensorGate (1 : Operator r) (quarterPhase j)
    ChannelAmplification (quarterPhaseBranch T j) r A =
      Vᴴ * ChannelAmplification T r (V * A * Vᴴ) * V := by
  intro V
  have hV : TensorGate (1 : Operator r) (quarterPhase j)ᴴ = Vᴴ := by
    change TensorGate (1 : Operator r) (quarterPhase j)ᴴ =
      (TensorGate (1 : Operator r) (quarterPhase j))ᴴ
    rw [tensorGate_conjTranspose, Matrix.conjTranspose_one]
  rw [quarterPhaseBranch, phase_amplification_comp, phase_amplification_comp,
    channelAmplification_conjBranch, channelAmplification_conjBranch]
  change TensorGate (1 : Operator r) (quarterPhase j)ᴴ *
      ChannelAmplification T r (V * A * Vᴴ) *
        (TensorGate (1 : Operator r) (quarterPhase j)ᴴ)ᴴ = _
  rw [hV, Matrix.conjTranspose_conjTranspose]

/-- Forgetting the phase label commutes with reference amplification. The
four branches act on the actual supplied joint input. -/
public theorem quarterPhaseInstrument_reference {O : Type} [Fintype O] [DecidableEq O]
    (I : Instrument O 2 2) (o : O) (r : ℕ)
    (A : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ) :
    ChannelAmplification ((quarterPhaseInstrument I).branch o) r A =
      (1 / 4 : ℂ) • ∑ j : Fin 4, ChannelAmplification (quarterPhaseBranch (I.branch o) j) r A := by
  rw [quarterPhaseInstrument_branch]
  ext x y
  let B : Operator 2 := fun i j => A (x.1, i) (y.1, j)
  have h : quarterPhaseTwirl (I.branch o) B =
      (1 / 4 : ℂ) • ∑ j : Fin 4, quarterPhaseBranch (I.branch o) j B := by
    rw [quarterPhaseTwirl, LinearMap.smul_apply, LinearMap.sum_apply]
  change quarterPhaseTwirl (I.branch o) B x.2 y.2 = _
  rw [h]
  simp only [ChannelAmplification, Matrix.smul_apply, Matrix.sum_apply, B]

/-- A branchwise homogeneous accuracy budget passes to the actual coarse
success outcome. The successful mixture uses Born masses and preserves
both mass bounds, even when one or more labelled outcomes have zero mass. -/
public theorem quarterPhaseInstrument_joint_accuracy {O : Type}
    [Fintype O] [DecidableEq O] (I : Instrument O 2 2) (o : O) (r : ℕ)
    (X ρ : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ) (hX : X.PosSemidef)
    (lo hi ε : ℝ)
    (hbudget : ∀ j : Fin 4,
      let C := ChannelAmplification (quarterPhaseBranch (I.branch o) j) r X
      let p := (Matrix.trace C).re
      lo ≤ p ∧ p ≤ hi ∧ Matrix.traceNorm (C - (p : ℂ) • ρ) ≤ 2 * ε * p) :
    let A := ChannelAmplification ((quarterPhaseInstrument I).branch o) r X
    let p := (Matrix.trace A).re
    p = (1 / 4 : ℝ) * (∑ j : Fin 4,
      (Matrix.trace (ChannelAmplification (quarterPhaseBranch (I.branch o) j) r X)).re) ∧
      lo ≤ p ∧ p ≤ hi ∧ Matrix.traceNorm (A - (p : ℂ) • ρ) ≤ 2 * ε * p ∧
      (p = 0 → A = 0) ∧
      (0 < p → Matrix.traceNorm (normalizedPositiveBranch A - ρ) / 2 ≤ ε) := by
  intro A p
  let R := fun j : Fin 4 => ChannelAmplification (quarterPhaseBranch (I.branch o) j) r X
  let q := fun j : Fin 4 => (Matrix.trace (R j)).re
  let w : ℝ := 1 / 4
  have hw : 0 ≤ w := by norm_num [w]
  have hOne : (∑ _j : Fin 4, w) = 1 := by norm_num [w, Fin.sum_univ_four]
  have hA : A = ∑ j : Fin 4, (w : ℂ) • R j := by
    simpa [w, R, Finset.smul_sum] using quarterPhaseInstrument_reference I o r X
  have hp : p = ∑ j : Fin 4, w * q j := by
    change (Matrix.trace A).re = _
    rw [hA, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [q, Matrix.trace_smul, Complex.mul_re]
  have havg : p = w * ∑ j : Fin 4, q j := by rw [hp, Finset.mul_sum]
  have hlo : lo ≤ p := by
    rw [hp]
    calc
      lo = ∑ _j : Fin 4, w * lo := by rw [← Finset.sum_mul, hOne, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbudget j).1 hw
  have hhi : p ≤ hi := by
    rw [hp]
    calc
      _ ≤ ∑ _j : Fin 4, w * hi :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbudget j).2.1 hw
      _ = hi := by rw [← Finset.sum_mul, hOne, one_mul]
  have hdev : A - (p : ℂ) • ρ = ∑ j : Fin 4, (w : ℂ) • (R j - (q j : ℂ) • ρ) := by
    rw [hA, hp]
    simp only [Complex.ofReal_sum, Finset.sum_smul, Complex.ofReal_mul,
      smul_sub, Finset.sum_sub_distrib, smul_smul]
  have hErr : Matrix.traceNorm (A - (p : ℂ) • ρ) ≤ 2 * ε * p := by
    rw [hdev]
    calc
      _ ≤ ∑ j : Fin 4, w * Matrix.traceNorm (R j - (q j : ℂ) • ρ) :=
        Qatlib.Concepts.MixedFidelity.FidelityMetric.traceNorm_weighted_sum_le
          (fun _ => w) (fun _ => hw) _
      _ ≤ ∑ j : Fin 4, w * (2 * ε * q j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbudget j).2.2 hw
      _ = _ := by
        rw [hp, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  refine ⟨havg, hlo, hhi, hErr, ?_, ?_⟩
  · intro hzero
    have hPSD : A.PosSemidef := (quarterPhaseInstrument I).cp o r X hX
    have him : (Matrix.trace A).im = 0 := (RCLike.nonneg_iff.mp hPSD.trace_nonneg).2
    exact hPSD.trace_eq_zero_iff.mp (Complex.ext hzero him)
  · intro hpPos
    have heq : normalizedPositiveBranch A - ρ =
        ((p⁻¹ : ℝ) : ℂ) • (A - (p : ℂ) • ρ) := by
      rw [normalizedPositiveBranch, ite_eq_left hpPos, smul_sub, smul_smul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hpPos.ne', Complex.ofReal_one, one_smul,
        Complex.ofReal_inv]
    rw [heq, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpPos.le)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ p⁻¹ * (2 * ε * p) := mul_le_mul_of_nonneg_left hErr (inv_nonneg.mpr hpPos.le)
      _ = _ := by field_simp [hpPos.ne']

/-- The diagonal phase sandwich acts on each matrix entry by its row
character times the conjugate of its column character. -/
private theorem diagonal_branch_entry (z : Fin 2 → ℂ) (A : Operator 2) (i k : Fin 2) :
    conjBranch (Matrix.diagonal z) A i k = z i * A i k * star (z k) := by
  simp [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Applying a diagonal phase to a matrix unit preserves the matrix unit
and multiplies it by the corresponding scalar character. -/
private theorem phase_matrixUnit (j : Fin 4) (c d : Fin 2) :
    conjBranch (quarterPhase j) (matrixUnit c d) =
      (quarterPhaseCharacter j c * star (quarterPhaseCharacter j d)) • matrixUnit c d := by
  ext i k
  rw [quarterPhase, diagonal_branch_entry]
  by_cases hi : i = c
  · by_cases hk : k = d
    · subst i
      subst k
      simp [matrixUnit]
    · have hz : matrixUnit c d i k = 0 :=
        Matrix.single_apply_of_col_ne c i (Ne.symm hk) 1
      simp [hz]
  · have hz : matrixUnit c d i k = 0 :=
      Matrix.single_apply_of_row_ne (Ne.symm hi) d k 1
    simp [hz]

/-- The scalar average of a qubit channel coefficient is one exactly on
matching diagonal-phase charges, and zero on the other coefficients. -/
private theorem quarterPhase_mask (c d a b : Fin 2) :
    (1 / 4 : ℂ) * ∑ j : Fin 4,
      quarterPhaseCharacter j c * star (quarterPhaseCharacter j d) *
        star (quarterPhaseCharacter j a) * quarterPhaseCharacter j b =
      if c.val + b.val = d.val + a.val then 1 else 0 := by
  fin_cases c <;> fin_cases d <;> fin_cases a <;> fin_cases b <;>
    norm_num [quarterPhaseCharacter, Fin.sum_univ_four, Complex.star_def,
      Complex.conj_I, Complex.I_mul_I, neg_mul, mul_neg]

/-- In input-output Choi order the branch twirl preserves exactly the two
matching-charge coherences and the four diagonal entries. -/
public theorem quarterPhaseTwirl_choi_mask (T : Operator 2 →ₗ[ℂ] Operator 2)
    (c d a b : Fin 2) :
    ChoiMatrix (quarterPhaseTwirl T) (c, a) (d, b) =
      if c.val + b.val = d.val + a.val then ChoiMatrix T (c, a) (d, b) else 0 := by
  have hentry (j : Fin 4) :
      quarterPhaseBranch T j (matrixUnit c d) a b =
        (quarterPhaseCharacter j c * star (quarterPhaseCharacter j d) *
          star (quarterPhaseCharacter j a) * quarterPhaseCharacter j b) *
          T (matrixUnit c d) a b := by
    simp only [quarterPhaseBranch, LinearMap.comp_apply, phase_matrixUnit, map_smul]
    change (quarterPhaseCharacter j c * star (quarterPhaseCharacter j d)) *
      (conjBranch (quarterPhase j)ᴴ (T (matrixUnit c d))) a b = _
    rw [quarterPhase, Matrix.diagonal_conjTranspose, diagonal_branch_entry]
    simp only [Pi.star_apply, star_star]
    ring
  change (quarterPhaseTwirl T (matrixUnit c d)) a b =
    if c.val + b.val = d.val + a.val then T (matrixUnit c d) a b else 0
  simp only [quarterPhaseTwirl, LinearMap.smul_apply, LinearMap.sum_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hentry, ← Finset.sum_mul, ← mul_assoc]
  rw [quarterPhase_mask]
  split <;> simp

/-- The two spectral endpoint traces determine the raw success trace of
the entire twirled map. -/
public theorem quarterPhaseTwirl_trace (T : Operator 2 →ₗ[ℂ] Operator 2) (A : Operator 2) :
    Matrix.trace (quarterPhaseTwirl T A) =
      A 0 0 * Matrix.trace (T (matrixUnit 0 0)) +
        A 1 1 * Matrix.trace (T (matrixUnit 1 1)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  rw [apply_eq_choiSum (quarterPhaseTwirl T) A 0 0,
    apply_eq_choiSum (quarterPhaseTwirl T) A 1 1]
  simp only [Fin.sum_univ_two, quarterPhaseTwirl_choi_mask]
  norm_num [ChoiMatrix]
  ring

/-- For a qubit twirl the trace-nonincrease test reduces exactly to the
two endpoint input effects. -/
public theorem quarterPhaseTwirl_tni_iff (T : Operator 2 →ₗ[ℂ] Operator 2) :
    TraceNonIncreasing (quarterPhaseTwirl T) ↔
      (Matrix.trace (T (matrixUnit 0 0))).re ≤ 1 ∧
        (Matrix.trace (T (matrixUnit 1 1))).re ≤ 1 := by
  have hUnit (j : Fin 2) : (matrixUnit j j).PosSemidef := by
    have he : matrixUnit j j = Matrix.diagonal (fun i => if i = j then (1 : ℂ) else 0) := by
      ext i k
      by_cases hi : i = j <;> by_cases hk : k = j <;> by_cases hik : i = k <;>
        simp_all [matrixUnit, eq_comm]
    rw [he]
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    split <;> simp
  constructor
  · intro h
    have endpoint (j : Fin 2) := h (hUnit j)
    have h0 := endpoint 0
    have h1 := endpoint 1
    rw [quarterPhaseTwirl_trace] at h0 h1
    constructor
    · simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, matrixUnit, Matrix.single_apply] using h0
    · simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, matrixUnit, Matrix.single_apply] using h1
  · rintro ⟨h0, h1⟩ X hX
    have ha : 0 ≤ (X 0 0).re ∧ (X 0 0).im = 0 :=
      RCLike.nonneg_iff.mp (hX.diag_nonneg (i := (0 : Fin 2)))
    have hb : 0 ≤ (X 1 1).re ∧ (X 1 1).im = 0 :=
      RCLike.nonneg_iff.mp (hX.diag_nonneg (i := (1 : Fin 2)))
    change (Matrix.trace (quarterPhaseTwirl T X)).re ≤ (Matrix.trace X).re
    have hTraceX : (Matrix.trace X).re = (X 0 0).re + (X 1 1).re := by
      simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    simp only [quarterPhaseTwirl_trace, hTraceX, Complex.add_re, Complex.mul_re, ha.2, hb.2,
      zero_mul, sub_zero]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left h0 ha.1).trans_eq (mul_one _))
      ((mul_le_mul_of_nonneg_left h1 hb.1).trans_eq (mul_one _))

/-- Every labelled phase branch fixes a diagonal target, including targets
whose action vanishes on some inputs. -/
public theorem quarterPhaseBranch_diagonal_target (z : Fin 2 → ℂ) (j : Fin 4) :
    quarterPhaseBranch (conjBranch (Matrix.diagonal z)) j = conjBranch (Matrix.diagonal z) := by
  have hComm := (Matrix.commute_diagonal z (quarterPhaseCharacter j)).eq
  have hUnit : (quarterPhase j)ᴴ * quarterPhase j = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp (quarterPhase_unitary j))
  simp only [quarterPhaseBranch, conjBranch_comp]
  change conjBranch ((quarterPhase j)ᴴ * (Matrix.diagonal z * quarterPhase j)) = _
  have hComm' : Matrix.diagonal z * quarterPhase j = quarterPhase j * Matrix.diagonal z := hComm
  rw [hComm', ← Matrix.mul_assoc, hUnit, Matrix.one_mul]

/-- Two opposite or nonopposite phase labels with equal weights cannot
simultaneously cancel the first and second characters of a unit circle. -/
public theorem two_fair_phase_labels_fail (z w : ℂ) (hz : z ≠ 0) :
    ¬ (z + w = 0 ∧ z ^ 2 + w ^ 2 = 0) := by
  rintro ⟨h₁, h₂⟩
  have hw : w = -z := by
    calc
      w = (z + w) - z := by ring
      _ = -z := by rw [h₁, zero_sub]
  rw [hw] at h₂
  have h : 2 * z ^ 2 = 0 := by
    calc
      _ = z ^ 2 + (-z) ^ 2 := by ring
      _ = 0 := h₂
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hz)) h

end QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
