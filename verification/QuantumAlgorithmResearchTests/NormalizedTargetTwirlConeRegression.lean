module

import QuantumAlgorithmResearch.TrotterDissipation.NormalizedTargetTwirlCone
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

set_option autoImplicit false

namespace Qatlib.Tests.NormalizedTargetTwirlConeRegression

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Matrix
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.TrotterDissipation.NormalizedTarget
open scoped BigOperators ComplexOrder

/-- The complete Public Kraus instrument has a scalar cone certificate
on its coarse success flag, including the joint trace and zero mass. -/
theorem coarse_kraus_twirl_scalar_certificate
    {Label : Type} [Fintype Label] (K : Label → Operator 2)
    (hK : (∑ o, (K o)ᴴ * K o) = 1) (keep : Label → Bool)
    (r : ℕ) (X : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ)
    (hX : X.PosSemidef) (htrace : Matrix.trace X = 1) :
    let I := (Instrument.ofKraus K hK).coarsen keep
    let S := (quarterPhaseInstrument I).branch true
    let Y := ChannelAmplification S r X
    ∃ (a b c d : ℝ) (z : ℂ),
      ChoiMatrix S = phaseConeChoi a b c d z ∧
        0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ Complex.normSq z ≤ a * d ∧
        a + b ≤ 1 ∧ c + d ≤ 1 ∧
        (Matrix.trace Y =
          ∑ i : Fin r, (X (i, 0) (i, 0) * ((a + b : ℝ) : ℂ) +
            X (i, 1) (i, 1) * ((c + d : ℝ) : ℂ))) ∧
        min (a + b) (c + d) ≤ (Matrix.trace Y).re ∧
        ((Matrix.trace Y).re = 0 → Y = 0) := by
  intro I S Y
  have hS : S = quarterPhaseTwirl (I.branch true) := quarterPhaseInstrument_branch I true
  have hCP : CompletelyPositive S := (quarterPhaseInstrument I).cp true
  have hTNI : TraceNonIncreasing S := (quarterPhaseInstrument I).tni true
  have hY : Y.PosSemidef := hCP r X hX
  rw [hS] at hCP hTNI
  obtain ⟨a, b, c, d, z, hJ, ha, hb, hc, hd, hz, h0, h1⟩ :=
    (quarterPhaseTwirl_cp_tni_iff (I.branch true)).mp ⟨hCP, hTNI⟩
  have hChoi : ChoiMatrix S = phaseConeChoi a b c d z := by
    rw [hS]
    exact hJ
  have hOut : Y = ChannelAmplification (quarterPhaseTwirl (I.branch true)) r X :=
    congrArg (fun T => ChannelAmplification T r X) hS
  refine ⟨a, b, c, d, z, hChoi, ha, hb, hc, hd, hz, h0, h1, ?_, ?_, ?_⟩
  · rw [hOut]
    exact quarterPhaseTwirl_reference_trace (I.branch true) hJ r X
  · rw [hOut]
    exact quarterPhaseTwirl_reference_success_lower (I.branch true) hJ r X hX htrace
  · intro hzero
    have him : (Matrix.trace Y).im = 0 := (RCLike.nonneg_iff.mp hY.trace_nonneg).2
    exact hY.trace_eq_zero_iff.mp (Complex.ext hzero him)


private def coneKrausFamily (u v t w : ℂ) (R : Operator 2) : Fin 4 → Operator 2 :=
  ![!![u, 0; 0, v], !![t, 0; 0, 0], !![0, 0; w, 0], R]

private noncomputable def coneCornerInstrument (u v t w : ℂ) (R : Operator 2)
    (hK : (∑ o, (coneKrausFamily u v t w R o)ᴴ * coneKrausFamily u v t w R o) = 1) :
    Instrument Bool 2 2 :=
  (Instrument.ofKraus (coneKrausFamily u v t w R) hK).coarsen (fun o => decide (o ≠ 3))

private theorem cone_corner_success (u v t w : ℂ) (R : Operator 2)
    (hK : (∑ o, (coneKrausFamily u v t w R o)ᴴ * coneKrausFamily u v t w R o) = 1)
    (X : Operator 2) :
    (coneCornerInstrument u v t w R hK).branch true X =
      conjBranch (!![u, 0; 0, v] : Operator 2) X +
        conjBranch (!![t, 0; 0, 0] : Operator 2) X +
        conjBranch (!![0, 0; w, 0] : Operator 2) X := by
  change (∑ o ∈ Finset.univ.filter (fun o : Fin 4 => decide (o ≠ 3) = true),
    (Instrument.ofKraus (coneKrausFamily u v t w R) hK).branch o) X = _
  simp only [Finset.sum_filter, Fin.sum_univ_four, coneKrausFamily]
  norm_num [add_assoc]

private theorem cone_corner_matrix_unit_entry (B : Operator 2) (i j a b : Fin 2) :
    conjBranch B (matrixUnit i j) a b = B a i * star (B b j) := by
  rw [conjBranch_apply, matrixUnit, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne (1 : ℂ) i j a k hk, zero_mul]
  · simp

/-- The phase-twirled diagonal arms and one directed jump give the
closed cone coordinates of the actual coarse success flag. -/
theorem canonical_kraus_twirl_computes_cone_coordinates
    (u v t w : ℂ) (R : Operator 2)
    (hK : (∑ o, (coneKrausFamily u v t w R o)ᴴ * coneKrausFamily u v t w R o) = 1) :
    ChoiMatrix ((quarterPhaseInstrument (coneCornerInstrument u v t w R hK)).branch true) =
      phaseConeChoi (Complex.normSq u + Complex.normSq t) (Complex.normSq w) 0 (Complex.normSq v) (u * star v) := by
  rw [quarterPhaseInstrument_branch]
  apply Matrix.ext
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [quarterPhaseTwirl_choi_mask]
  let Ku : Operator 2 := !![u, 0; 0, v]
  let Kt : Operator 2 := !![t, 0; 0, 0]
  let Kw : Operator 2 := !![0, 0; w, 0]
  have hEntry : (coneCornerInstrument u v t w R hK).branch true (matrixUnit i j) a b =
      Ku a i * star (Ku b j) + Kt a i * star (Kt b j) + Kw a i * star (Kw b j) := by
    rw [cone_corner_success]
    change (conjBranch Ku (matrixUnit i j) + conjBranch Kt (matrixUnit i j) +
      conjBranch Kw (matrixUnit i j)) a b = _
    rw [Matrix.add_apply, Matrix.add_apply, cone_corner_matrix_unit_entry Ku,
      cone_corner_matrix_unit_entry Kt, cone_corner_matrix_unit_entry Kw]
  change (if i.val + b.val = j.val + a.val then
    (coneCornerInstrument u v t w R hK).branch true (matrixUnit i j) a b else 0) = _
  rw [hEntry]
  have hs (x : ℂ) : x * star x = (Complex.normSq x : ℂ) := by
    rw [mul_comm]
    exact Complex.normSq_eq_conj_mul_self.symm
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b
  all_goals
    norm_num [Ku, Kt, Kw, phaseConeChoi, Matrix.diagonal_apply, Complex.ofReal_add, ← hs]
  all_goals ring

/-- The same physical cone coordinates compute the complete joint
success mass, including arbitrary off-diagonal reference blocks. -/
theorem canonical_kraus_twirl_reference_exact_mass
    (u v t w : ℂ) (R : Operator 2)
    (hK : (∑ o, (coneKrausFamily u v t w R o)ᴴ * coneKrausFamily u v t w R o) = 1)
    (r : ℕ) (X : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ) :
    Matrix.trace
      (ChannelAmplification ((quarterPhaseInstrument (coneCornerInstrument u v t w R hK)).branch true)
        r X) =
      ∑ i : Fin r, (X (i, 0) (i, 0) * ((Complex.normSq u + Complex.normSq t + Complex.normSq w : ℝ) : ℂ) +
        X (i, 1) (i, 1) * (Complex.normSq v : ℂ)) := by
  have hJ := canonical_kraus_twirl_computes_cone_coordinates u v t w R hK
  rw [quarterPhaseInstrument_branch] at hJ ⊢
  simpa only [zero_add] using quarterPhaseTwirl_reference_trace _ hJ r X

run_cmd
  for decl in [``quarterPhaseTwirl_cp_tni_iff, ``coarse_kraus_twirl_scalar_certificate,
      ``canonical_kraus_twirl_computes_cone_coordinates,
      ``canonical_kraus_twirl_reference_exact_mass] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."

end Qatlib.Tests.NormalizedTargetTwirlConeRegression
