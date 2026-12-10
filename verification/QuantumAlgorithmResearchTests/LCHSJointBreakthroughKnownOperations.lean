module

public import QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalKnownOperations
public import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol.OutputReadout

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery.FiniteSupport.Protocol
open QuantumAlgorithmResearch.LCHSCommutatorScaling.JointOptimalKnownOperations
open scoped BigOperators Classical ComplexOrder

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- A conjugation-invariant Hermitian readout, centered on the actual baseline
conditional mean, lower-bounds paid known calls on the identity-source run.
The premises refer to the same realized branch states in the cost and the readout. -/
theorem physical_centered_knownOperation_lower {V : Type*} [Fintype V] [DecidableEq V]
    {D R : ℕ} (S : ℝ → Fin R) (P : Program D R)
    (A : KnownOperationSupports V P) (success : Finset (Path P))
    (H W : V → Operator D) (hH : ∀ j, H j ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hW : ∀ j, (H j)ᴴ * W j * H j = W j)
    (ρ : Operator D) (hρ : ρ.PosSemidef) (htrace : (Matrix.trace ρ).re = 1)
    (b : ℕ) (hb₀ : 0 < b) (hb : ∀ p s, s ∈ supportsOnPath P A p → s.card ≤ b)
    (hlocal : ∀ j, CoordinateLocality (unitaryChannel (H j) (hH j)) j P A)
    (C p₀ γ : ℝ) (hC : 0 < C) (hγ : 0 ≤ γ) (m : V → ℝ)
    (hm : ∀ j, -C ≤ m j ∧ m j ≤ C)
    (hspectral : ∀ j (X : Operator D), X.PosSemidef →
      -C * (Matrix.trace X).re ≤ (Matrix.trace (W j * X)).re ∧
      (Matrix.trace (W j * X)).re ≤ C * (Matrix.trace X).re)
    (hcenter : ∀ j,
      (∑ p ∈ success, (Matrix.trace (W j *
        pathMap (fun _ => QuantumChannel.id D) S P p ρ)).re) =
      m j * ∑ p ∈ success, (Matrix.trace (pathMap (fun _ => QuantumChannel.id D) S P p ρ)).re)
    (hsuccess : ∀ j, p₀ ≤ ∑ p ∈ success,
      (Matrix.trace (pathMap (fun _ => unitaryChannel (H j) (hH j)) S P p ρ)).re)
    (hsep : ∀ j,
      (m j + γ) * (∑ p ∈ success,
        (Matrix.trace (pathMap (fun _ => unitaryChannel (H j) (hH j)) S P p ρ)).re) ≤
      ∑ p ∈ success, (Matrix.trace (W j *
        pathMap (fun _ => unitaryChannel (H j) (hH j)) S P p ρ)).re) :
    (Fintype.card V : ℝ) * p₀ * γ / (2 * C * (b : ℝ)) ≤ expectedKnownOperations S P A ρ := by
  classical
  let Q (j : V) := unitaryChannel (H j) (hH j)
  let observe (j : V) (p : Path P) (X : Operator D) :=
    if p ∈ success then (Matrix.trace (W j * X)).re - m j * (Matrix.trace X).re else 0
  have htraceW (j : V) (X : Operator D) :
      Matrix.trace (W j * (Q j).map X) = Matrix.trace (W j * X) := by
    change Matrix.trace (W j * (H j * X * (H j)ᴴ)) = _
    calc
      _ = Matrix.trace ((W j * H j) * (X * (H j)ᴴ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (((H j)ᴴ * (W j * H j)) * X) := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle' (W j * H j) X (H j)ᴴ
      _ = _ := by rw [← Matrix.mul_assoc (H j)ᴴ (W j) (H j), hW j]
  have hinv (j : V) (p : Path P) (X : Operator D) :
      observe j p ((Q j).map X) = observe j p X := by
    simp only [observe, htraceW, (Q j).tracePreserving X]
  have hbds (j : V) (p : Path P) (X : Operator D) (hX : X.PosSemidef) :
      (-C - m j) * (Matrix.trace X).re ≤ observe j p X ∧
        observe j p X ≤ (C - m j) * (Matrix.trace X).re := by
    by_cases hp : p ∈ success
    · simp only [observe, ite_eq_left hp, sub_mul]
      exact ⟨sub_le_sub_right (hspectral j X hX).1 _, sub_le_sub_right (hspectral j X hX).2 _⟩
    · simp only [observe, ite_eq_right hp]
      have hmass : 0 ≤ (Matrix.trace X).re := (RCLike.nonneg_iff.mp hX.trace_nonneg).1
      exact ⟨mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm j).1) hmass,
        mul_nonneg (sub_nonneg.mpr (hm j).2) hmass⟩
  have hread (O : Bool → QuantumChannel D D) (j : V) :
      (∑ p : Path P, observe j p (pathMap O S P p ρ)) =
        (∑ p ∈ success, (Matrix.trace (W j * pathMap O S P p ρ)).re) -
        m j * (∑ p ∈ success, (Matrix.trace (pathMap O S P p ρ)).re) := by
    have hf : Finset.univ.filter (fun p : Path P => p ∈ success) = success := by
      ext p
      simp
    simp only [observe]
    rw [← Finset.sum_filter, hf, Finset.sum_sub_distrib, Finset.mul_sum]
  have hgap (j : V) : p₀ * γ ≤
      (∑ p : Path P, observe j p (pathMap (fun _ => Q j) S P p ρ)) -
      ∑ p : Path P, observe j p (pathMap (fun _ => QuantumChannel.id D) S P p ρ) := by
    rw [hread, hread, hcenter j, sub_self, sub_zero]
    let s := ∑ p ∈ success, (Matrix.trace (pathMap (fun _ => Q j) S P p ρ)).re
    calc
      _ ≤ s * γ := mul_le_mul_of_nonneg_right (hsuccess j) hγ
      _ = (m j + γ) * s - m j * s := by ring
      _ ≤ _ := sub_le_sub_right (hsep j) _
  have hlower := expectedKnownOperations_of_readout_gap Q S P A ρ hρ htrace b hb hlocal
    observe hinv (fun j => -C - m j) (fun j => C - m j) (2 * C) (p₀ * γ)
    (by positivity) (fun _ => by ring)
    (fun j p => (hbds j p _ ((pathMap_cp _ S P p).positive hρ)).1)
    (fun j p => (hbds j p _ ((pathMap_cp _ S P p).positive hρ)).2)
    hgap
  apply (div_le_iff₀ (by positivity : 0 < 2 * C * (b : ℝ))).mpr
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hlower

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
