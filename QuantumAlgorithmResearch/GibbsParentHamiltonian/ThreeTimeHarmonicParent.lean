import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicThreeNode
import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicClockStrictness
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FiniteClockMomentTransport
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-! # Three actual positive DLL times exactly reproduce two harmonics
The three times and their weights are determined by the actual Gaussian-sech
symbol at ω and 2ω. They work at every positive inverse temperature. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Harmonic moment data: m is the cosine mean, s its second raw moment. -/
noncomputable def twoHarmonicMean (β ω : ℝ) := fullClockSymbol β ω
noncomputable def twoHarmonicSquare (β ω : ℝ) := (1 + fullClockSymbol β (2*ω))/2

noncomputable def threeClockWeight (β ω : ℝ) : Fin 3 → ℝ :=
  let w := HarmonicThreeNode.side (twoHarmonicMean β ω) (twoHarmonicSquare β ω)
  ![1-w,w/2,w/2]

noncomputable def threeClockTime (β ω : ℝ) : Fin 3 → ℝ :=
  let t := HarmonicThreeNode.time (twoHarmonicMean β ω) (twoHarmonicSquare β ω) ω
  ![0,t,-t]

theorem threeClockWeight_probability {β ω : ℝ} (hb : 0 < β) (hw : 0 < ω) :
    (∀ k, 0 < threeClockWeight β ω k) ∧ (∑ k, threeClockWeight β ω k) = 1 := by
  obtain ⟨_,hm,hv,hs⟩ := fullClockSymbol_two_harmonic_moments hb hw
  obtain ⟨ha,hb',hc,_,_⟩ := HarmonicThreeNode.moments hv hs hm
  constructor
  · intro k
    fin_cases k <;> first | exact ha | exact hb'
  · simpa only [Fin.sum_univ_three, threeClockWeight, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      twoHarmonicMean, twoHarmonicSquare] using! hc

private theorem threeClockMoment_eq_cos (β ω d : ℝ) :
    finiteClockMoment (threeClockWeight β ω) (threeClockTime β ω) d =
      (HarmonicThreeNode.rule (twoHarmonicMean β ω) (twoHarmonicSquare β ω) ω
        (fun t => Real.cos (d*t)) : ℂ) := by
  simp [finiteClockMoment, threeClockWeight, threeClockTime, Fin.sum_univ_three,
    HarmonicThreeNode.rule, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase]
  have h := Complex.two_cos ((d : ℂ) * (HarmonicThreeNode.time (twoHarmonicMean β ω) (twoHarmonicSquare β ω) ω : ℝ))
  simp only [neg_mul] at h
  linear_combination -(HarmonicThreeNode.side (twoHarmonicMean β ω) (twoHarmonicSquare β ω) : ℂ)/2 * h

def InTwoHarmonics (ω d : ℝ) : Prop :=
  d=0 ∨ d=ω ∨ d=2*ω ∨ d= -ω ∨ d= -(2*ω)

theorem threeClockMoment_exact {β ω : ℝ} (hb : 0 < β) (hw : 0 < ω) (d : ℝ)
    (hd : InTwoHarmonics ω d) :
    finiteClockMoment (threeClockWeight β ω) (threeClockTime β ω) d =
      (fullClockSymbol β d : ℂ) := by
  obtain ⟨_,hm,hv,hs⟩ := fullClockSymbol_two_harmonic_moments hb hw
  obtain ⟨h1,h2⟩ := HarmonicThreeNode.harmonics hv hs hm hw.ne'
  rw [threeClockMoment_eq_cos]
  apply congrArg Complex.ofReal
  change HarmonicThreeNode.rule (fullClockSymbol β ω) ((1+fullClockSymbol β (2*ω))/2)
    ω (fun t => Real.cos (d*t)) = fullClockSymbol β d
  have h2' : HarmonicThreeNode.rule (fullClockSymbol β ω) ((1+fullClockSymbol β (2*ω))/2)
      ω (fun t => Real.cos ((2*ω)*t)) = fullClockSymbol β (2*ω) := by
    simpa only [mul_assoc, show 2*((1+fullClockSymbol β (2*ω))/2)-1 =
      fullClockSymbol β (2*ω) by ring] using h2
  rcases hd with h | h | h | h | h <;> subst d
  · simp [fullClockSymbol, HarmonicThreeNode.mass]
  · exact h1
  · exact h2'
  · rw [HarmonicThreeNode.cosine_neg,fullClockSymbol_neg]
    exact h1
  · rw [HarmonicThreeNode.cosine_neg,fullClockSymbol_neg]
    exact h2'

/-- Exact physical three-time interpolation on two possibly simultaneous
harmonics; the condition refers to active, within-proposal differences. -/
theorem physicalCkgDampedEnergy_eq_threeDllTimes
    {D : ℕ} {P : Type*} [Fintype P] (H : Operator D) (hH : H.IsHermitian)
    {β ω : ℝ} (hb : 0 < β) (hw : 0 < ω) (A : P → Operator D)
    (hs : ∀ p i j, hermPhysicalBohrFamily H hH (A p) i ≠ 0 →
      hermPhysicalBohrFamily H hH (A p) j ≠ 0 →
      InTwoHarmonics ω (hermPhysicalBohrFrequencies H hH j-hermPhysicalBohrFrequencies H hH i))
    (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X =
      physicalDllNodeEnergy H hH β A (fun k => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*threeClockWeight β ω k)
        (threeClockTime β ω) X :=
  physicalCkgDampedEnergy_eq_finiteDllClock_of_moments H hH β A _ _
    (fun p i j hi hj => threeClockMoment_exact hb hw _ (hs p i j hi hj)) X

end QuantumAlgorithmResearch.GibbsParentHamiltonian
