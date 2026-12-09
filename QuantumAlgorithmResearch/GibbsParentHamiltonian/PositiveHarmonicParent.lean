import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicClockAttainment
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalShellClockStability
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! # A common exact clock, chosen before the Hamiltonian
A rule is indexed by its allowed harmonic order only. Its source contacts
are checked per proposal. The weights are strictly positive and the phases
are distinct in a single period. Existence does not imply a gate-cost bound. -/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

def InClockBand (ω : ℝ) (m : ℕ) (d : ℝ) : Prop :=
  ∃ k : ℤ, k.natAbs ≤ m ∧ d=(k:ℝ)*ω

def PhysicalClockBand {D : ℕ} {P : Type*}
    (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D) (ω : ℝ) (m : ℕ) : Prop :=
  ∀ p i j, hermPhysicalBohrFamily H hH (A p) i ≠ 0 →
    hermPhysicalBohrFamily H hH (A p) j ≠ 0 →
    InClockBand ω m (hermPhysicalBohrFrequencies H hH j-hermPhysicalBohrFrequencies H hH i)

structure PositiveHarmonicClock (β ω : ℝ) (m : ℕ) where
  weights : Fin (m+1) → ℝ
  times : Fin (m+1) → ℝ
  positive : ∀ i, 0 < weights i
  mass : ∑ i, weights i = 1
  distinctPhase : Function.Injective (fun i => Circle.exp (ω*times i))
  periodRange : ∀ i, -Real.pi < ω*times i ∧ ω*times i ≤ Real.pi
  moment : ∀ d, InClockBand ω m d →
    finiteClockMoment weights times d = (fullClockSymbol β d : ℂ)

theorem positiveHarmonicClock_exists {β ω : ℝ} (hb : 0 < β) (hw : ω ≠ 0) (m : ℕ) :
    Nonempty (PositiveHarmonicClock β ω m) := by
  obtain ⟨q,t,hq,hm,hd,hr,h⟩ := physicalHarmonicClock_exact_times hb hw m
  exact ⟨⟨q,t,hq,hm,hd,hr,fun d ⟨k,hk,he⟩ => he ▸ h k hk⟩⟩

theorem PositiveHarmonicClock.energy_eq {β ω : ℝ} {m : ℕ} (c : PositiveHarmonicClock β ω m)
    {D : ℕ} {P : Type*} [Fintype P] (H : Operator D) (hH : H.IsHermitian) (A : P → Operator D)
    (hs : PhysicalClockBand H hH A ω m) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X =
      physicalDllNodeEnergy H hH β A (fun j => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*c.weights j) c.times X :=
  physicalCkgDampedEnergy_eq_finiteDllClock_of_moments H hH β A _ _
    (fun p i j hi hj => c.moment _ (hs p i j hi hj)) X

theorem PositiveHarmonicClock.gap_eq {β ω : ℝ} {m : ℕ} (c : PositiveHarmonicClock β ω m)
    {n : ℕ} (hn : 0 < n) (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    (hb : 0 < β) (hs : PhysicalClockBand H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) ω m) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β =
      physicalLocalPauliDllNodePositiveGap n H hH β (fun j => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*c.weights j) c.times :=
  physicalLocalPauliCkgDampedPositiveGap_eq_finiteClock_of_moments hn H hH hb _ _
    (fun j => (c.positive j).le) (fun p i j hi hj => c.moment _ (hs p i j hi hj))

/-- Nonzero matrix readings, one per harmonic, force exact matching by any real
normalized time table. The linear observation may, for instance, be a parent
matrix coordinate. Its physical nonvanishing must be established for the model. -/
theorem clock_card_of_nonzero_harmonic_readings {β ω : ℝ} (hb : 0 < β) (hw : ω ≠ 0)
    (m s : ℕ) (q t : Fin s → ℝ) (mass : ∑ i, q i = 1)
    (reading : Fin m → ℂ) (hr : ∀ k, reading k ≠ 0)
    (he : ∀ k : Fin m,
      reading k * finiteClockMoment q t (((k.val+1 : ℕ):ℝ)*ω) =
        reading k * (fullClockSymbol β (((k.val+1 : ℕ):ℝ)*ω) : ℂ)) :
    m+1 ≤ s := by
  apply finiteClockMoment_card_ge_of_symbol_match hb hw m s q t
  intro k hk
  cases k with
  | zero => simp [finiteClockMoment_zero _ _ mass, fullClockSymbol]
  | succ k => exact mul_left_cancel₀ (hr ⟨k,by omega⟩) (he ⟨k,by omega⟩)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
