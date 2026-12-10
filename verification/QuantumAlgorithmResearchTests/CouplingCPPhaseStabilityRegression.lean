import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPhaseStability
import Mathlib.Data.Fin.Tuple.Basic
set_option backward.isDefEq.respectTransparency false
/-!
# Regression tests for stationary fibre mass and near-phase slow mixing

Verifies all theorem signatures from `GeneralPhaseFibreMass` and
`GeneralPhaseStability`, together with a concrete two-state (`Fin 2`) example
mixing the synchronous shift coupling and the coalescing coupling on the uniform
distribution. For every `0 < ε ≤ 1`, the integer phase lattice is `⊤`, while the
antisymmetric phase projector `z = ![1, -1]` decays to `sourceTarget` at the
exact rate `(1 - ε)^m`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Tests.CouplingCPPhaseStability

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open scoped BigOperators ComplexOrder

-- 1. Stationary fibre mass and convolution identity on any additive group `B`.
example {Ω B : Type*} [Fintype Ω] [DecidableEq Ω] [AddCommGroup B] [Fintype B]
    (S : CouplingSource Ω) (π : StationaryLaw S) (label : Ω → B) (q : B) :
    0 ≤ fibreMass π label q ∧ ∑ p : B, fibreMass π label p = 1 :=
  ⟨fibreMass_nonneg π label q, sum_fibreMass π label⟩

example {Ω B : Type*} [Fintype Ω] [DecidableEq Ω] [AddCommGroup B] [Fintype B]
    (S : CouplingSource Ω) (π : StationaryLaw S) (label : Ω → B)
    (hs : SupportRespects S label) (base : Ω) (q : B) :
    fibreMass π label q =
      ∑ p : B, incrementMass S label base (q - p) * fibreMass π label p :=
  fibreMass_convolution π label hs base q

example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (o : Ω)
    [Fintype (PhaseQuotient S o)] (base : Ω) (q : PhaseQuotient S o) :
    fibreMass π (phaseLabel S o) q =
      ∑ p : PhaseQuotient S o,
        incrementMass S (phaseLabel S o) base (q - p) * fibreMass π (phaseLabel S o) p :=
  phaseLabel_fibreMass_convolution π o base q

example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (hi : Irreducible S) (o : Ω)
    [Fintype (PhaseQuotient S o)] (q p : PhaseQuotient S o) :
    fibreMass π (phaseLabel S o) q = fibreMass π (phaseLabel S o) p ∧
      fibreMass π (phaseLabel S o) q = (Fintype.card (PhaseQuotient S o) : ℝ)⁻¹ :=
  ⟨phaseLabel_fibreMass_eq π hi q p, phaseLabel_fibreMass_eq_inv_card π hi q⟩

example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (hi : Irreducible S) (o : Ω)
    (χ : AddChar (PhaseQuotient S o) Circle) (hχ : χ ≠ 1) :
    characterProjector π χ * sourceTarget π = 0 ∧
      sourceTarget π * characterProjector π χ = 0 ∧
      Matrix.trace (sourceTarget π * characterProjector π χ) = 0 :=
  ⟨characterProjector_mul_sourceTarget_eq_zero_of_irreducible π hi hχ,
   sourceTarget_mul_characterProjector_eq_zero_of_irreducible π hi hχ,
   trace_sourceTarget_mul_characterProjector_eq_zero_of_irreducible π hi hχ⟩

-- 2. Character orthogonality under equal fibre mass.
example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (o : Ω)
    [Fintype (PhaseQuotient S o)] (c : ℝ)
    (hc : ∀ q : PhaseQuotient S o, fibreMass π (phaseLabel S o) q = c)
    (χ : AddChar (PhaseQuotient S o) Circle) :
    ∑ x : Ω, (π.prob x : ℂ) * (χ (phaseLabel S o x) : ℂ) =
      (c : ℂ) * ∑ q : PhaseQuotient S o, (χ q : ℂ) :=
  sum_prob_mul_character_of_fibreMass_eq π o c hc χ

example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (o : Ω)
    [Fintype (PhaseQuotient S o)] (c : ℝ)
    (hc : ∀ q : PhaseQuotient S o, fibreMass π (phaseLabel S o) q = c)
    (χ : AddChar (PhaseQuotient S o) Circle) (hχ : χ ≠ 1) :
    (∑ x : Ω, (π.prob x : ℂ) * (χ (phaseLabel S o x) : ℂ) = 0) ∧
      characterProjector π χ * sourceTarget π = 0 ∧
      sourceTarget π * characterProjector π χ = 0 ∧
      Matrix.trace (sourceTarget π * characterProjector π χ) = 0 :=
  ⟨sum_prob_mul_character_eq_zero_of_fibreMass_eq π o c hc χ hχ,
   characterProjector_mul_sourceTarget_eq_zero_of_fibreMass_eq π o c hc χ hχ,
   sourceTarget_mul_characterProjector_eq_zero_of_fibreMass_eq π o c hc χ hχ,
   trace_sourceTarget_mul_characterProjector_eq_zero_of_fibreMass_eq π o c hc χ hχ⟩

-- 3. Entrywise phase stability and deviation identities.
example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (z : Ω → ℂ) (hz : UnitPhases z) :
    1 - (Matrix.trace (phaseProjector π z * weightedLift S π (phaseProjector π z))).re =
      (1 / 2 : ℝ) * ∑ x, ∑ y, ∑ a, ∑ b,
        π.prob x * π.prob y * S.coupling a b x y *
          Complex.normSq (phaseCoherence z a b - phaseCoherence z x y) :=
  rayleigh_phaseDefect_eq π hz

example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (z : Ω → ℂ) (x y : Ω) :
    weightedLift S π (phaseProjector π z) x y - phaseProjector π z x y =
      sourceAmplitude π x * sourceAmplitude π y *
        ∑ a, ∑ b, (S.coupling a b x y : ℂ) * (phaseCoherence z a b - phaseCoherence z x y) :=
  weightedLift_phase_sub_entry π z x y

example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) (z : Ω → ℂ) (hz : UnitPhases z) (x y : Ω) :
    phaseDeviation π z x x = 0 ∧
      Matrix.trace (phaseDeviation π z) = 0 ∧
      phaseCoherence z x x - 1 = 0 ∧
      weightedLift S π (phaseDeviation π z) =
        weightedLift S π (phaseProjector π z) - sourceTarget π ∧
      weightedLift S π (phaseDeviation π z) x y =
        sourceAmplitude π x * sourceAmplitude π y *
          ∑ a, ∑ b, (S.coupling a b x y : ℂ) * (phaseCoherence z a b - 1) :=
  ⟨phaseDeviation_diag π hz x,
   phaseDeviation_trace π hz,
   phaseCoherence_diag_sub_one hz x,
   weightedLift_phaseDeviation π z,
   weightedLift_phaseDeviation_entry π z x y⟩

-- 4. Coalescing grand coupling and convex-combination slow mixing.
example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (π : Ω → ℝ) (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (z : Ω → ℂ) (hz : UnitPhases z) (o : Ω) :
    weightedLift (coalescingSource π hpos hsum) (coalescingLaw π hpos hsum)
        (phaseProjector (coalescingLaw π hpos hsum) z) =
      sourceTarget (coalescingLaw π hpos hsum) ∧
    phaseLattice (coalescingSource π hpos hsum) o = ⊤ :=
  ⟨weightedLift_coalescingSource_phaseProjector π hpos hsum (coalescingLaw π hpos hsum) hz,
   phaseLattice_coalescingSource_eq_top π hpos hsum o⟩

example {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : StationaryLaw S₀)
    (z : Ω → ℂ)
    (h₀ : weightedLift S₀ π (phaseProjector π z) = phaseProjector π z)
    (h₁ : weightedLift S₁ (π.toRight hker) (phaseProjector π z) = sourceTarget π)
    (m : ℕ) :
    ((weightedLift (convexSource S₀ S₁ hker ε hε0 hε1) (π.toConvex hker ε hε0 hε1))^[m])
        (phaseProjector π z) - sourceTarget π =
      (((1 - ε) ^ m : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π) :=
  iterated_weightedLift_phaseDeviation S₀ S₁ hker ε hε0 hε1 π z h₀ h₁ m

-- 5. Concrete `Fin 2` instance: synchronous shift coupling perturbed by coalescing coupling.
private theorem h10 : (1 : Fin 2) ≠ 0 := by decide
private theorem h01 : (0 : Fin 2) ≠ 1 := by decide

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr (Fin.eq_one_of_ne_zero x hx)

private def flip2 (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0

private noncomputable def unif2 : Fin 2 → ℝ := fun _ => 1 / 2

private theorem unif2_pos (x : Fin 2) : 0 < unif2 x := by norm_num [unif2]

private theorem unif2_sum : ∑ x : Fin 2, unif2 x = 1 := by
  norm_num [unif2, Fin.sum_univ_two]

private noncomputable def syncSource2 : CouplingSource (Fin 2) where
  kernel := fun a _ => unif2 a
  coupling := fun a b x y =>
    (if a = x ∧ b = y then 1 / 2 else 0) +
      (if a = flip2 x ∧ b = flip2 y then 1 / 2 else 0)
  nonneg := by intros; split_ifs <;> norm_num
  stochastic := fun _ => unif2_sum
  marginal_left := by
    intro a x y
    rcases fin2_eq_zero_or_one a with rfl | rfl <;>
      rcases fin2_eq_zero_or_one x with rfl | rfl <;>
      rcases fin2_eq_zero_or_one y with rfl | rfl <;>
      norm_num [unif2, flip2, Fin.sum_univ_two, h10, h01]
  marginal_right := by
    intro b x y
    rcases fin2_eq_zero_or_one b with rfl | rfl <;>
      rcases fin2_eq_zero_or_one x with rfl | rfl <;>
      rcases fin2_eq_zero_or_one y with rfl | rfl <;>
      norm_num [unif2, flip2, Fin.sum_univ_two, h10, h01]
  absorbing := by
    intro a b x
    rcases fin2_eq_zero_or_one a with rfl | rfl <;>
      rcases fin2_eq_zero_or_one b with rfl | rfl <;>
      rcases fin2_eq_zero_or_one x with rfl | rfl <;>
      norm_num [unif2, flip2, h10, h01]
  symmetric := by
    intro a b x y
    rcases fin2_eq_zero_or_one a with rfl | rfl <;>
      rcases fin2_eq_zero_or_one b with rfl | rfl <;>
      rcases fin2_eq_zero_or_one x with rfl | rfl <;>
      rcases fin2_eq_zero_or_one y with rfl | rfl <;>
      norm_num [flip2, h10, h01]

private noncomputable def syncLaw2 : StationaryLaw syncSource2 where
  prob := unif2
  positive := unif2_pos
  normalized := unif2_sum
  stationary := by
    intro a
    change ∑ x : Fin 2, unif2 a * unif2 x = unif2 a
    rw [← Finset.mul_sum, unif2_sum, mul_one]

private noncomputable def coalSource2 : CouplingSource (Fin 2) :=
  coalescingSource unif2 unif2_pos unif2_sum

private theorem sync_coal_kernel : syncSource2.kernel = coalSource2.kernel := rfl

private noncomputable def antisymPhase2 : Fin 2 → ℂ := ![1, -1]

private theorem antisymPhase2_unit : UnitPhases antisymPhase2 := by
  intro x
  rcases fin2_eq_zero_or_one x with rfl | rfl <;> simp [antisymPhase2]

private theorem antisymPhase2_flip (x : Fin 2) :
    antisymPhase2 (flip2 x) = -antisymPhase2 x := by
  rcases fin2_eq_zero_or_one x with rfl | rfl <;> simp [antisymPhase2, flip2]

private theorem antisymPhase2_coherence_flip (x y : Fin 2) :
    phaseCoherence antisymPhase2 (flip2 x) (flip2 y) =
      phaseCoherence antisymPhase2 x y := by
  simp only [phaseCoherence, antisymPhase2_flip, star_neg, neg_mul_neg]

private theorem syncSource2_fixes_antisymPhase2 :
    weightedLift syncSource2 syncLaw2 (phaseProjector syncLaw2 antisymPhase2) =
      phaseProjector syncLaw2 antisymPhase2 := by
  apply (phaseProjector_fixed_iff syncLaw2 antisymPhase2 antisymPhase2_unit).mpr
  intro a b x y hab
  dsimp [syncSource2] at hab
  by_cases h1 : a = x ∧ b = y
  · rcases h1 with ⟨rfl, rfl⟩
    rfl
  · by_cases h2 : a = flip2 x ∧ b = flip2 y
    · rcases h2 with ⟨rfl, rfl⟩
      exact antisymPhase2_coherence_flip x y
    · simp [h1, h2] at hab

-- For every `0 < ε ≤ 1`, the convex-combination coupling on `Fin 2` has `phaseLattice = ⊤`
-- alongside exact `(1 - ε)^m` slow decay of `z = ![1, -1]`.
example (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) :
    let hε0 := le_of_lt hε
    let Sε := convexSource syncSource2 coalSource2 sync_coal_kernel ε hε0 hε1
    let πε := syncLaw2.toConvex sync_coal_kernel ε hε0 hε1
    phaseLattice Sε 0 = ⊤ ∧
      ((weightedLift Sε πε)^[m]) (phaseProjector syncLaw2 (![1, -1])) - sourceTarget syncLaw2 =
        (((1 - ε) ^ m : ℝ) : ℂ) •
          (phaseProjector syncLaw2 (![1, -1]) - sourceTarget syncLaw2) := by
  refine ⟨phaseLattice_convexSource_eq_top_of_right syncSource2 coalSource2
    sync_coal_kernel ε (le_of_lt hε) hε1 hε 0
    (phaseLattice_coalescingSource_eq_top unif2 unif2_pos unif2_sum 0), ?_⟩
  exact iterated_weightedLift_phaseDeviation syncSource2 coalSource2
    sync_coal_kernel ε (le_of_lt hε) hε1 syncLaw2 antisymPhase2
    syncSource2_fixes_antisymPhase2
    (weightedLift_coalescingSource_phaseProjector unif2 unif2_pos unif2_sum
      (syncLaw2.toRight sync_coal_kernel) antisymPhase2_unit)
    m

#print axioms fibreMass_convolution
#print axioms phaseLabel_fibreMass_convolution
#print axioms phaseLabel_fibreMass_eq
#print axioms phaseLabel_fibreMass_eq_inv_card
#print axioms characterProjector_mul_sourceTarget_eq_zero_of_irreducible
#print axioms sum_prob_mul_character_eq_zero_of_fibreMass_eq
#print axioms characterProjector_mul_sourceTarget_eq_zero_of_fibreMass_eq
#print axioms sourceTarget_mul_characterProjector_eq_zero_of_fibreMass_eq
#print axioms trace_sourceTarget_mul_characterProjector_eq_zero_of_fibreMass_eq
#print axioms rayleigh_phaseDefect_eq
#print axioms weightedLift_phase_sub_entry
#print axioms weightedLift_phaseDeviation_entry
#print axioms weightedLift_coalescingSource_phaseProjector
#print axioms phaseLattice_coalescingSource_eq_top
#print axioms weightedLift_convexSource
#print axioms iterated_weightedLift_phaseDeviation
#print axioms phaseLattice_convexSource_eq_top_of_right

end Tests.CouplingCPPhaseStability
