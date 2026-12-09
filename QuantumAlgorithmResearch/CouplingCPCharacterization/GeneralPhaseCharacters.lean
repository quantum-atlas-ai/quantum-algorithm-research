import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPureFixed
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPhaseQuotient
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Characters of the actual integer phase quotient -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General
set_option autoImplicit false
open scoped BigOperators ComplexOrder
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

noncomputable def circlePhase (z : Ω → ℂ) (hz : UnitPhases z) (x : Ω) : Additive Circle :=
  Additive.ofMul ⟨z x, by
    apply mem_sphere_zero_iff_norm.mpr
    have h := hz x
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (z x)]⟩

noncomputable def rootPhaseHom (z : Ω → ℂ) (hz : UnitPhases z) :
    rootLattice Ω →+ Additive Circle where
  toFun v := ∑ x, (v : Ω → ℤ) x • circlePhase z hz x
  map_zero' := by simp
  map_add' v w := by simp [add_zsmul, Finset.sum_add_distrib]

theorem rootPhaseHom_root (z : Ω → ℂ) (hz : UnitPhases z) (o x : Ω) :
    rootPhaseHom z hz (rootVector o x) = circlePhase z hz x - circlePhase z hz o := by
  change (∑ i, ((if i = x then (1 : ℤ) else 0) - (if i = o then 1 else 0)) •
    circlePhase z hz i) = _
  simp only [sub_zsmul, ite_smul, one_zsmul, zero_zsmul]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  simp [sub_eq_add_neg]

omit [Fintype Ω] [DecidableEq Ω] in
theorem circlePhase_sub_eq_iff (z : Ω → ℂ) (hz : UnitPhases z) (a b x y : Ω) :
    circlePhase z hz a - circlePhase z hz b = circlePhase z hz x - circlePhase z hz y ↔
      phaseCoherence z a b = phaseCoherence z x y := by
  have identity (u v : Ω) :
      ((circlePhase z hz u - circlePhase z hz v).toMul : ℂ) = phaseCoherence z u v := by
    rw [toMul_sub, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
    rfl
  constructor
  · intro h
    simpa only [identity] using congrArg (fun q : Additive Circle => (q.toMul : ℂ)) h
  · intro h
    apply Additive.toMul.injective
    apply Circle.ext
    simpa only [identity] using h

theorem phaseLattice_le_rootPhaseHom_ker (S : CouplingSource Ω) (o : Ω)
    (z : Ω → ℂ) (hz : UnitPhases z)
    (hs : ∀ a b x y, 0 < S.coupling a b x y → phaseCoherence z a b = phaseCoherence z x y) :
    phaseLattice S o ≤ (rootPhaseHom z hz).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro v ⟨a, b, x, y, hp, rfl⟩
  change rootPhaseHom z hz _ = 0
  simp only [map_add, map_sub, rootPhaseHom_root]
  have h := (circlePhase_sub_eq_iff z hz a b x y).mpr (hs a b x y hp)
  calc
    _ = (circlePhase z hz a - circlePhase z hz b) -
        (circlePhase z hz x - circlePhase z hz y) := by abel
    _ = 0 := sub_eq_zero.mpr h

noncomputable def phaseCharacter (S : CouplingSource Ω) (o : Ω)
    (z : Ω → ℂ) (hz : UnitPhases z)
    (hs : ∀ a b x y, 0 < S.coupling a b x y → phaseCoherence z a b = phaseCoherence z x y) :
    AddChar (PhaseQuotient S o) Circle :=
  AddChar.toAddMonoidHomEquiv.symm (QuotientAddGroup.lift (phaseLattice S o)
    (rootPhaseHom z hz) (phaseLattice_le_rootPhaseHom_ker S o z hz hs))

theorem phaseCharacter_label (S : CouplingSource Ω) (o : Ω)
    (z : Ω → ℂ) (hz : UnitPhases z)
    (hs : ∀ a b x y, 0 < S.coupling a b x y → phaseCoherence z a b = phaseCoherence z x y)
    (x : Ω) :
    (phaseCharacter S o z hz hs (phaseLabel S o x) : ℂ) = z x / z o := by
  change ((rootPhaseHom z hz (rootVector o x)).toMul : ℂ) = _
  rw [rootPhaseHom_root]
  rfl

noncomputable def characterPhases {S : CouplingSource Ω} {o : Ω}
    (χ : AddChar (PhaseQuotient S o) Circle) : Ω → ℂ :=
  fun x => (χ (phaseLabel S o x) : ℂ)

theorem characterPhases_unit {S : CouplingSource Ω} {o : Ω}
    (χ : AddChar (PhaseQuotient S o) Circle) : UnitPhases (characterPhases χ) :=
  fun _ => Circle.normSq_coe _

theorem characterPhases_support {S : CouplingSource Ω} {o : Ω}
    (χ : AddChar (PhaseQuotient S o) Circle) :
    ∀ a b x y, 0 < S.coupling a b x y →
      phaseCoherence (characterPhases χ) a b = phaseCoherence (characterPhases χ) x y := by
  intro a b x y hp
  apply (circlePhase_sub_eq_iff _ (characterPhases_unit χ) a b x y).mp
  have hs := phaseLabel_support S o a b x y hp
  have hd : phaseLabel S o a - phaseLabel S o b =
      phaseLabel S o x - phaseLabel S o y := by
    apply sub_eq_zero.mp
    calc
      _ = (phaseLabel S o a - phaseLabel S o x) -
        (phaseLabel S o b - phaseLabel S o y) := by abel
      _ = 0 := sub_eq_zero.mpr hs
  have h := congrArg χ.toAddMonoidHom hd
  change χ.toAddMonoidHom (phaseLabel S o a) - χ.toAddMonoidHom (phaseLabel S o b) =
    χ.toAddMonoidHom (phaseLabel S o x) - χ.toAddMonoidHom (phaseLabel S o y)
  simpa only [map_sub] using h

noncomputable def characterProjector {S : CouplingSource Ω} (π : StationaryLaw S)
    {o : Ω} (χ : AddChar (PhaseQuotient S o) Circle) : Matrix Ω Ω ℂ :=
  phaseProjector π (characterPhases χ)

theorem characterProjector_pure_fixed {S : CouplingSource Ω} (π : StationaryLaw S)
    {o : Ω} (χ : AddChar (PhaseQuotient S o) Circle) :
    (characterProjector π χ).PosSemidef ∧ Matrix.trace (characterProjector π χ) = 1 ∧
      characterProjector π χ * characterProjector π χ = characterProjector π χ ∧
        weightedLift S π (characterProjector π χ) = characterProjector π χ := by
  obtain ⟨hpsd, htr, hid⟩ := phaseProjector_density π _ (characterPhases_unit χ)
  exact ⟨hpsd, htr, hid, (phaseProjector_fixed_iff π _ (characterPhases_unit χ)).mpr
    (characterPhases_support χ)⟩

theorem phaseCharacter_projector {S : CouplingSource Ω} (π : StationaryLaw S) (o : Ω)
    (z : Ω → ℂ) (hz : UnitPhases z)
    (hs : ∀ a b x y, 0 < S.coupling a b x y → phaseCoherence z a b = phaseCoherence z x y) :
    characterProjector π (phaseCharacter S o z hz hs) = phaseProjector π z := by
  have ho : z o * (starRingEnd ℂ) (z o) = 1 := by
    change z o * (starRingEnd ℂ) (z o) = 1
    rw [Complex.mul_conj, hz o, Complex.ofReal_one]
  ext x y
  change phaseProjector π _ x y = _
  rw [phaseProjector_entry, phaseProjector_entry]
  congr 1
  dsimp only [phaseCoherence, characterPhases]
  rw [phaseCharacter_label, phaseCharacter_label]
  change z x / z o * (starRingEnd ℂ) (z y / z o) = z x * (starRingEnd ℂ) (z y)
  rw [map_div₀, div_mul_div_comm, ho, div_one]

theorem pure_fixed_iff_character {S : CouplingSource Ω} (π : StationaryLaw S)
    (hi : Irreducible S) (o : Ω) (A : Matrix Ω Ω ℂ) :
    (A.PosSemidef ∧ Matrix.trace A = 1 ∧ A * A = A ∧ weightedLift S π A = A) ↔
      ∃ χ : AddChar (PhaseQuotient S o) Circle, A = characterProjector π χ := by
  constructor
  · intro h
    obtain ⟨z, hz, rfl, hs⟩ := (pure_fixed_iff_phase_support π hi A).mp h
    exact ⟨phaseCharacter S o z hz hs, (phaseCharacter_projector π o z hz hs).symm⟩
  · rintro ⟨χ, rfl⟩
    exact characterProjector_pure_fixed π χ


theorem characterProjector_base_entry {S : CouplingSource Ω} (π : StationaryLaw S)
    (o x : Ω) (χ : AddChar (PhaseQuotient S o) Circle) :
    characterProjector π χ x o =
      sourceAmplitude π x * sourceAmplitude π o * (χ (phaseLabel S o x) : ℂ) := by
  simp [characterProjector, phaseProjector_entry, phaseCoherence, characterPhases,
    phaseLabel_base]

theorem characterProjector_injective {S : CouplingSource Ω} (π : StationaryLaw S)
    (hi : Irreducible S) (o : Ω) :
    Function.Injective (characterProjector π (o := o)) := by
  intro χ ψ h
  ext q
  obtain ⟨x, rfl⟩ := phaseLabel_surjective S o hi q
  have hx := congrFun (congrFun h x) o
  rw [characterProjector_base_entry, characterProjector_base_entry] at hx
  exact mul_left_cancel₀
    (mul_ne_zero (sourceAmplitude_ne_zero π x) (sourceAmplitude_ne_zero π o)) hx

@[simp] theorem characterProjector_zero {S : CouplingSource Ω} (π : StationaryLaw S) (o : Ω) :
    characterProjector π (0 : AddChar (PhaseQuotient S o) Circle) = sourceTarget π := by
  ext x y
  simp [characterProjector, phaseProjector, characterPhases, sourceTarget]

/-- Integer closure, not real span or saturation, characterizes unique PURE. -/
theorem pure_fixed_unique_iff {S : CouplingSource Ω} (π : StationaryLaw S)
    (hi : Irreducible S) (o : Ω) :
    (∀ A : Matrix Ω Ω ℂ, A.PosSemidef → Matrix.trace A = 1 → A * A = A →
      weightedLift S π A = A → A = sourceTarget π) ↔ phaseLattice S o = ⊤ := by
  letI : Finite (PhaseQuotient S o) := phaseQuotient_finite S o hi
  constructor
  · intro hunique
    have allchar (χ : AddChar (PhaseQuotient S o) Circle) : χ = 0 := by
      apply characterProjector_injective π hi o
      rw [characterProjector_zero]
      obtain ⟨hpsd, htr, hid, hfix⟩ := characterProjector_pure_fixed π χ
      exact hunique _ hpsd htr hid hfix
    have allq (q : PhaseQuotient S o) : q = 0 := by
      apply AddChar.forall_apply_eq_zero.mp
      intro ψ
      obtain ⟨χ, rfl⟩ := AddChar.circleEquivComplex.surjective ψ
      rw [allchar χ]
      rfl
    apply QuotientAddGroup.subsingleton_iff.mp
    exact ⟨fun a b => (allq a).trans (allq b).symm⟩
  · intro htop A hpsd htr hid hfix
    letI : Subsingleton (PhaseQuotient S o) := QuotientAddGroup.subsingleton_iff.mpr htop
    obtain ⟨χ, rfl⟩ := (pure_fixed_iff_character π hi o A).mp ⟨hpsd, htr, hid, hfix⟩
    have hz : χ = 0 := by
      ext q
      rw [Subsingleton.elim q 0]
      simp
    rw [hz, characterProjector_zero]

/-- General original-source CP and unique-pure-qsample criterion. -/
theorem general_cp_unique_pure_iff (n : ℕ) (S : CouplingSource (Fin n))
    (π : StationaryLaw S) (hi : Irreducible S) (o : Fin n) :
    (CompletelyPositive (weightedMap S π) ∧
      ∀ A, IsPureDensityOperator A → weightedLift S π A = A → A = sourceTarget π) ↔
        (reshuffled S).PosSemidef ∧ phaseLattice S o = ⊤ := by
  rw [weightedMap_completelyPositive_iff]
  apply and_congr_right
  intro _
  rw [← pure_fixed_unique_iff π hi o]
  constructor
  · intro h A hpsd htr hid hfix
    exact h A ⟨⟨hpsd, htr⟩, hid⟩ hfix
  · intro h A hA hfix
    exact h A hA.1.1 hA.1.2 hA.2 hfix


end QuantumAlgorithmResearch.CouplingCPCharacterization.General
