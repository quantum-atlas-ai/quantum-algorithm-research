import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPhaseCharacters
set_option backward.isDefEq.respectTransparency false
/-!
# Stationary fibre mass on the integer phase quotient

For any additive support label `label : Ω → B` and stationary law `π`, the fibre
mass `fibreMass π label q` is the stationary probability of the fibre
`{x | label x = q}`. When the coupling support respects `label`, the common
one-copy increment law implies that `fibreMass π label` is stationary under
convolution with `incrementMass S label base`. When the fibres of
`phaseLabel S o` have equal stationary mass, every nontrivial phase character is
orthogonal to the stationary target `sourceTarget π`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open scoped BigOperators ComplexOrder

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The stationary mass of the fibre `{x : Ω | label x = q}`. -/
noncomputable def fibreMass {B : Type*} [AddCommGroup B] {S : CouplingSource Ω}
    (π : StationaryLaw S) (label : Ω → B) (q : B) : ℝ := by
  classical
  exact ∑ x, if label x = q then π.prob x else 0

theorem fibreMass_apply {B : Type*} [AddCommGroup B] [DecidableEq B] {S : CouplingSource Ω}
    (π : StationaryLaw S) (label : Ω → B) (q : B) :
    fibreMass π label q = ∑ x, if label x = q then π.prob x else 0 := by
  unfold fibreMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : label x = q <;> simp [h]

theorem fibreMass_nonneg {B : Type*} [AddCommGroup B] {S : CouplingSource Ω}
    (π : StationaryLaw S) (label : Ω → B) (q : B) :
    0 ≤ fibreMass π label q := by
  classical
  unfold fibreMass
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact le_of_lt (π.positive x)
  · exact le_refl 0

theorem sum_fibreMass {B : Type*} [AddCommGroup B] [Fintype B] {S : CouplingSource Ω}
    (π : StationaryLaw S) (label : Ω → B) :
    ∑ q : B, fibreMass π label q = 1 := by
  classical
  simp only [fibreMass]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact π.normalized

/-- Before using support invariance, the fibre mass is the stationary average of
the state-dependent increment probabilities into `q`. -/
theorem fibreMass_eq_sum_incrementMass {B : Type*} [AddCommGroup B] {S : CouplingSource Ω}
    (π : StationaryLaw S) (label : Ω → B) (q : B) :
    fibreMass π label q = ∑ x : Ω, incrementMass S label x (q - label x) * π.prob x := by
  classical
  simp only [fibreMass, incrementMass]
  have hcond (a x : Ω) : (label a - label x = q - label x) ↔ (label a = q) := sub_left_inj
  simp only [hcond, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : label a = q
  · simp [ha, π.stationary a]
  · simp [ha]

/-- Stationarity / convolution identity for the fibre mass under any additive
label respected by the coupling support. -/
theorem fibreMass_convolution {B : Type*} [AddCommGroup B] [Fintype B] {S : CouplingSource Ω}
    (π : StationaryLaw S) (label : Ω → B) (hs : SupportRespects S label)
    (base : Ω) (q : B) :
    fibreMass π label q =
      ∑ p : B, incrementMass S label base (q - p) * fibreMass π label p := by
  classical
  rw [fibreMass_eq_sum_incrementMass π label q]
  simp only [fibreMass, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [incrementMass_eq S label hs x base (q - label x)]

/-- Convolution identity for the canonical integer phase quotient. -/
theorem phaseLabel_fibreMass_convolution {S : CouplingSource Ω}
    (π : StationaryLaw S) (o : Ω) [Fintype (PhaseQuotient S o)]
    (base : Ω) (q : PhaseQuotient S o) :
    fibreMass π (phaseLabel S o) q =
      ∑ p : PhaseQuotient S o,
        incrementMass S (phaseLabel S o) base (q - p) * fibreMass π (phaseLabel S o) p :=
  fibreMass_convolution π (phaseLabel S o) (phaseLabel_support S o) base q

theorem incrementMass_nonneg {B : Type*} [AddCommGroup B]
    (S : CouplingSource Ω) (label : Ω → B) (x : Ω) (d : B) :
    0 ≤ incrementMass S label x d := by
  classical
  unfold incrementMass
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · exact kernel_nonneg S a x
  · exact le_refl 0

theorem sum_incrementMass {B : Type*} [AddCommGroup B] [Fintype B]
    (S : CouplingSource Ω) (label : Ω → B) (x : Ω) :
    ∑ d : B, incrementMass S label x d = 1 := by
  classical
  simp only [incrementMass]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact S.stochastic x

theorem sum_incrementMass_sub {B : Type*} [AddCommGroup B] [Fintype B]
    (S : CouplingSource Ω) (label : Ω → B) (x : Ω) (q : B) :
    ∑ p : B, incrementMass S label x (q - p) = 1 := by
  have heq :
      (∑ p : B, incrementMass S label x (q - p)) =
        ∑ d : B, incrementMass S label x d :=
    Fintype.sum_equiv (Equiv.subLeft q) _ _ (fun _ => rfl)
  rw [heq, sum_incrementMass]

/-- Maximum principle for the stationary fibre mass under an irreducible source
and a surjective support-respecting label. -/
theorem fibreMass_eq_of_irreducible {B : Type*} [AddCommGroup B] [Fintype B]
    {S : CouplingSource Ω} (π : StationaryLaw S) (label : Ω → B)
    (hs : SupportRespects S label) (hi : Irreducible S)
    (hsurj : Function.Surjective label) (q p : B) :
    fibreMass π label q = fibreMass π label p := by
  obtain ⟨base, _⟩ := hsurj q
  let f : B → ℝ := fibreMass π label
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f ⟨q, Finset.mem_univ q⟩
  have step_group (r s : B) (hr : f r = f m)
      (hrs : 0 < incrementMass S label base (r - s)) : f s = f m := by
    have hz : ∑ t : B, incrementMass S label base (r - t) * (f m - f t) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_incrementMass_sub, one_mul, ← fibreMass_convolution π label hs base r,
        hr, sub_self, f]
    have term : incrementMass S label base (r - s) * (f m - f s) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun t _ => mul_nonneg (incrementMass_nonneg S label base (r - t))
          (sub_nonneg.mpr (hm t (Finset.mem_univ t))))).mp hz s (Finset.mem_univ s)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp term).resolve_left (ne_of_gt hrs))).symm
  have step_state (y z : Ω) (hz : f (label z) = f m) (hyz : 0 < S.kernel z y) :
      f (label y) = f m := by
    have hpos_y : 0 < incrementMass S label y (label z - label y) :=
      (incrementMass_pos_iff S label y (label z - label y)).mpr ⟨z, hyz, rfl⟩
    have hpos_base : 0 < incrementMass S label base (label z - label y) := by
      rwa [← incrementMass_eq S label hs y base (label z - label y)]
    exact step_group (label z) (label y) hz hpos_base
  have all_path (u z : Ω)
      (path : Relation.ReflTransGen (fun x a => 0 < S.kernel a x) u z) :
      f (label z) = f m → f (label u) = f m := by
    induction path with
    | refl => exact fun h => h
    | @tail y z _ hyz ih => exact fun hz => ih (step_state y z hz hyz)
  obtain ⟨w, hw⟩ := hsurj m
  obtain ⟨u, rfl⟩ := hsurj q
  obtain ⟨v, rfl⟩ := hsurj p
  have hu : f (label u) = f m := all_path u w (hi u w) (congrArg f hw)
  have hv : f (label v) = f m := all_path v w (hi v w) (congrArg f hw)
  exact hu.trans hv.symm

/-- Under irreducibility, all fibres of `phaseLabel S o` have equal stationary mass. -/
theorem phaseLabel_fibreMass_eq {S : CouplingSource Ω}
    (π : StationaryLaw S) (hi : Irreducible S) {o : Ω}
    (q p : PhaseQuotient S o) :
    fibreMass π (phaseLabel S o) q = fibreMass π (phaseLabel S o) p := by
  letI : Finite (PhaseQuotient S o) := phaseQuotient_finite S o hi
  letI : Fintype (PhaseQuotient S o) := Fintype.ofFinite (PhaseQuotient S o)
  exact fibreMass_eq_of_irreducible π (phaseLabel S o) (phaseLabel_support S o)
    hi (phaseLabel_surjective S o hi) q p

/-- Under irreducibility, every phase fibre has stationary mass `|PhaseQuotient S o|⁻¹`. -/
theorem phaseLabel_fibreMass_eq_inv_card {S : CouplingSource Ω}
    (π : StationaryLaw S) (hi : Irreducible S) {o : Ω}
    [Fintype (PhaseQuotient S o)] (q : PhaseQuotient S o) :
    fibreMass π (phaseLabel S o) q = (Fintype.card (PhaseQuotient S o) : ℝ)⁻¹ := by
  have hsum : ∑ p : PhaseQuotient S o, fibreMass π (phaseLabel S o) p = 1 :=
    sum_fibreMass π (phaseLabel S o)
  have hconst (p : PhaseQuotient S o) :
      fibreMass π (phaseLabel S o) p = fibreMass π (phaseLabel S o) q :=
    phaseLabel_fibreMass_eq π hi p q
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card (PhaseQuotient S o) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hcard
  rw [hsum, mul_inv_cancel₀ hcard]

omit [Fintype Ω] [DecidableEq Ω] in
theorem circle_addChar_sum_eq_zero {B : Type*} [AddCommGroup B] [Fintype B]
    (χ : AddChar B Circle) (hχ : χ ≠ 1) :
    ∑ q : B, (χ q : ℂ) = 0 := by
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp hχ
  have hx' : (χ x : ℂ) ≠ 1 := fun h => hx (Circle.ext h)
  have hmul : (χ x : ℂ) * ∑ q : B, (χ q : ℂ) = ∑ q : B, (χ q : ℂ) := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun q => by
      change (χ x : ℂ) * (χ q : ℂ) = (χ (x + q) : ℂ)
      rw [AddChar.map_add_eq_mul, Circle.coe_mul])
  exact eq_zero_of_mul_eq_self_left hx' hmul

theorem sum_prob_mul_comp_label {B : Type*} [AddCommGroup B] [Fintype B] {S : CouplingSource Ω}
    (π : StationaryLaw S) (label : Ω → B) (f : B → ℂ) :
    ∑ x : Ω, (π.prob x : ℂ) * f (label x) =
      ∑ q : B, (fibreMass π label q : ℂ) * f q := by
  classical
  simp only [fibreMass, Complex.ofReal_sum, apply_ite (fun r : ℝ => (r : ℂ)),
    Complex.ofReal_zero, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem sum_prob_mul_character_of_fibreMass_eq {S : CouplingSource Ω}
    (π : StationaryLaw S) (o : Ω) [Fintype (PhaseQuotient S o)]
    (c : ℝ) (hc : ∀ q : PhaseQuotient S o, fibreMass π (phaseLabel S o) q = c)
    (χ : AddChar (PhaseQuotient S o) Circle) :
    ∑ x : Ω, (π.prob x : ℂ) * (χ (phaseLabel S o x) : ℂ) =
      (c : ℂ) * ∑ q : PhaseQuotient S o, (χ q : ℂ) := by
  rw [sum_prob_mul_comp_label π (phaseLabel S o) (fun q => (χ q : ℂ))]
  simp only [hc, ← Finset.mul_sum]

theorem sum_prob_mul_character_eq_zero_of_fibreMass_eq {S : CouplingSource Ω}
    (π : StationaryLaw S) (o : Ω) [Fintype (PhaseQuotient S o)]
    (c : ℝ) (hc : ∀ q : PhaseQuotient S o, fibreMass π (phaseLabel S o) q = c)
    (χ : AddChar (PhaseQuotient S o) Circle) (hχ : χ ≠ 1) :
    ∑ x : Ω, (π.prob x : ℂ) * (χ (phaseLabel S o x) : ℂ) = 0 := by
  rw [sum_prob_mul_character_of_fibreMass_eq π o c hc χ,
    circle_addChar_sum_eq_zero χ hχ, mul_zero]

theorem characterProjector_mul_sourceTarget_eq_zero_of_sum_eq_zero {S : CouplingSource Ω}
    (π : StationaryLaw S) {o : Ω} (χ : AddChar (PhaseQuotient S o) Circle)
    (hsum : ∑ x : Ω, (π.prob x : ℂ) * (χ (phaseLabel S o x) : ℂ) = 0) :
    characterProjector π χ * sourceTarget π = 0 := by
  have hstar : ∑ a : Ω, (π.prob a : ℂ) * star (χ (phaseLabel S o a) : ℂ) = 0 := by
    calc
      (∑ a : Ω, (π.prob a : ℂ) * star (χ (phaseLabel S o a) : ℂ)) =
          (starRingEnd ℂ) (∑ a : Ω, (π.prob a : ℂ) * (χ (phaseLabel S o a) : ℂ)) := by
        simp only [Complex.star_def, map_sum, map_mul, Complex.conj_ofReal]
      _ = 0 := by rw [hsum, map_zero]
  ext x y
  simp only [Matrix.mul_apply, Matrix.zero_apply, sourceTarget, characterProjector,
    phaseProjector_entry, phaseCoherence, characterPhases, sourceAmplitude_star]
  calc
    (∑ a : Ω, sourceAmplitude π x * sourceAmplitude π a *
        ((χ (phaseLabel S o x) : ℂ) * star (χ (phaseLabel S o a) : ℂ)) *
          (sourceAmplitude π a * sourceAmplitude π y)) =
      sourceAmplitude π x * sourceAmplitude π y * (χ (phaseLabel S o x) : ℂ) *
        ∑ a : Ω, sourceAmplitude π a ^ 2 * star (χ (phaseLabel S o a) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = 0 := by
      simp only [sourceAmplitude_sq, hstar, mul_zero]

theorem sourceTarget_mul_characterProjector_eq_zero_of_sum_eq_zero {S : CouplingSource Ω}
    (π : StationaryLaw S) {o : Ω} (χ : AddChar (PhaseQuotient S o) Circle)
    (hsum : ∑ x : Ω, (π.prob x : ℂ) * (χ (phaseLabel S o x) : ℂ) = 0) :
    sourceTarget π * characterProjector π χ = 0 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.zero_apply, sourceTarget, characterProjector,
    phaseProjector_entry, phaseCoherence, characterPhases, sourceAmplitude_star]
  calc
    (∑ a : Ω, sourceAmplitude π x * sourceAmplitude π a *
        (sourceAmplitude π a * sourceAmplitude π y *
          ((χ (phaseLabel S o a) : ℂ) * star (χ (phaseLabel S o y) : ℂ)))) =
      sourceAmplitude π x * sourceAmplitude π y * star (χ (phaseLabel S o y) : ℂ) *
        ∑ a : Ω, sourceAmplitude π a ^ 2 * (χ (phaseLabel S o a) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = 0 := by
      simp only [sourceAmplitude_sq, hsum, mul_zero]

theorem characterProjector_mul_sourceTarget_eq_zero_of_fibreMass_eq {S : CouplingSource Ω}
    (π : StationaryLaw S) (o : Ω) [Fintype (PhaseQuotient S o)]
    (c : ℝ) (hc : ∀ q : PhaseQuotient S o, fibreMass π (phaseLabel S o) q = c)
    (χ : AddChar (PhaseQuotient S o) Circle) (hχ : χ ≠ 1) :
    characterProjector π χ * sourceTarget π = 0 :=
  characterProjector_mul_sourceTarget_eq_zero_of_sum_eq_zero π χ
    (sum_prob_mul_character_eq_zero_of_fibreMass_eq π o c hc χ hχ)

theorem sourceTarget_mul_characterProjector_eq_zero_of_fibreMass_eq {S : CouplingSource Ω}
    (π : StationaryLaw S) (o : Ω) [Fintype (PhaseQuotient S o)]
    (c : ℝ) (hc : ∀ q : PhaseQuotient S o, fibreMass π (phaseLabel S o) q = c)
    (χ : AddChar (PhaseQuotient S o) Circle) (hχ : χ ≠ 1) :
    sourceTarget π * characterProjector π χ = 0 :=
  sourceTarget_mul_characterProjector_eq_zero_of_sum_eq_zero π χ
    (sum_prob_mul_character_eq_zero_of_fibreMass_eq π o c hc χ hχ)

theorem trace_sourceTarget_mul_characterProjector_eq_zero_of_fibreMass_eq {S : CouplingSource Ω}
    (π : StationaryLaw S) (o : Ω) [Fintype (PhaseQuotient S o)]
    (c : ℝ) (hc : ∀ q : PhaseQuotient S o, fibreMass π (phaseLabel S o) q = c)
    (χ : AddChar (PhaseQuotient S o) Circle) (hχ : χ ≠ 1) :
    Matrix.trace (sourceTarget π * characterProjector π χ) = 0 := by
  rw [sourceTarget_mul_characterProjector_eq_zero_of_fibreMass_eq π o c hc χ hχ, Matrix.trace_zero]

theorem sum_prob_mul_character_eq_zero_of_irreducible {S : CouplingSource Ω}
    (π : StationaryLaw S) (hi : Irreducible S) {o : Ω}
    {χ : AddChar (PhaseQuotient S o) Circle} (hχ : χ ≠ 1) :
    ∑ x : Ω, (π.prob x : ℂ) * (χ (phaseLabel S o x) : ℂ) = 0 := by
  letI : Finite (PhaseQuotient S o) := phaseQuotient_finite S o hi
  letI : Fintype (PhaseQuotient S o) := Fintype.ofFinite (PhaseQuotient S o)
  exact sum_prob_mul_character_eq_zero_of_fibreMass_eq π o
    (fibreMass π (phaseLabel S o) 0)
    (fun q => phaseLabel_fibreMass_eq π hi q 0) χ hχ

theorem characterProjector_mul_sourceTarget_eq_zero_of_irreducible {S : CouplingSource Ω}
    (π : StationaryLaw S) (hi : Irreducible S) {o : Ω}
    {χ : AddChar (PhaseQuotient S o) Circle} (hχ : χ ≠ 1) :
    characterProjector π χ * sourceTarget π = 0 :=
  characterProjector_mul_sourceTarget_eq_zero_of_sum_eq_zero π χ
    (sum_prob_mul_character_eq_zero_of_irreducible π hi hχ)

theorem sourceTarget_mul_characterProjector_eq_zero_of_irreducible {S : CouplingSource Ω}
    (π : StationaryLaw S) (hi : Irreducible S) {o : Ω}
    {χ : AddChar (PhaseQuotient S o) Circle} (hχ : χ ≠ 1) :
    sourceTarget π * characterProjector π χ = 0 :=
  sourceTarget_mul_characterProjector_eq_zero_of_sum_eq_zero π χ
    (sum_prob_mul_character_eq_zero_of_irreducible π hi hχ)

theorem trace_sourceTarget_mul_characterProjector_eq_zero_of_irreducible {S : CouplingSource Ω}
    (π : StationaryLaw S) (hi : Irreducible S) {o : Ω}
    {χ : AddChar (PhaseQuotient S o) Circle} (hχ : χ ≠ 1) :
    Matrix.trace (sourceTarget π * characterProjector π χ) = 0 := by
  rw [sourceTarget_mul_characterProjector_eq_zero_of_irreducible π hi hχ, Matrix.trace_zero]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General
