module

import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSSATComplexity
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms
import Mathlib.Tactic.Positivity

/-! Strict 3-CNF and decoded measurement consumers. -/

set_option autoImplicit false
set_option warningAsError true

open scoped Matrix BigOperators
open SumQLSSat SumQLSRound2

noncomputable section

/-- Three unit clauses require their corresponding variables to be true. -/
private def unitClause (i : Fin 3) (bad : Bool) : Clause 3 where
  support := {i}
  badBit := fun _ => bad
  arity := by simp

/-- The unique satisfying assignment is the all-true string. -/
private def allTrueFormula : Formula 3 3 := fun i => unitClause i false

/-- The all-true string satisfies the concrete formula. -/
private theorem allTrue_verifies : Satisfies allTrueFormula (fun _ => true) := by
  intro j hj
  exact Bool.noConfusion (hj ⟨j, by simp [allTrueFormula, unitClause]⟩)

/-- The example has a single solution, as every variable has a unit clause. -/
private theorem allTrue_unique (s : Assignment 3) (hs : Satisfies allTrueFormula s) :
    s = fun _ => true := by
  funext i
  cases hb : s i
  · exfalso
    apply hs i
    intro ⟨j, hj⟩
    have he : j = i := by simpa [allTrueFormula, unitClause] using hj
    simp [allTrueFormula, unitClause, he, hb]
  · rfl

/-- The spectrum of the concrete satisfiable formula has one floor mode and a unit gap. -/
example :
    eigenvalue allTrueFormula (shift 3 3) (fun _ => true) = 3 * shift 3 3 ∧
      ∀ s, s ≠ (fun _ => true) → 3 * shift 3 3 + 1 ≤ eigenvalue allTrueFormula (shift 3 3) s :=
  eigenvalue_unique allTrueFormula (shift 3 3) _ allTrue_verifies allTrue_unique

/-- Two conflicting unit clauses force a failure in every sample law. -/
private def conflictingFormula : Formula 3 2 :=
  fun i => unitClause 0 (decide (i = 0))

/-- No assignment satisfies the conflicting instance. -/
private theorem conflicting_unsat : ¬ ∃ s, Satisfies conflictingFormula s := by
  rintro ⟨s, hs⟩
  cases hb : s 0
  · apply hs 1
    intro ⟨i, hi⟩
    have hi' : i = 0 := by simpa [conflictingFormula, unitClause] using hi
    simp [conflictingFormula, unitClause, hi', hb]
  · apply hs 0
    intro ⟨i, hi⟩
    have hi' : i = 0 := by simpa [conflictingFormula, unitClause] using hi
    simp [conflictingFormula, unitClause, hi', hb]

/-- Full type check for the instance Hamiltonian and its assignment-basis diagonal. -/
example :
    (∑ j, localTerm (shift 3 3) (allTrueFormula j)) =
      walsh 3 * Matrix.diagonal
        (fun s => ((3 * shift 3 3 + ∑ j, (if (allTrueFormula j).bad s then 1 else 0) : ℝ) : ℂ))
          * walsh 3 :=
  hamiltonian_diagonal allTrueFormula (shift 3 3)

/-- An exact lift for the concrete formula is prepared with positive mass and decoded with
the constructed projector, including the five independent samples. -/
example :
    let U : Fin 3 → Matrix (Assignment 3) (Assignment 3) ℂ := fun _ => 1
    let y := (factor allTrueFormula (shift 3 3) U)ᴴ *
      (inverse allTrueFormula (shift 3 3) * rhs 3)
    1 / 5 < accept allTrueFormula (decodedLaw U y) ∧
      2 / 3 < acceptFive allTrueFormula (decodedLaw U y) := by
  let F := allTrueFormula
  let U : Fin 3 → Matrix (Assignment 3) (Assignment 3) ℂ := fun _ => 1
  let L := factor F (shift 3 3) U
  let R := inverse F (shift 3 3)
  let y := Lᴴ * (R * rhs 3)
  have hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1 := by intro; simp [U]
  have ha : 0 < (3 : ℝ) * shift 3 3 := mul_pos (by norm_num) (shift_pos 3 3)
  have hg : L * Lᴴ = hamiltonian F (shift 3 3) :=
    factor_gram F _ (shift_pos 3 3).le U hU
  have hi := (inverse_spec F _ ha).2
  change R * hamiltonian F _ = 1 ∧ hamiltonian F _ * R = 1 at hi
  have hfeasible : L * y = rhs 3 := exact_lift L R (rhs 3) (by rw [hg, hi.2])
  have hy : 0 < columnMass y := by
    by_contra! hn
    have hzero : columnMass y = 0 := le_antisymm hn (columnMass_nonneg y)
    have hz : y = 0 := by
      ext i j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      have hterm : Complex.normSq (y i 0) ≤ columnMass y :=
        Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (y j 0)) (Finset.mem_univ i)
      rw [hzero] at hterm
      exact Complex.normSq_eq_zero.mp (le_antisymm hterm (Complex.normSq_nonneg _))
    rw [hz, Matrix.mul_zero] at hfeasible
    have he := congrFun (congrFun hfeasible (fun _ => false)) (0 : Fin 1)
    simp [rhs, Matrix.zero_apply] at he
  refine exact_decoder_success F (by decide) U hU y hy ⟨_, allTrue_verifies⟩ ?_ ?_
  · rw [rowProjection_mul_adjoint L R (R * rhs 3) (by rw [hg, hi.1]),
      div_self (ne_of_gt hy)]
    norm_num
  · rw [hfeasible, sub_self, Matrix.mul_zero]
    have hη : 0 ≤ tolerance 3 3 := by unfold tolerance scale; positivity
    simpa [columnNorm, columnMass] using mul_nonneg hη (Real.sqrt_nonneg (columnMass (R * rhs 3)))

/-- The full SAT readout interface ties both errors and the Born law to one specified lift. -/
example {n m : ℕ} (F : Formula n m) (hm : 0 < m)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (y : Matrix (Fin m × Assignment n) (Fin 1) ℂ) (hy : 0 < columnMass y)
    (hasSAT : ∃ s, Satisfies F s)
    (hProjection : 1 / 4 ≤ columnMass
      (((factor F (shift n m) U)ᴴ * inverse F (shift n m) * factor F (shift n m) U) * y) /
        columnMass y)
    (residual : columnNorm
      (inverse F (shift n m) * (factor F (shift n m) U * y - rhs n)) ≤
        tolerance n m * columnNorm (inverse F (shift n m) * rhs n))
    (prepared actual : Fin m × Assignment n → ℝ)
    (hNonneg : ∀ js, 0 ≤ actual js) (hSum : ∑ js, actual js = 1)
    (preparationError : ∀ e : Finset (Fin m × Assignment n),
      (∑ js ∈ e, decodedLaw U y js) - (∑ js ∈ e, prepared js) ≤ 1 / 64)
    (decoderError : ∀ e : Finset (Fin m × Assignment n),
      (∑ js ∈ e, prepared js) - (∑ js ∈ e, actual js) ≤ 1 / 64) :
    1 / 5 < accept F actual ∧
      2 / 3 < ∑ samples : Fin 5 → Fin m × Assignment n,
        if ∃ i, Satisfies F (samples i).2 then ∏ i, actual (samples i) else 0 :=
  verified_sat_success F hm U hU y hy hasSAT hProjection residual prepared actual
    hNonneg hSum preparationError decoderError

/-- Any five outcomes, including imperfectly decoded outcomes, fail on this concrete formula. -/
example (p : Fin 2 × Assignment 3 → ℝ) : acceptFive conflictingFormula p = 0 :=
  verified_unsat_rejects conflictingFormula conflicting_unsat p

/-- The physically addressed decoder on two label bits and three data wires emits exactly the
three H instructions on the data wires. -/
example : squareRootDecoderWord 2 3 = [.h 2, .h 3, .h 4] := by decide

/-- Rejection is independent of the preparation word even for the actual native workflow. -/
example (gs : List Qatlib.Concepts.GateVocabulary.FiniteGateDescription.FiniteGateCode) :
    nativeSATProbability (l := 1) (a := 2) conflictingFormula gs = 0 :=
  verified_unsat_rejects conflictingFormula conflicting_unsat _

/-- The normalized event guarantee applies to a state and the actual operator, including synthesis
error in Euclidean operator norm. -/
example {I : Type*} [Fintype I] [DecidableEq I]
    (D E ρ : Matrix I I ℂ) (hD : Dᴴ * D = 1) (hE : Eᴴ * E = 1) (hρ : ρ.traceNorm = 1)
    (ε : ℝ) (he : open scoped Matrix.Norms.L2Operator in ‖D - E‖ ≤ ε) :
    (conjugate D ρ - conjugate E ρ).traceNorm / 2 ≤ ε :=
  (conjugate_traceDistance_le D E ρ hD hE hρ).trans he

run_cmd
  for decl in [``badProjector_tensor, ``hamiltonian_diagonal, ``factor_gram,
      ``measurement_intertwine, ``measurement_commutes_projection, ``verifyMass_decoder,
      ``solution_concentrates,
      ``energy_perturbation, ``decoded_ideal_success, ``acceptFive_eq,
      ``verified_sat_success, ``exact_decoder_success, ``verified_unsat_rejects,
      ``event_sub_le_traceDistance, ``conjugate_traceDistance_le, ``verified_sat_density,
      ``localTerm_mantissa, ``localMantissa_fits, ``spectral_fields_fit, ``binary_spectral_ratio,
      ``conditionLog_bound, ``tolerance_eq_binary, ``decoderPrecision_budget, ``sat_resource_fields,
      ``squareRootFactor_spec, ``squareRootDecoderWord_matrix, ``circuitState_run,
      ``basisLaw_reducedDensity, ``reducedDensity_decode, ``nativeSAT_gateCount,
      ``nativeSAT_correct] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}."
