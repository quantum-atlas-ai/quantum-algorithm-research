import QuantumAlgorithmResearch.CouplingCPCharacterization.LocalTarget
set_option backward.isDefEq.respectTransparency false
/-! # Independently prescribed local classical source and its real Gram vectors

Classical outputs are a,b : Fin 3; x,y : Fin 4 specify the free quantum
symbols 0/1/2 or the blocked vacancy context 3. Marginals sum a,b at fixed
x,y. These definitions precede and do not inspect any circuit output.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
open LocalRecipe
open scoped BigOperators Classical

theorem fixed_angle_masses : 0 < occupiedMass ∧ 0 < vacantMass ∧ occupiedMass + vacantMass = 1 := by
  have hs := Real.sqrt_nonneg 2
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  dsimp [occupiedMass, vacantMass]
  constructor
  · nlinarith
  constructor <;> nlinarith

noncomputable def localProbability (a : Fin 3) : ℝ := if a = 2 then vacantMass else occupiedMass / 2

noncomputable def originalLocalKernel (a : Fin 3) (x : Fin 4) : ℝ :=
  if x.val < 3 then localProbability a else if a = 2 then 1 else 0

/-- Original common-environment trine array, separately from the Gram formula. -/
noncomputable def originalLocalCoupling (a b : Fin 3) (x y : Fin 4) : ℝ :=
  if (¬ x.val < 3 ∧ a ≠ 2) ∨ (¬ y.val < 3 ∧ b ≠ 2) then 0
  else if x.val < 3 ∧ y.val < 3 then
    if a ≠ 2 ∧ b ≠ 2 then
      occupiedMass / 4 * (1 + (if a = b then 1 else -1) * (if x = y then 1 else -(1 / 2 : ℝ)))
    else if a = 2 ∧ b = 2 then vacantMass else 0
  else if x.val < 3 then localProbability a
  else if y.val < 3 then localProbability b else 1

/-- Redundant real trine coordinates at environment 1/2/3, common coordinate
0 and vacancy coordinate 4. No outside tag is appended. -/
noncomputable def originalLocalGram (a : Fin 3) (x : Fin 4) (r : Fin 8) : ℝ :=
  if x.val < 3 then
    if a = 2 then (if r = 4 then Real.sqrt vacantMass else 0)
    else if r = 0 then Real.sqrt occupiedMass / 2
    else (if a = 0 then 1 else -1) * (planeSign (contextSpin x) r : ℝ) *
      (Real.sqrt 2 / 4 * Real.sqrt occupiedMass)
  else if a = 2 then (if r = 0 then Real.sqrt occupiedMass
    else if r = 4 then Real.sqrt vacantMass else 0) else 0

noncomputable def originalCommonGram (r : Fin 8) : ℝ :=
  if r = 0 then Real.sqrt occupiedMass else if r = 4 then Real.sqrt vacantMass else 0

theorem originalLocalCoupling_gram (a b : Fin 3) (x y : Fin 4) :
    originalLocalCoupling a b x y = ∑ r : Fin 8, originalLocalGram a x r * originalLocalGram b y r := by
  have hb := Real.sq_sqrt (le_of_lt fixed_angle_masses.1)
  have he := Real.sq_sqrt (le_of_lt fixed_angle_masses.2.1)
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    norm_num +decide [originalLocalCoupling, originalLocalGram, localProbability, contextSpin, planeSign,
      Fin.sum_univ_succ] <;> ring_nf <;> norm_num only [hb, he, h2] <;>
      nlinarith [fixed_angle_masses.2.2]

theorem originalLocalGram_sum (x : Fin 4) (r : Fin 8) :
    (∑ a : Fin 3, originalLocalGram a x r) = originalCommonGram r := by
  fin_cases x <;> fin_cases r <;>
    norm_num +decide [originalLocalGram, originalCommonGram, contextSpin, planeSign, Fin.sum_univ_succ]

theorem originalLocalKernel_sum (x : Fin 4) : (∑ a : Fin 3, originalLocalKernel a x) = 1 := by
  fin_cases x <;> norm_num +decide [originalLocalKernel, localProbability, Fin.sum_univ_succ] <;>
    linarith [fixed_angle_masses.2.2]

theorem originalLocalCoupling_nonneg (a b : Fin 3) (x y : Fin 4) :
    0 ≤ originalLocalCoupling a b x y := by
  have hb := fixed_angle_masses.1
  have he := fixed_angle_masses.2.1
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    norm_num +decide [originalLocalCoupling, localProbability] <;> positivity

theorem originalLocalCoupling_left (a : Fin 3) (x y : Fin 4) :
    (∑ b : Fin 3, originalLocalCoupling a b x y) = originalLocalKernel a x := by
  fin_cases a <;> fin_cases x <;> fin_cases y <;>
    norm_num +decide [originalLocalCoupling, originalLocalKernel, localProbability, Fin.sum_univ_succ] <;>
    linarith [fixed_angle_masses.2.2]

theorem originalLocalCoupling_blocked_right (a : Fin 3) (x : Fin 4) :
    originalLocalCoupling a 2 x 3 = originalLocalKernel a x := by
  fin_cases a <;> fin_cases x <;>
    norm_num +decide [originalLocalCoupling, originalLocalKernel, localProbability]

theorem originalLocalCoupling_symmetric (a b : Fin 3) (x y : Fin 4) :
    originalLocalCoupling a b x y = originalLocalCoupling b a y x := by
  rw [originalLocalCoupling_gram, originalLocalCoupling_gram]
  apply Finset.sum_congr rfl
  intro r _
  exact mul_comm _ _

theorem originalLocalCoupling_right (b : Fin 3) (x y : Fin 4) :
    (∑ a : Fin 3, originalLocalCoupling a b x y) = originalLocalKernel b y := by
  simp_rw [originalLocalCoupling_symmetric]
  exact originalLocalCoupling_left b y x

theorem originalLocalCoupling_absorbing (a b : Fin 3) (x : Fin 4) :
    originalLocalCoupling a b x x = if a = b then originalLocalKernel a x else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;>
    norm_num +decide [originalLocalCoupling, originalLocalKernel, localProbability] <;> ring

end QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle
