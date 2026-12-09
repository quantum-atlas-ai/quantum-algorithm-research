module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSSATEnergy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Decoded success of a near-minimum-energy SAT lift
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

noncomputable section

open scoped Matrix BigOperators

namespace SumQLSSat

open SumQLSRound2

variable {n m : ℕ}

/-- A dyadic square root of the shift, using the clause count itself as a bit-length bound. -/
def scale (n m : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (n + m + 8)

/-- The positive dyadic shift in each clause term. -/
def shift (n m : ℕ) : ℝ := scale n m ^ 2

/-- The lift accuracy at which the SAT instance is read out. -/
def tolerance (n m : ℕ) : ℝ := scale n m / 64

/-- The parameter choices give a positive spectral floor when there is at least one clause. -/
theorem shift_pos (n m : ℕ) : 0 < shift n m := by unfold shift scale; positivity

/-- The shift is small enough that the mass of one satisfying mode controls the bad energy. -/
theorem shift_floor_le (n m : ℕ) :
    (m : ℝ) * shift n m ≤ (2 : ℝ)⁻¹ ^ n / 256 := by
  have hr : 0 ≤ scale n m := by unfold scale; positivity
  have hr₁ : scale n m ≤ 1 := by
    unfold scale
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hmNat : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hm : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hmNat
  have hb : (m : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    simpa using hm
  calc
    (m : ℝ) * shift n m ≤ (m : ℝ) * scale n m := by
      unfold shift
      exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr₁)])
        (Nat.cast_nonneg _)
    _ = (2 : ℝ)⁻¹ ^ n * (m * (2 : ℝ)⁻¹ ^ m) / 256 := by
      unfold scale
      rw [pow_add, pow_add]
      norm_num
      ring
    _ ≤ _ := by
      simpa using div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb
        (show 0 ≤ (2 : ℝ)⁻¹ ^ n by positivity)) (show (0 : ℝ) ≤ 256 by norm_num)

/-- At the chosen accuracy the squared Euclidean-to-energy conversion costs at most `1/1024`. -/
theorem tolerance_energy_sq (n m : ℕ) :
    (m * shift n m + m) * tolerance n m ^ 2 ≤ m * shift n m * (1 / 32 : ℝ) ^ 2 := by
  have hr : 0 ≤ scale n m := by unfold scale; positivity
  have hr₁ : scale n m ≤ 1 := by
    unfold scale
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hq : scale n m ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr₁)]
  have hm := mul_le_mul_of_nonneg_right (show scale n m ^ 2 + 1 ≤ 4 by linarith)
    (show 0 ≤ (m : ℝ) * scale n m ^ 2 by positivity)
  unfold tolerance shift
  nlinarith only [hm]

/-- The requested relative accuracy is strictly below the energy transfer threshold. -/
theorem tolerance_condition (n m : ℕ) (hm : 0 < m) :
    tolerance n m * Real.sqrt (((m : ℝ) * shift n m + m) / (m * shift n m)) <
      1 / 32 := by
  have hr : 0 < scale n m := by unfold scale; positivity
  have hr₁ : scale n m ≤ 1 := by
    unfold scale
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ha : 0 < (m : ℝ) * shift n m := mul_pos hm' (shift_pos n m)
  have hη : 0 ≤ tolerance n m := by unfold tolerance; positivity
  have hsq : tolerance n m ^ 2 * (((m : ℝ) * shift n m + m) / (m * shift n m)) =
      (scale n m ^ 2 + 1) / 4096 := by
    unfold shift tolerance
    field_simp
    norm_num
  rw [← Real.sqrt_sq hη, ← Real.sqrt_mul (sq_nonneg _)]
  apply (Real.sqrt_lt' (by norm_num)).2
  rw [hsq]
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr₁)]

/-- Any formula with at least one satisfying assignment has at most a `1/256` bad energy fraction. -/
theorem solution_concentrates (F : Formula n m) (hm : 0 < m)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (hex : ∃ s, Satisfies F s) :
    energyMass F (shift n m) U (inverse F (shift n m) * rhs n -
      witness F * (inverse F (shift n m) * rhs n)) ≤
      energyMass F (shift n m) U (inverse F (shift n m) * rhs n) / 256 := by
  let δ := shift n m
  have hd : 0 < δ := shift_pos n m
  have ha : 0 < (m : ℝ) * δ := mul_pos (by exact_mod_cast hm) hd
  obtain ⟨s, hs⟩ := hex
  change energyMass F δ U (inverse F δ * rhs n - witness F * (inverse F δ * rhs n)) ≤
    energyMass F δ U (inverse F δ * rhs n) / 256
  rw [energyMass_rejection F δ hd.le U hU, energyMass_spectral F δ hd.le U hU]
  simp only [solution_energy_mode F δ ha]
  have hbad : (∑ t : Assignment n, if Satisfies F t then 0 else
      (2 : ℝ)⁻¹ ^ n / eigenvalue F δ t) ≤ 1 := by
    calc
      _ ≤ ∑ _ : Assignment n, (2 : ℝ)⁻¹ ^ n := by
        apply Finset.sum_le_sum
        intro t _
        split
        · positivity
        · rename_i ht
          have heig : (1 : ℝ) ≤ eigenvalue F δ t := by linarith [eigenvalue_bad δ ht]
          rw [div_le_iff₀ (by linarith : 0 < eigenvalue F δ t)]
          exact le_mul_of_one_le_right (by positivity) heig
      _ = 1 := by
        simp [nsmul_eq_mul, mul_inv_cancel₀, inv_pow]
  have hgood : 256 ≤ ∑ t : Assignment n, (2 : ℝ)⁻¹ ^ n / eigenvalue F δ t := by
    have hsingle : 256 ≤ (2 : ℝ)⁻¹ ^ n / eigenvalue F δ s := by
      rw [eigenvalue_sat δ hs, le_div_iff₀ ha]
      linarith [shift_floor_le n m]
    exact hsingle.trans (Finset.single_le_sum
      (f := fun t => (2 : ℝ)⁻¹ ^ n / eigenvalue F δ t)
      (fun t _ => div_nonneg (by positivity) (ha.le.trans (eigenvalue_bounds F δ t).1))
      (Finset.mem_univ s))
  linarith

/-- The contract's Euclidean relative residual gives a relative energy error of at most `1/32`. -/
theorem energy_perturbation (F : Formula n m) (hm : 0 < m)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (x z : Matrix (Assignment n) (Fin 1) ℂ)
    (herr : columnNorm (z - x) ≤ tolerance n m * columnNorm x) :
    energyNorm F (shift n m) U (z - x) ≤ energyNorm F (shift n m) U x / 32 := by
  let δ := shift n m
  have hd := (shift_pos n m).le
  have hz : 0 ≤ columnNorm (z - x) := Real.sqrt_nonneg _
  have he := pow_le_pow_left₀ hz herr 2
  rw [columnNorm_sq, mul_pow, columnNorm_sq] at he
  apply (Real.sqrt_le_left (div_nonneg (Real.sqrt_nonneg _) (by norm_num))).2
  change energyMass F δ U (z - x) ≤ (energyNorm F δ U x / 32) ^ 2
  rw [div_pow, energyNorm, columnNorm_sq, ← energyMass]
  have hW : 0 ≤ (m : ℝ) * δ + m := by positivity
  have hmass := columnMass_nonneg x
  have hb := (energyMass_bounds F δ hd U hU x).1
  calc
    _ ≤ ((m : ℝ) * δ + m) * columnMass (z - x) :=
      (energyMass_bounds F δ hd U hU (z - x)).2
    _ ≤ ((m : ℝ) * δ + m) * (tolerance n m ^ 2 * columnMass x) :=
      mul_le_mul_of_nonneg_left he hW
    _ ≤ ((m : ℝ) * δ * (1 / 32) ^ 2) * columnMass x := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tolerance_energy_sq n m) hmass
    _ ≤ _ := by nlinarith only [hb]

/-- The triangle inequalities consume the concentration and residual on the same approximate solution. -/
theorem approximate_rejection (F : Formula n m) (hm : 0 < m)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (z : Matrix (Assignment n) (Fin 1) ℂ) (hex : ∃ s, Satisfies F s)
    (herr : columnNorm (z - inverse F (shift n m) * rhs n) ≤
      tolerance n m * columnNorm (inverse F (shift n m) * rhs n)) :
    energyMass F (shift n m) U (z - witness F * z) ≤
      (9 / 961) * energyMass F (shift n m) U z := by
  let δ := shift n m
  let x := inverse F δ * rhs n
  let E := energyNorm F δ U
  let Q := witness F
  have h₁ : E (x - Q * x) ≤ E x / 16 := by
    apply (Real.sqrt_le_left (div_nonneg (Real.sqrt_nonneg _) (by norm_num))).2
    change energyMass F δ U (x - Q * x) ≤ (E x / 16) ^ 2
    rw [div_pow]
    simp only [E, energyNorm, columnNorm_sq]
    change energyMass F δ U (x - Q * x) ≤ energyMass F δ U x / 16 ^ 2
    norm_num
    exact solution_concentrates F hm U hU hex
  have h₂ : E (z - x) ≤ E x / 32 := energy_perturbation F hm U hU x z herr
  have hneg : E (x - z) = E (z - x) := by
    have h : x - z = -(z - x) := by abel
    rw [h]
    simp only [E, energyNorm, columnNorm, columnMass, Matrix.mul_neg, Matrix.neg_apply,
      Complex.normSq_neg]
  have h₃ : (31 / 32 : ℝ) * E x ≤ E z := by
    have h := energyNorm_add_le F δ U z (x - z)
    change E (z + (x - z)) ≤ E z + E (x - z) at h
    rw [show z + (x - z) = x by abel, hneg] at h
    linarith
  have h₄ : E (z - Q * z) ≤ (3 / 31 : ℝ) * E z := by
    have h := energyNorm_add_le F δ U (x - Q * x) ((z - x) - Q * (z - x))
    have hd := (shift_pos n m).le
    have hc := energyNorm_rejection_le F δ hd U hU (z - x)
    change E ((x - Q * x) + (z - x - Q * (z - x))) ≤
      E (x - Q * x) + E (z - x - Q * (z - x)) at h
    change E (z - x - Q * (z - x)) ≤ E (z - x) at hc
    rw [show (x - Q * x) + (z - x - Q * (z - x)) = z - Q * z by
      rw [Matrix.mul_sub]; abel] at h
    linarith
  have hz : 0 ≤ E (z - Q * z) := Real.sqrt_nonneg _
  have hsq := pow_le_pow_left₀ hz h₄ 2
  rw [mul_pow] at hsq
  simpa only [E, energyNorm, columnNorm_sq, energyMass, show (3 / 31 : ℝ) ^ 2 = 9 / 961 by norm_num]
    using hsq

end SumQLSSat

namespace SumQLSSat

open SumQLSRound2

variable {n m : ℕ}

/-- The classical acceptance filter is an orthogonal projector. -/
theorem verifier_projector (F : Formula n m) :
    (verifier F)ᴴ = verifier F ∧ verifier F * verifier F = verifier F := by
  have h (s : Assignment n) : satIndicator F s * satIndicator F s = satIndicator F s := by
    unfold satIndicator
    split <;> simp
  simp [verifier, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Pi.star_apply, Complex.star_def,
    ← Complex.ofReal_mul, h]

/-- Unitary conjugation transports the verifier's orthogonal projection to the lift space. -/
theorem measurement_projector (F : Formula n m)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1) :
    (measurement F U)ᴴ = measurement F U ∧ measurement F U * measurement F U = measurement F U := by
  obtain ⟨hV, hVV⟩ := verifier_projector F
  have hD := (decoder_unitary U hU).1
  constructor
  · simp [measurement, Matrix.conjTranspose_mul, hV, Matrix.mul_assoc]
  · unfold measurement
    calc
      _ = (decoder U)ᴴ * (verifier F * (decoder U * (decoder U)ᴴ) * verifier F) *
          decoder U := by simp only [Matrix.mul_assoc]
      _ = _ := by simp [hD, hVV]

/-- The actually decoded Born acceptance of a lift satisfying the two lift contract inequalities. -/
theorem decoded_ideal_success (F : Formula n m) (hm : 0 < m)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (y : Matrix (Fin m × Assignment n) (Fin 1) ℂ) (hy : 0 < columnMass y)
    (hex : ∃ s, Satisfies F s)
    (hrow : 1 / 4 ≤ columnMass
      (rowProjection (factor F (shift n m) U) (inverse F (shift n m)) * y) / columnMass y)
    (herr : columnNorm
      (inverse F (shift n m) * ((factor F (shift n m) U) * y - rhs n)) ≤
        tolerance n m * columnNorm (inverse F (shift n m) * rhs n)) :
    (1 - 9 / 961) / 4 ≤ verifyMass F (decoder U * y) / columnMass y := by
  let δ := shift n m
  let L := factor F δ U
  let R := inverse F δ
  let P := rowProjection L R
  let Q := witness F
  let M := measurement F U
  let z := R * (L * y)
  have hδ : 0 < δ := shift_pos n m
  have ha : 0 < (m : ℝ) * δ := mul_pos (by exact_mod_cast hm) hδ
  have hA : L * Lᴴ = hamiltonian F δ := factor_gram F δ hδ.le U hU
  obtain ⟨hR, hRI, _⟩ := inverse_spec F δ ha
  have hInv : R * (L * Lᴴ) = 1 := by rw [hA]; exact hRI
  have hleft : M * Lᴴ = Lᴴ * Q := measurement_intertwine F δ U hU
  obtain ⟨hM, hMM⟩ := measurement_projector F U hU
  change Mᴴ = M at hM
  have hQ : Qᴴ = Q := xDiagonal_adjoint (satIndicator F)
  have hright : Q * L = L * M := by
    have h := congrArg Matrix.conjTranspose hleft
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM, hQ] using h.symm
  have hcomm : Q * R = R * Q := by
    simp [Q, R, witness, inverse, xDiagonal_mul, mul_comm]
  have hpy : P * y = Lᴴ * z := by
    simp [P, rowProjection, z, Matrix.mul_assoc]
  have hrejected : P * y - M * (P * y) = Lᴴ * (z - Q * z) := by
    rw [hpy, Matrix.mul_sub, ← Matrix.mul_assoc M Lᴴ z, hleft, Matrix.mul_assoc]
  have hbound := approximate_rejection F hm U hU z hex
    (by simpa only [δ, z, R, L, Matrix.mul_sub] using herr)
  change columnMass (Lᴴ * (z - Q * z)) ≤ (9 / 961) * columnMass (Lᴴ * z) at hbound
  rw [← hrejected, ← hpy] at hbound
  have hsplit := columnMass_projector_split M (P * y) hM hMM
  have hmon := rowWitness_le_fullWitness L R Q M y hR hInv hleft hright hcomm
  change columnMass (M * (P * y)) ≤ columnMass (M * y) at hmon
  have hp : (1 - 9 / 961) * columnMass (P * y) ≤ columnMass (M * y) := by linarith
  have hg : 1 / 4 * columnMass y ≤ columnMass (P * y) := (le_div_iff₀ hy).mp hrow
  rw [verifyMass_decoder F U hU, le_div_iff₀ hy]
  calc
    _ = (1 - 9 / 961) * (1 / 4 * columnMass y) := by ring
    _ ≤ (1 - 9 / 961) * columnMass (P * y) :=
      mul_le_mul_of_nonneg_left hg (by norm_num)
    _ ≤ _ := hp

/-- Classical acceptance probability for a law on decoded labels and assignments. -/
def accept (F : Formula n m) (p : Fin m × Assignment n → ℝ) : ℝ :=
  ∑ js, if Satisfies F js.2 then p js else 0

/-- Decoder output law for a nonzero ideal lift; only its direction is read. -/
def decodedLaw (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (y : Matrix (Fin m × Assignment n) (Fin 1) ℂ) (js : Fin m × Assignment n) : ℝ :=
  Complex.normSq ((decoder U * y) js 0) / columnMass y

/-- The decoded law gives exactly the normalized Born acceptance event. -/
theorem accept_decodedLaw (F : Formula n m)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (y : Matrix (Fin m × Assignment n) (Fin 1) ℂ) :
    accept F (decodedLaw U y) = verifyMass F (decoder U * y) / columnMass y := by
  unfold accept decodedLaw verifyMass
  simp only [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun js _ => by split <;> simp_all

/-- The accepted probability from five independent samples of the same decoded law. -/
def acceptFive (F : Formula n m) (p : Fin m × Assignment n → ℝ) : ℝ :=
  ∑ samples : Fin 5 → Fin m × Assignment n,
    if ∃ i, Satisfies F (samples i).2 then ∏ i, p (samples i) else 0

/-- Independence gives the complement of five consecutive failures. -/
theorem acceptFive_eq (F : Formula n m) (p : Fin m × Assignment n → ℝ)
    (hp : ∑ js, p js = 1) :
    acceptFive F p = 1 - (1 - accept F p) ^ 5 := by
  classical
  let fail (js : Fin m × Assignment n) : ℝ := if Satisfies F js.2 then 0 else p js
  have hfail : ∑ js, fail js = 1 - accept F p := by
    rw [← hp, accept, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun js _ => by unfold fail; split <;> simp_all
  unfold acceptFive
  have hpoint (samples : Fin 5 → Fin m × Assignment n) :
      (if ∃ i, Satisfies F (samples i).2 then ∏ i, p (samples i) else 0) =
        (∏ i, p (samples i)) - ∏ i, fail (samples i) := by
    by_cases h : ∃ i, Satisfies F (samples i).2
    · obtain ⟨i, hi⟩ := h
      have hz : (∏ j : Fin 5, fail (samples j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [fail, hi])
      rw [ite_eq_left ⟨i, hi⟩, hz, sub_zero]
    · push Not at h
      simp [h, fail]
  simp only [hpoint, Finset.sum_sub_distrib, ← Fintype.prod_sum, hp, hfail,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow]

/-- Any actual outcome law within the preparation and decoder event budgets passes with
probability above one fifth per trial and above two thirds in five independent trials. -/
theorem verified_sat_success (F : Formula n m) (hm : 0 < m)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (y : Matrix (Fin m × Assignment n) (Fin 1) ℂ) (hy : 0 < columnMass y)
    (hex : ∃ s, Satisfies F s)
    (hrow : 1 / 4 ≤ columnMass
      (rowProjection (factor F (shift n m) U) (inverse F (shift n m)) * y) / columnMass y)
    (herr : columnNorm
      (inverse F (shift n m) * ((factor F (shift n m) U) * y - rhs n)) ≤
        tolerance n m * columnNorm (inverse F (shift n m) * rhs n))
    (prepared actual : Fin m × Assignment n → ℝ)
    (nonnegative : ∀ js, 0 ≤ actual js) (normalized : ∑ js, actual js = 1)
    (prep : ∀ e : Finset (Fin m × Assignment n),
      (∑ js ∈ e, decodedLaw U y js) - (∑ js ∈ e, prepared js) ≤ 1 / 64)
    (decode : ∀ e : Finset (Fin m × Assignment n),
      (∑ js ∈ e, prepared js) - (∑ js ∈ e, actual js) ≤ 1 / 64) :
    1 / 5 < accept F actual ∧ 2 / 3 < acceptFive F actual := by
  have hideal := decoded_ideal_success F hm U hU y hy hex hrow herr
  rw [← accept_decodedLaw F U y] at hideal
  have hbudget (p q : Fin m × Assignment n → ℝ)
      (h : ∀ e : Finset (Fin m × Assignment n), (∑ js ∈ e, p js) - (∑ js ∈ e, q js) ≤ 1 / 64) :
      accept F p - accept F q ≤ 1 / 64 := by
    unfold accept
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    exact h (Finset.univ.filter fun js => Satisfies F js.2)
  have hp : 1 / 5 < accept F actual := by
    linarith [hbudget _ _ prep, hbudget _ _ decode]
  have hle : accept F actual ≤ 1 := by
    rw [accept, ← normalized]
    exact Finset.sum_le_sum fun js _ => by split <;> simp_all
  refine ⟨hp, ?_⟩
  rw [acceptFive_eq F actual normalized]
  have hf : (1 - accept F actual) ^ 5 ≤ (4 / 5 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hle) (by linarith) 5
  norm_num at hf
  linarith

/-- Exact polar decoding gives a normalized computational-basis outcome law. -/
theorem decodedLaw_normalized (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (y : Matrix (Fin m × Assignment n) (Fin 1) ℂ) (hy : 0 < columnMass y) :
    ∑ js, decodedLaw U y js = 1 := by
  simp only [decodedLaw, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← columnMass, columnMass_isometry _ (decoder_unitary U hU).2,
    mul_inv_cancel₀ (ne_of_gt hy)]

/-- For exact polar decoding, the five-run acceptance bound needs only the two lift
contract inequalities and a satisfying formula. -/
theorem exact_decoder_success (F : Formula n m) (hm : 0 < m)
    (U : Fin m → Matrix (Assignment n) (Assignment n) ℂ)
    (hU : ∀ j, U j * (U j)ᴴ = 1 ∧ (U j)ᴴ * U j = 1)
    (y : Matrix (Fin m × Assignment n) (Fin 1) ℂ) (hy : 0 < columnMass y)
    (hex : ∃ s, Satisfies F s)
    (hrow : 1 / 4 ≤ columnMass
      (rowProjection (factor F (shift n m) U) (inverse F (shift n m)) * y) / columnMass y)
    (herr : columnNorm
      (inverse F (shift n m) * ((factor F (shift n m) U) * y - rhs n)) ≤
        tolerance n m * columnNorm (inverse F (shift n m) * rhs n)) :
    1 / 5 < accept F (decodedLaw U y) ∧ 2 / 3 < acceptFive F (decodedLaw U y) := by
  refine verified_sat_success F hm U hU y hy hex hrow herr (decodedLaw U y) (decodedLaw U y)
    (fun _ => div_nonneg (Complex.normSq_nonneg _) hy.le) (decodedLaw_normalized U hU y hy) ?_ ?_
  · intro
    norm_num
  · intro
    norm_num

/-- Unsatisfiability forces rejection of all five samples, independently of their law. -/
theorem verified_unsat_rejects (F : Formula n m) (h : ¬ ∃ s, Satisfies F s)
    (p : Fin m × Assignment n → ℝ) : acceptFive F p = 0 := by
  have hn (samples : Fin 5 → Fin m × Assignment n) : ¬ ∃ i, Satisfies F (samples i).2 := by
    rintro ⟨i, hi⟩
    exact h ⟨(samples i).2, hi⟩
  simp [acceptFive, hn]

end SumQLSSat
