module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GluedReadout
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Grounded block solutions and resistance readout

-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

open GluedReadout
open scoped InnerProductSpace BigOperators

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The terminal right-hand side after eliminating the grounded interior. -/
def reducedDemand (A : X ≃ₗ[ℝ] X) (C : X →ₗ[ℝ] Y) (b : X) (q : Y) : Y :=
  q - projectedInterior A C b

/-- The terminal potential from the active Schur operator gives the solution of both blocks. -/
theorem grounded_block_solution
    (A : X ≃ₗ[ℝ] X) (B : Y →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y) (D W : Y →ₗ[ℝ] Y)
    (S : Y ≃ₗ[ℝ] Y) (hS : ∀ y, S y = schurApply A B C D y + W y)
    (b : X) (q : Y) :
    let y := S.symm (reducedDemand A C b q)
    let x := A.symm (b - B y)
    A x + B y = b ∧ C x + D y + W y = q := by
  dsimp only
  constructor
  · simp
  · let y := S.symm (reducedDemand A C b q)
    change C (A.symm (b - B y)) + D y + W y = q
    have h := hS y
    change S (S.symm (reducedDemand A C b q)) = schurApply A B C D y + W y at h
    rw [LinearEquiv.apply_symm_apply] at h
    simp only [schurApply, reducedDemand, projectedInterior] at h
    rw [map_sub, map_sub]
    calc
      _ = C (A.symm b) + (D y - C (A.symm (B y)) + W y) := by abel
      _ = q := by rw [← h]; abel

/-- A symmetric block solve splits the demand energy into Dirichlet and terminal energies. -/
theorem grounded_resistance_split
    (A : X ≃ₗ[ℝ] X) (B : Y →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y) (D W : Y →ₗ[ℝ] Y)
    (S : Y ≃ₗ[ℝ] Y) (hS : ∀ y, S y = schurApply A B C D y + W y)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hBC : ∀ u y, ⟪u, B y⟫_ℝ = ⟪C u, y⟫_ℝ)
    (b x : X) (q y : Y)
    (hx : A x + B y = b) (hy : C x + D y + W y = q) :
    ⟪b, x⟫_ℝ + ⟪q, y⟫_ℝ =
      ⟪b, A.symm b⟫_ℝ + ⟪reducedDemand A C b q, S.symm (reducedDemand A C b q)⟫_ℝ := by
  have hx' : x = A.symm (b - B y) := by
    rw [← hx, add_sub_cancel_right, LinearEquiv.symm_apply_apply]
  have hy' : y = S.symm (reducedDemand A C b q) := by
    apply S.injective
    rw [LinearEquiv.apply_symm_apply, hS]
    rw [hx', map_sub, map_sub] at hy
    simp only [schurApply, reducedDemand, projectedInterior]
    calc
      _ = (C (A.symm b) - C (A.symm (B y)) + D y + W y) - C (A.symm b) := by abel
      _ = _ := by rw [hy]
  have hpair : ⟪b, A.symm (B y)⟫_ℝ = ⟪C (A.symm b), y⟫_ℝ := by
    have he := hA (A.symm b) (A.symm (B y))
    rw [A.apply_symm_apply, A.apply_symm_apply, hBC] at he
    exact he
  rw [← hy', hx', map_sub, inner_sub_right, reducedDemand, projectedInterior, inner_sub_left, hpair]
  ring

/-- Testing a block perturbation on a harmonic extension gives the exact projection defect. -/
theorem harmonic_projection_defect
    (A A' : X ≃ₗ[ℝ] X) (B B' : Y →ₗ[ℝ] X) (C C' : X →ₗ[ℝ] Y)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hA' : ∀ u v, ⟪A' u, v⟫_ℝ = ⟪u, A' v⟫_ℝ)
    (hBC : ∀ u y, ⟪u, B y⟫_ℝ = ⟪C u, y⟫_ℝ)
    (hBC' : ∀ u y, ⟪u, B' y⟫_ℝ = ⟪C' u, y⟫_ℝ)
    (b : X) (q y : Y) :
    ⟪reducedDemand A C b q - reducedDemand A' C' b q, y⟫_ℝ =
      ⟪A'.symm b, A' (-A.symm (B y)) + B' y⟫_ℝ := by
  have he : ⟪A'.symm b, A' (A.symm (B y))⟫_ℝ = ⟪C (A.symm b), y⟫_ℝ := by
    rw [← hA', LinearEquiv.apply_symm_apply]
    have he := hA (A.symm b) (A.symm (B y))
    rw [A.apply_symm_apply, A.apply_symm_apply, hBC] at he
    exact he
  simp only [reducedDemand, projectedInterior, inner_sub_left, inner_add_right, map_neg,
    inner_neg_right, he, hBC']
  ring

/-- The symmetric two-sided quadratic error bound controls the cross term on two
energy-orthogonal directions. -/
theorem orthogonal_cross_bound {η u v a b c : ℝ}
    (hη : 0 ≤ η) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hLoewner : ∀ t : ℝ, |a * t ^ 2 + 2 * b * t + c| ≤ η * (u * t ^ 2 + v)) :
    |b| ≤ η * Real.sqrt u * Real.sqrt v := by
  have hp (t : ℝ) : 0 ≤ (η * u) * (t * t) + (-2 * b) * t + η * v := by
    have ht := (abs_le.mp (hLoewner t)).2
    have hn := (abs_le.mp (hLoewner (-t))).1
    linarith only [show 4 * b * t ≤ 2 * (η * (u * t ^ 2 + v)) by
      calc
        4 * b * t = (a * t ^ 2 + 2 * b * t + c) -
            (a * (-t) ^ 2 + 2 * b * (-t) + c) := by ring
        _ ≤ 2 * (η * (u * t ^ 2 + v)) := by
          rw [neg_sq] at hn
          linarith]
  have hdisc := discrim_le_zero hp
  unfold discrim at hdisc
  refine (sq_le_sq₀ (abs_nonneg b) (by positivity)).mp ?_
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  nlinarith only [hdisc]

/-- A mixed harmonic bound and Dirichlet coercivity give the relative projection bound
in the inverse terminal energy. -/
theorem projected_resistance_error
    {η u h e a c : ℝ} (hη : 0 ≤ η) (hη₁ : η < 1) (hu : 0 ≤ u) (he : 0 ≤ e)
    (hcoercive : (1 - η) * u ^ 2 ≤ u * Real.sqrt h)
    (hLoewner : ∀ t : ℝ, |a * t ^ 2 + 2 * e * t + c| ≤ η * (u ^ 2 * t ^ 2 + e)) :
    Real.sqrt e ≤ η * Real.sqrt h / (1 - η) := by
  have hcross := orthogonal_cross_bound hη (sq_nonneg u) he hLoewner
  rw [Real.sqrt_sq hu, abs_of_nonneg he] at hcross
  rw [← div_mul_eq_mul_div₀]
  exact projection_error hη hη₁ hu he hcoercive hcross

/-- The energy of a grounded Laplacian in interior and terminal coordinates. -/
noncomputable def groundedEnergy (A : X →ₗ[ℝ] X) (B : Y →ₗ[ℝ] X)
    (C : X →ₗ[ℝ] Y) (D : Y →ₗ[ℝ] Y) (x : X) (y : Y) : ℝ :=
  ⟪x, A x + B y⟫_ℝ + ⟪y, C x + D y⟫_ℝ

/-- Expanding along an interior line isolates the mixed block pairing. -/
private theorem groundedEnergy_expand
    (A : X →ₗ[ℝ] X) (B : Y →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y) (D : Y →ₗ[ℝ] Y)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hBC : ∀ u y, ⟪u, B y⟫_ℝ = ⟪C u, y⟫_ℝ) (u z : X) (y : Y) (t : ℝ) :
    groundedEnergy A B C D (t • u + z) y =
      ⟪u, A u⟫_ℝ * t ^ 2 + 2 * ⟪u, A z + B y⟫_ℝ * t + groundedEnergy A B C D z y := by
  rw [groundedEnergy, groundedEnergy]
  simp only [map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  have hx : ⟪z, A u⟫_ℝ = ⟪u, A z⟫_ℝ := (real_inner_comm _ _).trans (hA u z)
  have hy : ⟪y, C u⟫_ℝ = ⟪u, B y⟫_ℝ := (real_inner_comm _ _).trans (hBC u y).symm
  rw [hx, hy]
  ring

/-- A two-sided Loewner error controls the demand projection obtained from the approximate
interior inverse, in every terminal test direction. -/
theorem grounded_harmonic_cross (A A' : X ≃ₗ[ℝ] X) (B B' : Y →ₗ[ℝ] X)
    (C C' : X →ₗ[ℝ] Y) (D D' : Y →ₗ[ℝ] Y) (b : X) (q y : Y) (η : ℝ)
    (hη : 0 ≤ η)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hA' : ∀ u v, ⟪A' u, v⟫_ℝ = ⟪u, A' v⟫_ℝ)
    (hBC : ∀ u y, ⟪u, B y⟫_ℝ = ⟪C u, y⟫_ℝ)
    (hBC' : ∀ u y, ⟪u, B' y⟫_ℝ = ⟪C' u, y⟫_ℝ)
    (hEA : ∀ u : X, 0 ≤ ⟪u, A u⟫_ℝ)
    (hEM : 0 ≤ ⟪y, schurApply A B C D y⟫_ℝ)
    (hLoewner : ∀ x y, |groundedEnergy A'.toLinearMap B' C' D' x y -
      groundedEnergy A.toLinearMap B C D x y| ≤ η * groundedEnergy A.toLinearMap B C D x y) :
    |⟪reducedDemand A C b q - reducedDemand A' C' b q, y⟫_ℝ| ≤
      η * Real.sqrt ⟪A'.symm b, A (A'.symm b)⟫_ℝ *
        Real.sqrt ⟪y, schurApply A B C D y⟫_ℝ := by
  let u := A'.symm b
  let z := -A.symm (B y)
  have hHarmonic : A z + B y = 0 := by simp [z]
  have hEnergy : groundedEnergy A.toLinearMap B C D z y = ⟪y, schurApply A B C D y⟫_ℝ := by
    unfold groundedEnergy
    change ⟪z, A z + B y⟫_ℝ + ⟪y, C z + D y⟫_ℝ = _
    rw [hHarmonic, inner_zero_right, zero_add]
    simp [z, schurApply, sub_eq_add_neg, add_comm]
  rw [harmonic_projection_defect A A' B B' C C' hA hA' hBC hBC']
  change |⟪u, A' z + B' y⟫_ℝ| ≤ _
  refine orthogonal_cross_bound hη (hEA u) hEM (a := ⟪u, A' u⟫_ℝ - ⟪u, A u⟫_ℝ)
    (c := groundedEnergy A'.toLinearMap B' C' D' z y -
      groundedEnergy A.toLinearMap B C D z y) ?_
  intro t
  have h := hLoewner (t • u + z) y
  rw [groundedEnergy_expand _ _ _ _ hA' hBC', groundedEnergy_expand _ _ _ _ hA hBC] at h
  simp only [LinearEquiv.coe_coe, hHarmonic, inner_zero_right, mul_zero, zero_mul, add_zero,
    hEnergy] at h
  rw [hEnergy]
  convert h using 2
  ring

/-- A positive grounded interior block gives Cauchy–Schwarz in its energy pairing. -/
private theorem interior_cauchy (A : X ≃ₗ[ℝ] X)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hEA : ∀ u : X, 0 ≤ ⟪u, A u⟫_ℝ) (u v : X) :
    ⟪u, A v⟫_ℝ ≤ Real.sqrt ⟪u, A u⟫_ℝ * Real.sqrt ⟪v, A v⟫_ℝ := by
  have huv : ⟪v, A u⟫_ℝ = ⟪u, A v⟫_ℝ := (real_inner_comm _ _).trans (hA u v)
  have hp (t : ℝ) : 0 ≤ ⟪u, A u⟫_ℝ * (t * t) + (2 * ⟪u, A v⟫_ℝ) * t + ⟪v, A v⟫_ℝ := by
    have hh := hEA (t • u + v)
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, huv] at hh
    nlinarith only [hh]
  have hdisc := discrim_le_zero hp
  unfold discrim at hdisc
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_)
  rw [sq_abs, mul_pow, Real.sq_sqrt (hEA u), Real.sq_sqrt (hEA v)]
  nlinarith only [hdisc]

/-- A spectrally approximate grounded leaf preserves a projected demand up to
η/(1-η) times its Dirichlet energy norm. -/
theorem grounded_projection_error (A A' : X ≃ₗ[ℝ] X) (B B' : Y →ₗ[ℝ] X)
    (C C' : X →ₗ[ℝ] Y) (D D' : Y →ₗ[ℝ] Y) (M : Y ≃ₗ[ℝ] Y) (b : X) (q : Y)
    (η : ℝ) (hη : 0 ≤ η) (hη₁ : η < 1)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hA' : ∀ u v, ⟪A' u, v⟫_ℝ = ⟪u, A' v⟫_ℝ)
    (hBC : ∀ u y, ⟪u, B y⟫_ℝ = ⟪C u, y⟫_ℝ)
    (hBC' : ∀ u y, ⟪u, B' y⟫_ℝ = ⟪C' u, y⟫_ℝ)
    (hEA : ∀ u : X, 0 ≤ ⟪u, A u⟫_ℝ)
    (hM : ∀ y, M y = schurApply A B C D y) (hEM : ∀ y : Y, 0 ≤ ⟪y, M y⟫_ℝ)
    (hLoewner : ∀ x y, |groundedEnergy A'.toLinearMap B' C' D' x y -
      groundedEnergy A.toLinearMap B C D x y| ≤ η * groundedEnergy A.toLinearMap B C D x y) :
    let e := reducedDemand A C b q - reducedDemand A' C' b q
    Real.sqrt ⟪e, M.symm e⟫_ℝ ≤ η * Real.sqrt ⟪b, A.symm b⟫_ℝ / (1 - η) := by
  let e := reducedDemand A C b q - reducedDemand A' C' b q
  let y := M.symm e
  let u := A'.symm b
  have hy : M y = e := M.apply_symm_apply e
  have hu : A' u = b := A'.apply_symm_apply b
  have he : ⟪y, schurApply A B C D y⟫_ℝ = ⟪e, y⟫_ℝ := by rw [← hM, hy, real_inner_comm]
  have he₀ : 0 ≤ ⟪e, y⟫_ℝ := by rw [← he, ← hM]; exact hEM y
  have hCross := grounded_harmonic_cross A A' B B' C C' D D' b q y η hη
    hA hA' hBC hBC' hEA (by rw [he]; exact he₀) hLoewner
  change |⟪e, y⟫_ℝ| ≤ η * Real.sqrt ⟪u, A u⟫_ℝ * _ at hCross
  rw [he, abs_of_nonneg he₀] at hCross
  have hp := (abs_le.mp (hLoewner u 0)).1
  simp only [groundedEnergy, map_zero, add_zero, inner_zero_left, LinearEquiv.coe_coe, hu] at hp
  have hc := interior_cauchy A hA hEA u (A.symm b)
  rw [LinearEquiv.apply_symm_apply, real_inner_comm b (A.symm b)] at hc
  have hCoercive : (1 - η) * Real.sqrt ⟪u, A u⟫_ℝ ^ 2 ≤
      Real.sqrt ⟪u, A u⟫_ℝ * Real.sqrt ⟪b, A.symm b⟫_ℝ := by
    rw [Real.sq_sqrt (hEA u)]
    linarith
  change Real.sqrt ⟪e, y⟫_ℝ ≤ η * Real.sqrt ⟪b, A.symm b⟫_ℝ / (1 - η)
  rw [← div_mul_eq_mul_div₀]
  exact projection_error hη hη₁ (Real.sqrt_nonneg _) he₀ hCoercive hCross

/-- Diameter and embedding distortion give the stretch of a common representative. -/
theorem common_representative_stretch
    {d scale side l normST normSG normGT rST rSG rGT : ℝ}
    (hd : 0 ≤ d) (hscale : 0 < scale)
    (hnSG : normSG ≤ Real.sqrt d * side) (hnGT : normGT ≤ Real.sqrt d * side)
    (hs : side ≤ 8 * l) (hl : l ≤ Real.sqrt d * normST)
    (hSG : scale * Real.sqrt rSG ≤ Real.sqrt 2 * normSG)
    (hGT : scale * Real.sqrt rGT ≤ Real.sqrt 2 * normGT)
    (hST : normST ≤ scale * (Real.sqrt 2 * Real.sqrt rST)) :
    Real.sqrt rSG + Real.sqrt rGT ≤ 32 * d * Real.sqrt rST := by
  have h₁ : normSG + normGT ≤ 2 * (Real.sqrt d * side) := by linarith
  have h₂ : side ≤ 8 * (Real.sqrt d * normST) := hs.trans (by linarith)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg d)
  have h₅ := mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg 2)
  have h₆ : Real.sqrt d * Real.sqrt d = d := by rw [← pow_two, Real.sq_sqrt hd]
  have h₇ : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := by rw [← pow_two, Real.sq_sqrt (by norm_num)]
  apply (mul_le_mul_iff_of_pos_left hscale).mp
  calc
    scale * (Real.sqrt rSG + Real.sqrt rGT) ≤ Real.sqrt 2 * (normSG + normGT) := by linarith
    _ ≤ Real.sqrt 2 * (2 * (Real.sqrt d * side)) := h₅
    _ ≤ Real.sqrt 2 * (16 * d * normST) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      calc
        2 * (Real.sqrt d * side) ≤ 2 * (Real.sqrt d * (8 * (Real.sqrt d * normST))) := by linarith
        _ = 16 * d * normST := by
          calc
            _ = 16 * (Real.sqrt d * Real.sqrt d) * normST := by ring
            _ = _ := by rw [h₆]
    _ ≤ Real.sqrt 2 * (16 * d * (scale * (Real.sqrt 2 * Real.sqrt rST))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left hST (by positivity)
    _ = scale * (32 * d * Real.sqrt rST) := by rw [show (32 : ℝ) = 16 * (Real.sqrt 2 * Real.sqrt 2) by rw [h₇]; norm_num]; ring

/-- The per-axis limit on separating shifts ensures that a deterministic scan finds
a shared bucket and hence a common representative. -/
theorem common_shift_of_axis_counts {I T V K : Type*} [DecidableEq T] [DecidableEq K]
    (axes : Finset I) (shifts : Finset T) (key : T → V → I → K) (s t : V)
    (width : ℝ) (gap : I → ℝ) (hWidth : 0 < width) (hShifts : shifts.Nonempty)
    (hDims : 8 * (axes.card : ℝ) ≤ shifts.card)
    (hDistance : ∑ i ∈ axes, gap i ≤ width / 4)
    (hAxis : ∀ i ∈ axes,
      ((shifts.filter fun j => key j s i ≠ key j t i).card : ℝ) ≤
        (shifts.card : ℝ) * gap i / width + 2) :
    ∃ j ∈ shifts, ∀ i ∈ axes, key j s i = key j t i := by
  classical
  let bad i := shifts.filter fun j => key j s i ≠ key j t i
  have hCounts : ((axes.biUnion bad).card : ℝ) ≤ ∑ i ∈ axes, ((bad i).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := axes) (t := bad))
  have hBound : ∑ i ∈ axes, ((bad i).card : ℝ) ≤
      (shifts.card : ℝ) / 4 + 2 * axes.card := by
    calc
      _ ≤ ∑ i ∈ axes, ((shifts.card : ℝ) / width * gap i + 2) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [div_mul_eq_mul_div₀] using hAxis i hi
      _ = (shifts.card : ℝ) / width * (∑ i ∈ axes, gap i) + 2 * axes.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm (2 : ℝ)]
      _ ≤ (shifts.card : ℝ) / width * (width / 4) + 2 * axes.card :=
        add_le_add (mul_le_mul_of_nonneg_left hDistance (by positivity)) le_rfl
      _ = _ := by
        have hn : width ≠ 0 := ne_of_gt hWidth
        field_simp
  have hpos : 0 < (shifts.card : ℝ) := by exact_mod_cast hShifts.card_pos
  have hlt : (axes.biUnion bad).card < shifts.card := by
    exact_mod_cast (show ((axes.biUnion bad).card : ℝ) < shifts.card by linarith)
  obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨j, hj, fun i hi => ?_⟩
  by_contra h
  exact hj' (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hj, h⟩⟩)

/-- Two cached projections give a single terminal demand with error measured in the
current resistance scale. -/
theorem two_reference_projection_error {E : Type*} [SeminormedAddCommGroup E]
    (p₁ p₂ approx₁ approx₂ : E) {η d h₁ h₂ r₁ r₂ rStar rActive : ℝ}
    (hη : 0 ≤ η) (hη₁ : η < 1) (hd : 0 ≤ d)
    (hDir₁ : h₁ ≤ r₁) (hDir₂ : h₂ ≤ r₂) (hActive : rStar ≤ rActive)
    (hStretch : Real.sqrt r₁ + Real.sqrt r₂ ≤ 32 * d * Real.sqrt rStar)
    (h₁' : ‖approx₁ - p₁‖ ≤ (η / (1 - η)) * Real.sqrt h₁)
    (h₂' : ‖approx₂ - p₂‖ ≤ (η / (1 - η)) * Real.sqrt h₂) :
    ‖(approx₁ + approx₂) - (p₁ + p₂)‖ ≤
      (32 * d * η / (1 - η)) * Real.sqrt rActive := by
  have hfac : 0 ≤ η / (1 - η) := div_nonneg hη (by linarith)
  calc
    _ = ‖(approx₁ - p₁) + (approx₂ - p₂)‖ := by congr 1; abel
    _ ≤ ‖approx₁ - p₁‖ + ‖approx₂ - p₂‖ := norm_add_le _ _
    _ ≤ (η / (1 - η)) * (Real.sqrt h₁ + Real.sqrt h₂) := by linarith only [h₁', h₂']
    _ ≤ (η / (1 - η)) * (Real.sqrt r₁ + Real.sqrt r₂) := by
      gcongr
    _ ≤ (η / (1 - η)) * (32 * d * Real.sqrt rStar) :=
      mul_le_mul_of_nonneg_left hStretch hfac
    _ ≤ (η / (1 - η)) * (32 * d * Real.sqrt rActive) := by
      gcongr
    _ = _ := by ring

/-- The approximate shorted term, terminal demand, terminal matrix and numerical solve
contribute additive relative errors to the same readout. -/
theorem grounded_readout_accuracy {E : Type*} [SeminormedAddCommGroup E]
    (p approx : E) {h hApprox terminalApprox output R θ δ : ℝ}
    (hR : 0 ≤ R) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hSplit : R = h + ‖p‖ ^ 2) (hDirichlet : 0 ≤ h)
    (hProjection : ‖approx - p‖ ≤ θ * Real.sqrt R)
    (hShorted : |hApprox - h| ≤ δ * R)
    (hTerminal : |terminalApprox - ‖approx‖ ^ 2| ≤ 4 * δ * R)
    (hNumerical : |output - (hApprox + terminalApprox)| ≤ δ * R) :
    |output - R| ≤ (3 * θ + 6 * δ) * R := by
  have hp : ‖p‖ ≤ Real.sqrt R := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hR]
    linarith
  have hh := terminal_norm_square p approx (Real.sqrt_nonneg R) hθ hθ₁ hp hProjection
  rw [Real.sq_sqrt hR] at hh
  rw [show output - R =
    ((output - (hApprox + terminalApprox)) + (hApprox - h)) +
      ((terminalApprox - ‖approx‖ ^ 2) + (‖approx‖ ^ 2 - ‖p‖ ^ 2)) by linarith]
  calc
    _ ≤ |(output - (hApprox + terminalApprox)) + (hApprox - h)| +
        |(terminalApprox - ‖approx‖ ^ 2) + (‖approx‖ ^ 2 - ‖p‖ ^ 2)| :=
      abs_add_le _ _
    _ ≤ (|output - (hApprox + terminalApprox)| + |hApprox - h|) +
        (|terminalApprox - ‖approx‖ ^ 2| + |‖approx‖ ^ 2 - ‖p‖ ^ 2|) :=
      add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ ≤ _ := by linarith only [hNumerical, hShorted, hTerminal, hh]

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
