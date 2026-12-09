module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!

# Batched lookup blocks, second-moment bound and Richardson error accounting

* `sweep` is the prefix-propagation scan of a sorted batch: the unique table entry
  of an address sits right before its block of same-address requests, so the carried
  prefix value handed to every request of the block is the table word of that address,
  and the carried word survives requests to other addresses (duplicate reads).
* `sum_mul_sq_le_sq_mul_sq` is Cauchy–Schwarz for finite sums and
  `second_moment_le` turns it into `∑ i (Av)_i² ≤ D ‖v‖²` from column bounds
  `∑ i A_ij² ≤ 1`.
* `richardson_error_le` accumulates a per-step perturbation `3η` under the
  contraction `1 - c₀²` into `(1 - c₀²)^k e₀ + 3η / c₀²`.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

open Finset

namespace ExplicitQLS

/-- State of the prefix scan: the most recent table entry seen so far. -/
abbrev ScanState := Option (Nat × Bool)

/-- Prefix-propagation sweep over a sorted batch.  A table entry `(k, true)` installs
the word `T k`; a request `(k, false)` receives the installed word when its address
matches and `false` otherwise (unused slots read as zero). -/
def sweep (T : ℕ → Bool) : List (Nat × Bool) → ScanState → List Bool
  | [], _ => []
  | (k, true) :: es, _ => sweep T es (some (k, T k))
  | (k, false) :: es, some (k', v) => (if k = k' then v else false) :: sweep T es (some (k', v))
  | (_, false) :: es, none => false :: sweep T es none

/-- A table entry followed by its block of same-address requests hands every request
of the block the table word of that address. -/
theorem sweep_two_requests (T : ℕ → Bool) (k : ℕ) :
    sweep T [(k, true), (k, false), (k, false)] none = [T k, T k] := by
  simp [sweep]

/-- A request to an address without a table entry reads zero, and the installed word
is still available to a later repeated request to the same address. -/
theorem sweep_uninstalled (T : ℕ → Bool) :
    sweep T [(1, true), (1, false), (2, false), (1, false)] none = [T 1, false, T 1] := by
  simp [sweep]

/-- A run of requests at an installed address reads the same bit for every request. -/
theorem sweep_repeated (T : ℕ → Bool) (k n : ℕ) (tail : List (ℕ × Bool)) :
    sweep T (List.replicate n (k, false) ++ tail) (some (k, T k)) =
      List.replicate n (T k) ++ sweep T tail (some (k, T k)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, sweep, ih]

/-- Propagation reads all sorted groups, including arbitrary request multiplicities. -/
theorem sweep_blocks (T : ℕ → Bool) (blocks : List (ℕ × ℕ)) (state : ScanState) :
    sweep T (blocks.flatMap fun (k, n) => (k, true) :: List.replicate n (k, false)) state =
      blocks.flatMap (fun (k, n) => List.replicate n (T k)) := by
  induction blocks generalizing state with
  | nil => simp [sweep]
  | cons head tail ih =>
    rcases head with ⟨k, n⟩
    simp [sweep, sweep_repeated, ih]

/-- Coordinatewise reversible XOR with a batch of table bits. -/
def xorLookup {ι : Type*} (T : ℕ → Bool) (address : ι → ℕ) (target : ι → Bool) : ι → Bool :=
  fun i => Bool.xor (target i) (T (address i))

/-- Reapplying the batch XOR restores every target, including duplicate addresses. -/
theorem xorLookup_involutive {ι : Type*} (T : ℕ → Bool) (address : ι → ℕ)
    (target : ι → Bool) : xorLookup T address (xorLookup T address target) = target := by
  funext i
  unfold xorLookup
  cases target i <;> cases T (address i) <;> rfl

/-- Cauchy–Schwarz for the finite row and bin sums. -/
theorem sum_mul_sq_le_sq_mul_sq {ι : Type*} (s : Finset ι) (a v : ι → ℝ) :
    (∑ i ∈ s, a i * v i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ s, v i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s a v

/-- If every column of `A` has squared norm at most one, the second moment of the
image of `v` is at most `D ‖v‖²` where `D` is the number of columns. -/
theorem second_moment_le {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (v : κ → ℝ)
    (hcol : ∀ j, ∑ i, A i j ^ 2 ≤ 1) :
    ∑ i, (∑ j, A i j * v j) ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ j, v j ^ 2 := by
  have hnonneg : 0 ≤ ∑ j, v j ^ 2 := sum_nonneg fun j _ => sq_nonneg (v j)
  have hcolsum : (∑ i, ∑ j, A i j ^ 2) ≤ (Fintype.card κ : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, A i j ^ 2 ≤ ∑ j, (1 : ℝ) := Finset.sum_le_sum fun j _ => hcol j
      _ = Fintype.card κ := by simp
  calc ∑ i, (∑ j, A i j * v j) ^ 2
      ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, v j ^ 2) :=
        Finset.sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) v
    _ = (∑ i, ∑ j, A i j ^ 2) * (∑ j, v j ^ 2) := by simp only [Finset.sum_mul]
    _ ≤ (Fintype.card κ : ℝ) * (∑ j, v j ^ 2) := mul_le_mul_of_nonneg_right hcolsum hnonneg

/-- The distance to zero of a phase-estimation outcome, expressed as an angle. -/
noncomputable def foldedAngle {M : ℕ} (y : Fin M) : ℝ :=
  (Real.pi / M) * ((min y.val (M - y.val) : ℕ) : ℝ)

/-- Fold the count and move down one grid cell with saturation at zero. -/
noncomputable def lowerAngle {M : ℕ} (y : Fin M) : ℝ :=
  (Real.pi / M) * ((min y.val (M - y.val) - 1 : ℕ) : ℝ)

/-- The decoded count is the folded angle minus one step, clamped at zero. -/
theorem lowerAngle_eq_max {M : ℕ} (y : Fin M) :
    lowerAngle y = max 0 (foldedAngle y - Real.pi / M) := by
  have hδ : 0 ≤ Real.pi / (M : ℝ) := by positivity
  let n := min y.val (M - y.val)
  change (Real.pi / (M : ℝ)) * ((n - 1 : ℕ) : ℝ) =
    max 0 ((Real.pi / (M : ℝ)) * (n : ℝ) - Real.pi / (M : ℝ))
  by_cases hn : 1 ≤ n
  · rw [Nat.cast_sub hn, Nat.cast_one, mul_sub, mul_one, max_eq_right]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact sub_nonneg.mpr (by simpa using mul_le_mul_of_nonneg_left hn' hδ)
  · have hn0 : n = 0 := by omega
    simp [hn0, max_eq_left (neg_nonpos.mpr hδ)]

/-- A folded readout within a grid cell produces a lower angle within two cells. -/
theorem good_phase_angle {M : ℕ} (y : Fin M) {θ : ℝ} (hθ : 0 ≤ θ)
    (hgood : |foldedAngle y - θ| ≤ Real.pi / M) :
    0 ≤ lowerAngle y ∧ lowerAngle y ≤ θ ∧ θ - lowerAngle y ≤ 2 * (Real.pi / M) := by
  rcases abs_le.mp hgood with ⟨hlo, hhi⟩
  rw [lowerAngle_eq_max]
  have hmax := le_max_right (0 : ℝ) (foldedAngle y - Real.pi / M)
  exact ⟨le_max_left _ _, max_le hθ (by linarith), by linarith⟩

/-- In a good phase window the actual decoded success estimate is one-sided and
its error is at most four pi times the true amplitude divided by the grid length. -/
theorem good_phase_probability {M : ℕ} (y : Fin M) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθπ : θ ≤ Real.pi / 2) (hgood : |foldedAngle y - θ| ≤ Real.pi / M) :
    0 ≤ Real.sin θ ^ 2 - Real.sin (lowerAngle y) ^ 2 ∧
      Real.sin θ ^ 2 - Real.sin (lowerAngle y) ^ 2 ≤
        4 * Real.pi * Real.sqrt (Real.sin θ ^ 2) / M := by
  obtain ⟨ha0, haθ, hgap⟩ := good_phase_angle y hθ0 hgood
  have hs0 : 0 ≤ Real.sin (lowerAngle y) :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
  have hs : Real.sin (lowerAngle y) ≤ Real.sin θ :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθπ haθ
  have hsθ := hs0.trans hs
  have hsin : Real.sin θ - Real.sin (lowerAngle y) ≤ 2 * (Real.pi / M) := by
    have hlip := Real.abs_sin_sub_sin_le θ (lowerAngle y)
    rw [abs_of_nonneg (sub_nonneg.mpr hs), abs_of_nonneg (sub_nonneg.mpr haθ)] at hlip
    exact hlip.trans hgap
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ hs0 hs 2), ?_⟩
  rw [Real.sqrt_sq hsθ]
  calc
    _ = (Real.sin θ - Real.sin (lowerAngle y)) * (Real.sin θ + Real.sin (lowerAngle y)) :=
      by ring
    _ ≤ (2 * (Real.pi / M)) * (2 * Real.sin θ) :=
      mul_le_mul hsin (by linarith) (by linarith) (by positivity)
    _ = _ := by ring

/-- Combining good windows across all bins gives the squared row estimate used in the
matrix-vector error bound. Each bin contributes its second moment only once. -/
theorem binned_phase_error_sq {κ : Type*} [Fintype κ] {M : ℕ}
    (y : κ → Fin M) (θ edge sign moment : κ → ℝ) (hθ0 : ∀ j, 0 ≤ θ j)
    (hθπ : ∀ j, θ j ≤ Real.pi / 2) (hedge : ∀ j, 0 ≤ edge j)
    (hsign : ∀ j, sign j ^ 2 ≤ 1)
    (hgood : ∀ j, |foldedAngle (y j) - θ j| ≤ Real.pi / M)
    (hbin : ∀ j, edge j ^ 2 * Real.sin (θ j) ^ 2 ≤ 2 * moment j) :
    (∑ j, sign j * (edge j * (Real.sin (θ j) ^ 2 - Real.sin (lowerAngle (y j)) ^ 2))) ^ 2 ≤
      (4 * Real.pi / (M : ℝ)) ^ 2 * ((Fintype.card κ : ℝ) * (2 * ∑ j, moment j)) := by
  let scale := 4 * Real.pi / (M : ℝ)
  let error := fun j => edge j * (Real.sin (θ j) ^ 2 - Real.sin (lowerAngle (y j)) ^ 2)
  have hsignSum : (∑ j, sign j ^ 2) ≤ (Fintype.card κ : ℝ) := by
    calc
      _ ≤ ∑ _ : κ, (1 : ℝ) := Finset.sum_le_sum fun j _ => hsign j
      _ = _ := by simp
  have hcell (j : κ) : error j ^ 2 ≤ scale ^ 2 * (2 * moment j) := by
    obtain ⟨hlo, hhi⟩ := good_phase_probability (y j) (hθ0 j) (hθπ j) (hgood j)
    have hscaled : error j ≤ scale * (edge j * Real.sqrt (Real.sin (θ j) ^ 2)) := by
      calc
        _ ≤ edge j * (4 * Real.pi * Real.sqrt (Real.sin (θ j) ^ 2) / M) :=
          mul_le_mul_of_nonneg_left hhi (hedge j)
        _ = _ := by dsimp [scale]; ring
    calc
      _ ≤ (scale * (edge j * Real.sqrt (Real.sin (θ j) ^ 2))) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (hedge j) hlo) hscaled 2
      _ = scale ^ 2 * (edge j ^ 2 * Real.sin (θ j) ^ 2) :=
        by rw [mul_pow, mul_pow, Real.sq_sqrt (sq_nonneg _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbin j) (sq_nonneg _)
  have herrorSum : (∑ j, error j ^ 2) ≤ scale ^ 2 * (2 * ∑ j, moment j) := by
    calc
      _ ≤ ∑ j, scale ^ 2 * (2 * moment j) := Finset.sum_le_sum fun j _ => hcell j
      _ = _ := by simp only [Finset.mul_sum]
  calc
    _ ≤ (∑ j, sign j ^ 2) * ∑ j, error j ^ 2 :=
      sum_mul_sq_le_sq_mul_sq Finset.univ sign error
    _ ≤ (Fintype.card κ : ℝ) * (scale ^ 2 * (2 * ∑ j, moment j)) :=
      mul_le_mul hsignSum herrorSum (Finset.sum_nonneg fun j _ => sq_nonneg (error j))
        (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The slot estimator's aggregate second moment follows from the column norm bound. -/
theorem slot_second_moment_le {ι κ : Type*} [Fintype ι] [Fintype κ] (D : ℕ)
    (A : ι → κ → ℝ) (v : κ → ℝ) (hcol : ∀ j, ∑ i, A i j ^ 2 ≤ 1) :
    (D : ℝ) * (∑ i, ∑ j, (A i j * v j) ^ 2) ≤ (D : ℝ) * ∑ j, v j ^ 2 := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg D)
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  simp_rw [mul_pow, ← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg (v j))).trans_eq (one_mul _)

/-- Richardson contraction with contraction factor `1 - c` (for `c = c₀²`) and
per-step perturbation at most `3η`: the error after `k` steps is at most
`(1 - c)^k e₀ + 3η / c`, on any finite prefix of accurate iterations. -/
theorem richardson_error_le {c η : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hη : 0 ≤ η)
    (e : ℕ → ℝ) (k : ℕ) (hstep : ∀ j < k, e (j + 1) ≤ (1 - c) * e j + 3 * η) :
    e k ≤ (1 - c) ^ k * e 0 + 3 * η / c := by
  have hρ : 0 ≤ 1 - c := by linarith
  have hcc : c / c = 1 := div_self (ne_of_gt hc)
  have hfrac : (1 - c) / c + 1 = 1 / c := by
    rw [sub_div, hcc]; ring
  have hC : 0 ≤ 3 * η / c := div_nonneg (by linarith) hc.le
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_add_of_nonneg_right hC
  | succ n ih =>
    have hprev := ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)
    calc e (n + 1) ≤ (1 - c) * e n + 3 * η := hstep n (Nat.lt_succ_self n)
      _ ≤ (1 - c) * ((1 - c) ^ n * e 0 + 3 * η / c) + 3 * η :=
        add_le_add (mul_le_mul_of_nonneg_left hprev hρ) (le_refl _)
      _ = (1 - c) ^ (n + 1) * e 0 + 3 * η * ((1 - c) / c + 1) := by
        rw [pow_succ]; ring
      _ = (1 - c) ^ (n + 1) * e 0 + 3 * η * (1 / c) := by rw [hfrac]
      _ = (1 - c) ^ (n + 1) * e 0 + 3 * η / c := by ring

/-- The actual iterate using the two time-indexed approximate multiplication routines. -/
def richardsonIterate {E : Type*} [AddGroup E] (rhs : E) (applyA applyAdj : ℕ → E → E) :
    ℕ → E
  | 0 => 0
  | k + 1 =>
    let x := richardsonIterate rhs applyA applyAdj k
    x + applyAdj k (rhs - applyA k x)

/-- The absolute trajectory bound for the same two approximate multiplications
at each step, on the prefix on which their error budgets hold. -/
theorem richardsonPath_error {E : Type*} [NormedAddCommGroup E]
    (act adj : E →+ E) (rhs rhsApprox target : E) (hsolution : act target = rhs)
    (hadj : ∀ v, ‖adj v‖ ≤ ‖v‖)
    (applyA applyAdj : ℕ → E → E) (rounds : ℕ) {c η : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hη0 : 0 ≤ η) (hrhsApprox : ‖rhsApprox - rhs‖ ≤ η)
    (hcontract : ∀ v, ‖v - adj (act v)‖ ≤ (1 - c) * ‖v‖)
    (hA : ∀ k < rounds,
      let x := richardsonIterate rhsApprox applyA applyAdj k
      ‖applyA k x - act x‖ ≤ η)
    (hAdj : ∀ k < rounds,
      let r := rhsApprox - applyA k (richardsonIterate rhsApprox applyA applyAdj k)
      ‖applyAdj k r - adj r‖ ≤ η) :
    ‖richardsonIterate rhsApprox applyA applyAdj rounds - target‖ ≤
      (1 - c) ^ rounds * ‖target‖ + 3 * η / c := by
  let x := richardsonIterate rhsApprox applyA applyAdj
  have hstep (k : ℕ) (hk : k < rounds) :
      ‖x (k + 1) - target‖ ≤ (1 - c) * ‖x k - target‖ + 3 * η := by
    let r := rhsApprox - applyA k (x k)
    let defect := (rhsApprox - rhs) - (applyA k (x k) - act (x k))
    have hdefect : ‖defect‖ ≤ η + η :=
      (norm_sub_le _ _).trans (add_le_add hrhsApprox (hA k hk))
    have hsplit : x (k + 1) - target =
        ((x k - target) - adj (act (x k - target))) + adj defect +
          (applyAdj k r - adj r) := by
      change x k + applyAdj k r - target = _
      dsimp [defect, r]
      simp only [map_sub, hsolution]
      abel
    rw [hsplit]
    calc
      _ ≤ ‖(x k - target) - adj (act (x k - target))‖ + ‖adj defect‖ +
          ‖applyAdj k r - adj r‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (1 - c) * ‖x k - target‖ + (η + η) + η :=
        add_le_add (add_le_add (hcontract _) ((hadj _).trans hdefect)) (hAdj k hk)
      _ = _ := by ring
  simpa [x, richardsonIterate] using
    richardson_error_le hc hc1 hη0 (fun k => ‖x k - target‖) rounds hstep

/-- The exact normal-equations contraction and the two actual multiplication errors
give the advertised relative error for the iterate from zero, on the good history. -/
theorem richardson_relative_error {E : Type*} [NormedAddCommGroup E]
    (act adj : E →+ E) (rhs rhsApprox target : E) (hsolution : act target = rhs)
    (hact : ∀ v, ‖act v‖ ≤ ‖v‖) (hadj : ∀ v, ‖adj v‖ ≤ ‖v‖)
    (applyA applyAdj : ℕ → E → E) (rounds : ℕ) {c₀ ε η : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hη0 : 0 ≤ η)
    (hη : η ≤ ε * c₀ ^ 2 / 16) (hrhs : ‖rhs‖ = 1) (hrhsApprox : ‖rhsApprox - rhs‖ ≤ η)
    (hcontract : ∀ v, ‖v - adj (act v)‖ ≤ (1 - c₀ ^ 2) * ‖v‖)
    (htarget : ‖target‖ ≤ 1 / c₀) (hrounds : (1 - c₀ ^ 2) ^ rounds / c₀ ≤ ε / 4)
    (hA : ∀ k < rounds,
      let x := richardsonIterate rhsApprox applyA applyAdj k
      ‖applyA k x - act x‖ ≤ η)
    (hAdj : ∀ k < rounds,
      let r := rhsApprox - applyA k (richardsonIterate rhsApprox applyA applyAdj k)
      ‖applyAdj k r - adj r‖ ≤ η) :
    ‖richardsonIterate rhsApprox applyA applyAdj rounds - target‖ ≤ ε * ‖target‖ := by
  have hc : 0 < c₀ ^ 2 := pow_pos hc₀ _
  have hc1 : c₀ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hc₀.le hc₁ 2
  let x := richardsonIterate rhsApprox applyA applyAdj
  have hbound := richardsonPath_error act adj rhs rhsApprox target hsolution hadj applyA applyAdj
    rounds hc hc1 hη0 hrhsApprox hcontract hA hAdj
  have htail : 3 * η / c₀ ^ 2 ≤ 3 * ε / 16 := by
    apply (div_le_iff₀ hc).2
    linarith
  have hnorm : 1 ≤ ‖target‖ := by
    simpa [hsolution, hrhs] using hact target
  have hε : 0 ≤ ε := by
    by_contra! hneg
    have := mul_neg_of_neg_of_pos hneg hc
    linarith
  calc
    ‖x rounds - target‖ ≤ (1 - c₀ ^ 2) ^ rounds * ‖target‖ + 3 * η / c₀ ^ 2 :=
      hbound
    _ ≤ (1 - c₀ ^ 2) ^ rounds * (1 / c₀) + 3 * ε / 16 :=
      add_le_add (mul_le_mul_of_nonneg_left htarget (pow_nonneg (sub_nonneg.mpr hc1) _)) htail
    _ ≤ ε := by rw [mul_one_div]; linarith
    _ ≤ ε * ‖target‖ := by simpa using mul_le_mul_of_nonneg_left hnorm hε

end ExplicitQLS
