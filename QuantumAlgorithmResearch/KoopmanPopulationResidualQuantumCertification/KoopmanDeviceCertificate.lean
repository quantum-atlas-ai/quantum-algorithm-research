module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!

Finite uniform transport and the projected phase-test contract for the paid device.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device
open scoped BigOperators
open Real

noncomputable section

/-- A vertex, public slot and assignment, exposure bit, and sign bit. -/
abbrev Seed (V A : Type*) := V × (A × (Bool × Bool))

/-- The public sign represented by a Boolean register. -/
def sign (b : Bool) : ℂ := if b then -1 else 1

/-- A sign and its inverse coincide on every seed. -/
theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

/-- The device moves the vertex by a public slot permutation and changes only the exposed sign. -/
def transport {V A : Type*} (slot : A → Equiv.Perm V)
    (defect : V → A → Bool) : Equiv.Perm (Seed V A) where
  toFun s :=
    (slot s.2.1 s.1, s.2.1, s.2.2.1,
      s.2.2.2 ^^ (s.2.2.1 && defect s.1 s.2.1))
  invFun s :=
    ((slot s.2.1).symm s.1, s.2.1, s.2.2.1,
      s.2.2.2 ^^ (s.2.2.1 && defect ((slot s.2.1).symm s.1) s.2.1))
  left_inv s := by
    rcases s with ⟨u,a,b,σ⟩
    change (_, a, b, (σ ^^ (b && defect u a)) ^^
      (b && defect ((slot a).symm (slot a u)) a)) = _
    rw [Equiv.symm_apply_apply]
    cases σ <;> cases b <;> cases defect u a <;> rfl
  right_inv s := by
    rcases s with ⟨u,a,b,σ⟩
    change (slot a ((slot a).symm u), a, b,
      (σ ^^ (b && defect ((slot a).symm u) a)) ^^
        (b && defect ((slot a).symm u) a)) = _
    rw [Equiv.apply_symm_apply]
    cases σ <;> cases b <;> cases defect ((slot a).symm u) a <;> rfl

/-- The finite uniform population is exactly stationary for the original signed device. -/
theorem population_stationary {V A : Type*} [Fintype V] [Fintype A]
    (slot : A → Equiv.Perm V) (defect : V → A → Bool) (f : Seed V A → ℂ) :
    (∑ s, f (transport slot defect s)) = ∑ s, f s :=
  Equiv.sum_comp (transport slot defect) f

/-- The two-entry dictionary filter prior to whitening. -/
def dict {V : Type*} (flip : V → V) (c : V → ℂ) (v : V) : ℂ :=
  (3 * c v + c (flip v)) / 2

/-- The public inverse filter attached to the same dictionary flip. -/
def whiten {V : Type*} (flip : V → V) (c : V → ℂ) (v : V) : ℂ :=
  (3 * c v - c (flip v)) / 4

/-- The public pre-whitening cancels the original dictionary exactly. -/
theorem dict_whiten {V : Type*} (flip : V → V) (hflip : Function.Involutive flip)
    (c : V → ℂ) (v : V) : dict flip (whiten flip c) v = c v := by
  simp only [dict, whiten, hflip v]
  ring

/-- A normalized dictionary amplitude at the original uniform seed. -/
def embedding {V A : Type*} (α : ℂ) (c : V → ℂ) (s : Seed V A) : ℂ :=
  α * sign s.2.2.2 * c s.1

/-- The charged residual is the difference of transported and source dictionary amplitudes. -/
def residual {V A : Type*} (α z : ℂ) (slot : A → Equiv.Perm V)
    (defect : V → A → Bool) (c : V → ℂ) (s : Seed V A) : ℂ :=
  embedding α c (transport slot defect s) - z * embedding α c s

/-- The squared norm of a whitened seed column sums to the original coefficient norm. -/
theorem embedding_isometry {V A : Type*} [Fintype V] [Fintype A]
    (α : ℂ) (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1)
    (c : V → ℂ) :
    (∑ s : Seed V A, Complex.normSq (embedding α c s)) = ∑ v, Complex.normSq (c v) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hs (b : Bool) : Complex.normSq (sign b) = 1 := by
    cases b <;> simp [sign]
  simp only [embedding, map_mul, hs, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, hα, one_mul]

/-- The projected select/unselect block has a cancellation pair and three signal terms.
    The two cancelling coefficients split the surplus after the other three weights. -/
def signalBlock (x y : ℝ) (pulled source : ℂ) : ℂ :=
  pulled/4 - (x : ℂ)*source/4 - (y : ℂ)*Complex.I*source/4 +
    (((3-|x|-|y|)/8 : ℝ) : ℂ)*source - (((3-|x|-|y|)/8 : ℝ) : ℂ)*source

/-- On the true input domain the normalized signal block is the original complex population residual. -/
theorem signalBlock_residual {V A : Type*} (x y : ℝ) (α : ℂ)
    (slot : A → Equiv.Perm V) (defect : V → A → Bool)
    (c : V → ℂ) (s : Seed V A) :
    signalBlock x y (embedding α c (transport slot defect s)) (embedding α c s) =
      residual α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect c s / 4 := by
  unfold signalBlock residual
  ring

/-- The keep branch of the lazy graph bounds the public-direction mass of a low witness. -/
theorem public_direction {x distance dir energy τ : ℝ}
    (ht : 0 < τ) (htop : τ ≤ 1/16) (hx : 1/2 ≤ x)
    (hd : 0 ≤ distance) (hdir : 0 ≤ 1-dir)
    (keep : distance/2 + x*(1-dir)/20 ≤ energy) (low : energy ≤ τ^2) :
    27/32 ≤ dir := by
  have h := mul_le_mul_of_nonneg_right hx hdir
  have htau := mul_le_mul htop htop ht.le (by norm_num : (0 : ℝ) ≤ 1/16)
  nlinarith only [keep, low, h, htau, hd]

/-- The two reflections on a true singular plane are the rotation through twice its arcsine angle. -/
theorem reflected_plane (θ a b : ℝ) :
    let first := (-a,b)
    let second := (-(cos θ^2-sin θ^2)*first.1 + (2*sin θ*cos θ)*first.2,
      (2*sin θ*cos θ)*first.1 + (cos θ^2-sin θ^2)*first.2)
    second = (cos (2*θ)*a + sin (2*θ)*b, cos (2*θ)*b - sin (2*θ)*a) := by
  dsimp
  rw [cos_two_mul', sin_two_mul]
  congr 1 <;> ring

/-- The projected singular phase uses exactly the normalization four. -/
def phase (σ : ℝ) : ℝ := 2 * arcsin (σ / 4)

/-- A low singular direction is accepted and a high singular direction rejected
    by the same threshold after the certified phase estimation error. -/
theorem phase_gap (τ σ output : ℝ) (ht : 0 < τ) (hτ : τ ≤ 1/16)
    (hs : 0 ≤ σ) (hσ : σ ≤ 4) (herr : |output - phase σ| ≤ τ/16) :
    (σ ≤ τ → output < 3*τ/4) ∧ (2*τ ≤ σ → 3*τ/4 ≤ output) := by
  have e := abs_le.mp herr
  constructor
  · intro low
    let t := 9*τ/32
    have h0 : 0 ≤ t := by dsimp [t]; positivity
    have h1 : t ≤ 1 := by dsimp [t]; linarith
    have h2 : t ≤ π/2 := by linarith [two_le_pi]
    have h3 := sin_ge_sub_cube h0
    have h4 : t^3 ≤ t^2 := by nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h1)]
    have h5 : t^2 ≤ t/16 := by
      have ht' : t ≤ 1/16 := by dsimp [t]; linarith
      nlinarith only [mul_le_mul_of_nonneg_right ht' h0]
    have h6 : σ/4 ≤ sin t := by dsimp [t] at *; linarith only [low, h3, h4, h5, ht]
    have ha := arcsin_le_arcsin h6
    rw [arcsin_sin (by linarith [pi_pos]) h2] at ha
    unfold phase at e
    dsimp [t] at ha
    linarith only [e.2, ha, ht]
  · intro high
    have ha : 0 ≤ arcsin (σ/4) := by
      rw [← arcsin_zero]
      exact arcsin_le_arcsin (by positivity)
    have hl := sin_le ha
    rw [sin_arcsin (by linarith) (by linarith)] at hl
    unfold phase at e
    linarith only [e.1, hl, high, ht]

/-- The observed low-decision probability is the mixture over true input singular directions. -/
def lowProbability {I : Type*} [Fintype I] (mass accept : I → ℝ) : ℝ :=
  ∑ i, mass i * accept i

/-- The phase estimation power schedule executes exactly one less than its grid size. -/
def reflectionSchedule : ℕ → ℕ
  | 0 => 0
  | b+1 => reflectionSchedule b + 2^b

/-- Controlled powers are charged by their expanded number of reflections. -/
theorem reflectionSchedule_exact (b : ℕ) : reflectionSchedule b + 1 = 2^b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [reflectionSchedule, pow_succ]; omega

/-- A reflection uses the forward residual signal block and its inverse; the
    per-block integer price accounts for the controlled device implementation. -/
def deviceCalls (b perBlock : ℕ) : ℕ := reflectionSchedule b * (2*perBlock)

/-- For an actual true-input mode profile, the projected phase test preserves
    the low and high promises after implementation error and charges every
    call in the controlled power schedule. -/
theorem projected_device_certificate {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
    (slot : A → Equiv.Perm V) (defect : V → A → Bool)
    (α : ℂ) (x y distance τ : ℝ) (b perBlock : ℕ)
    (mode : I → V → ℂ) (mass accept σ : I → ℝ) (observed : ℝ)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1)
    (ht : 0 < τ) (htop : τ ≤ 1/16) (hx : 1/2 ≤ x) (hd : 0 ≤ distance)
    (hm : ∀ i, 0 ≤ mass i ∧ mass i ≤ 1)
    (hsum : ∑ i, mass i = 1) (ha : ∀ i, 0 ≤ accept i ∧ accept i ≤ 1)
    (hkeep : ∀ i, distance/2 + x*(1-mass i)/20 ≤
      ∑ s : Seed V A, Complex.normSq
        (residual α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect (mode i) s))
    (hmode : ∀ i, (∑ s : Seed V A, Complex.normSq
        (residual α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect (mode i) s)) = (σ i)^2)
    (hphaseLow : ∀ i, σ i ≤ τ → 31/32 ≤ accept i)
    (hphaseHigh : ∀ i, 2*τ ≤ σ i → accept i ≤ 1/32)
    (hs : ∀ i, 0 ≤ σ i)
    (hobs : |observed - lowProbability mass accept| ≤ 1/12) :
    (∀ c : V → ℂ, (∑ s : Seed V A, Complex.normSq (embedding α c s)) =
      ∑ v, Complex.normSq (c v)) ∧
    ((∃ i, σ i ≤ τ) → 2/3 ≤ observed) ∧
    ((∀ i, 2*τ ≤ σ i) → 2/3 ≤ 1 - observed) ∧
    deviceCalls b perBlock + 2*perBlock = 2^b * (2*perBlock) := by
  refine ⟨embedding_isometry α hα, ?_, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    have hk := hkeep i
    rw [hmode i] at hk
    have hmass := public_direction ht htop hx hd (sub_nonneg.mpr (hm i).2)
      hk (pow_le_pow_left₀ (hs i) hi _)
    have hsingle : mass i * accept i ≤ lowProbability mass accept :=
      Finset.single_le_sum (f := fun i => mass i * accept i)
        (fun j _ => mul_nonneg (hm j).1 (ha j).1) (Finset.mem_univ _)
    have hprod := mul_le_mul hmass (hphaseLow i hi) (by norm_num) (hm i).1
    linarith only [hsingle, hprod, (abs_le.mp hobs).1]
  · intro high
    have htotal : lowProbability mass accept ≤ 1/32 := by
      unfold lowProbability
      calc
        _ ≤ ∑ i, mass i * (1/32) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hphaseHigh i (high i)) (hm i).1
        _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
    linarith only [htotal, (abs_le.mp hobs).2]
  · rw [deviceCalls, ← reflectionSchedule_exact b, Nat.add_mul, Nat.one_mul]

/-- The accepted mass is measured by applying the same threshold to the
    whole finite phase-estimation distribution. -/
def acceptance {O : Type*} [Fintype O] (τ : ℝ) (estimate prob : O → ℝ) : ℝ :=
  ∑ o ∈ Finset.univ.filter (fun o => estimate o < 3*τ/4), prob o

/-- The phase-tail certificate implies both branch acceptance bounds for the
    threshold actually applied to the measured estimates. -/
theorem acceptance_of_phase_tail {O : Type*} [Fintype O] (τ σ : ℝ)
    (estimate prob : O → ℝ) (ht : 0 < τ) (hτ : τ ≤ 1/16)
    (hs : 0 ≤ σ) (hσ : σ ≤ 4) (hp : ∀ o, 0 ≤ prob o)
    (htotal : ∑ o, prob o = 1)
    (hbad : (∑ o ∈ Finset.univ.filter (fun o => ¬ |estimate o - phase σ| ≤ τ/16), prob o) ≤
      1/32) :
    (0 ≤ acceptance τ estimate prob ∧ acceptance τ estimate prob ≤ 1) ∧
    (σ ≤ τ → 31/32 ≤ acceptance τ estimate prob) ∧
    (2*τ ≤ σ → acceptance τ estimate prob ≤ 1/32) := by
  classical
  let good := Finset.univ.filter (fun o => |estimate o - phase σ| ≤ τ/16)
  let bad := Finset.univ.filter (fun o => ¬ |estimate o - phase σ| ≤ τ/16)
  let pass := Finset.univ.filter (fun o => estimate o < 3*τ/4)
  change (0 ≤ ∑ o ∈ pass, prob o ∧ ∑ o ∈ pass, prob o ≤ 1) ∧
    (σ ≤ τ → 31/32 ≤ ∑ o ∈ pass, prob o) ∧
    (2*τ ≤ σ → ∑ o ∈ pass, prob o ≤ 1/32)
  refine ⟨⟨Finset.sum_nonneg fun o _ => hp o, ?_⟩, ?_, ?_⟩
  · rw [← htotal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun o _ _ => hp o)
  · intro low
    have hsplit : (∑ o ∈ good, prob o) + ∑ o ∈ bad, prob o = 1 := by
      dsimp [good, bad]
      rw [Finset.sum_filter_add_sum_filter_not, htotal]
    have hs' : good ⊆ pass := by
      intro o ho
      rw [Finset.mem_filter] at ho ⊢
      exact ⟨ho.1, (phase_gap τ σ (estimate o) ht hτ hs hσ ho.2).1 low⟩
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hs' (fun o _ _ => hp o)
    linarith only [hsplit, hbad, hh]
  · intro high
    have hs' : pass ⊆ bad := by
      intro o ho
      rw [Finset.mem_filter] at ho ⊢
      exact ⟨ho.1, fun g => (not_lt_of_ge ((phase_gap τ σ (estimate o) ht hτ hs hσ g).2 high)) ho.2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs' (fun o _ _ => hp o)).trans hbad

/-- The paid detector uses only true-domain modes and the certified phase
    output distribution. The same original transport defines the population
    residual, the signal block, and the quantities in the promise. -/
theorem population_device_end_to_end {V A I O : Type*}
    [Fintype V] [Fintype A] [Fintype I] [Fintype O]
    (slot : A → Equiv.Perm V) (defect : V → A → Bool)
    (α : ℂ) (x y distance τ : ℝ) (b perBlock : ℕ)
    (mode : I → V → ℂ) (mass σ : I → ℝ)
    (estimate prob : I → O → ℝ) (observed : ℝ)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ) * Complex.normSq α = 1)
    (ht : 0 < τ) (htop : τ ≤ 1/16) (hx : 1/2 ≤ x) (hd : 0 ≤ distance)
    (hm : ∀ i, 0 ≤ mass i ∧ mass i ≤ 1) (hsum : ∑ i, mass i = 1)
    (hkeep : ∀ i, distance/2 + x*(1-mass i)/20 ≤
      ∑ s : Seed V A, Complex.normSq
        (residual α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect (mode i) s))
    (hmode : ∀ i, (∑ s : Seed V A, Complex.normSq
        (residual α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect (mode i) s)) = (σ i)^2)
    (hs : ∀ i, 0 ≤ σ i ∧ σ i ≤ 4)
    (hp : ∀ i o, 0 ≤ prob i o) (htotal : ∀ i, ∑ o, prob i o = 1)
    (hbad : ∀ i, (∑ o ∈ Finset.univ.filter
        (fun o => ¬ |estimate i o - phase (σ i)| ≤ τ/16), prob i o) ≤ 1/32)
    (hobs : |observed - lowProbability mass (fun i => acceptance τ (estimate i) (prob i))| ≤ 1/12) :
    (∀ f : Seed V A → ℂ, (∑ s, f (transport slot defect s)) = ∑ s, f s) ∧
    (∀ c : V → ℂ, (∑ s : Seed V A, Complex.normSq (embedding α c s)) =
      ∑ v, Complex.normSq (c v)) ∧
    (∀ (c : V → ℂ) (s : Seed V A),
      signalBlock x y (embedding α c (transport slot defect s)) (embedding α c s) =
        residual α ((x : ℂ) + (y : ℂ)*Complex.I) slot defect c s / 4) ∧
    ((∃ i, σ i ≤ τ) → 2/3 ≤ observed) ∧
    ((∀ i, 2*τ ≤ σ i) → 2/3 ≤ 1 - observed) ∧
    deviceCalls b perBlock + 2*perBlock = 2^b * (2*perBlock) := by
  have h i := acceptance_of_phase_tail τ (σ i) (estimate i) (prob i) ht htop
    (hs i).1 (hs i).2 (hp i) (htotal i) (hbad i)
  obtain ⟨iso, low, high, cost⟩ :=
    projected_device_certificate slot defect α x y distance τ b perBlock mode mass
      (fun i => acceptance τ (estimate i) (prob i)) σ observed hα ht htop hx hd hm hsum
      (fun i => (h i).1) hkeep hmode (fun i => (h i).2.1) (fun i => (h i).2.2)
      (fun i => (hs i).1) hobs
  exact ⟨population_stationary slot defect, iso, signalBlock_residual x y α slot defect, low, high, cost⟩

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device
