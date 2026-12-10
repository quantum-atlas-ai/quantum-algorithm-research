module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.ClockCircuit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

The observed probability is measured on the emitted program, with the
ideal spectral calculation obtained from the same physical coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PhysicalDetector

open scoped BigOperators Classical
open Real PhaseEstimation InverseFourier LCUWalk

noncomputable section

abbrev Address (b : ℕ) (S : Type*) := Bits b × (Fin 8 × S)

/-- Pack the actual clock, selector and seed layout into its Hilbert space. -/
def pack {b : ℕ} {S : Type*} (f : ClockCircuit.State b S) :
    EuclideanSpace ℂ (Address b S) :=
  WithLp.toLp 2 (fun a => f a.1 a.2.1 a.2.2)

def event {S : Type*} (b : ℕ) (τ : ℝ) (a : Address b S) : Bool :=
  decide (publicEstimate (2^b) (outputIndex b a.1) < 3*τ/4)

/-- A complete set of right-mode phase coordinates on the prepared subspace.
    The Bessel bound is valid even on states outside that subspace. -/
structure ModeFrame {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
    (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ)
    (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (σ : I → ℝ) where
  coordinate : I → Bool → Joint (Seed V A) →ₗ[ℂ] ℂ
  prepared : ∀ i b, coordinate i b (zeroSeed (embedding α (uniform : V → ℂ))) =
    basis uniform i * (↑((1 : ℝ)/√2) : ℂ)
  phase : ∀ i b f, coordinate i b (walk perm x y α f) =
    phasor (if b then -singularTurn (σ i) else singularTurn (σ i)) * coordinate i b f
  bessel : ∀ f, (∑ i, ∑ b : Bool, Complex.normSq (coordinate i b f)) ≤
    ∑ j : Fin 8, ∑ s : Seed V A, Complex.normSq (f j s)

theorem evaluated_modes {b : ℕ} {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
    (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ)
    (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (σ : I → ℝ) (frame : ModeFrame perm x y α basis σ)
    (i : I) (s : Bool) (r : Bits b) :
    frame.coordinate i s (ClockCircuit.run perm x y α r) =
      FourierOutcome.modeOutput b basis σ (i,s,r) := by
  rw [ClockCircuit.projected_run perm x y α (frame.coordinate i s) _
    (frame.phase i s), frame.prepared, FourierOutcome.modeOutput, FourierOutcome.clockState_eq]
  ring

/-- Unit total mode mass and Bessel's inequality force each clock marginal
    to equal its true population mixture. No observed scalar is supplied. -/
theorem ideal_chance {b : ℕ} {V A I : Type*} [Fintype V] [Nonempty V] [Fintype A] [Fintype I]
    (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ) (τ : ℝ)
    (basis : (V → ℂ) ≃ₗ[ℂ] (I → ℂ)) (σ : I → ℝ) (frame : ModeFrame perm x y α basis σ)
    (hiso : ∀ f, coeffNorm (basis f) = coeffNorm f)
    (norm : ‖pack (ClockCircuit.run (b := b) perm x y α)‖ ≤ 1) :
    Synthesis.chance (event b τ) (pack (ClockCircuit.run (b := b) perm x y α)) =
      lowProbability (singularMass basis) (fun i =>
        acceptance τ (publicEstimate (2^b))
          (fun r => probability (2^b) (singularTurn (σ i)-(r.val : ℝ)/((2^b : ℕ) : ℝ)))) := by
  let f := ClockCircuit.run (b := b) perm x y α
  let m (r : Bits b) := ∑ i, ∑ s : Bool, Complex.normSq (FourierOutcome.modeOutput b basis σ (i,s,r))
  let p (r : Bits b) := ∑ j : Fin 8, ∑ s : Seed V A, Complex.normSq (f r j s)
  have le (r : Bits b) : m r ≤ p r := by
    have h := frame.bessel (f r)
    simpa only [f, evaluated_modes perm x y α basis σ frame, m, p] using h
  have mp : (∑ r, m r) = 1 := by
    have h := FourierOutcome.modeOutput_total b basis σ hiso
    rw [Fintype.sum_prod_type] at h
    simp_rw [Fintype.sum_prod_type] at h
    change (∑ r, ∑ i, ∑ s : Bool, Complex.normSq (FourierOutcome.modeOutput b basis σ (i,s,r))) = 1
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl (fun i _ => Finset.sum_comm)).trans h
  have pp : (∑ r, p r) ≤ 1 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) norm 2
    rw [EuclideanSpace.norm_sq_eq, one_pow, Fintype.sum_prod_type] at h
    simpa [p, f, pack, Fintype.sum_prod_type, Complex.normSq_eq_norm_sq] using h
  have equal (r : Bits b) : p r = m r := by
    have h := Finset.single_le_sum (f := fun a => p a-m a)
      (fun a _ => sub_nonneg.mpr (le a)) (Finset.mem_univ r)
    rw [Finset.sum_sub_distrib, mp] at h
    linarith only [h, pp, le r]
  rw [← FourierOutcome.modeOutput_chance b τ basis σ]
  have hphysical :
      Synthesis.chance (event b τ) (pack f) =
        ∑ r : Bits b, if publicEstimate (2^b) (outputIndex b r) < 3*τ/4 then p r else 0 := by
    rw [Synthesis.chance_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases h : publicEstimate (2^b) (outputIndex b r) < 3*τ/4
    · simp [event, h, pack, p]
    · simp [event, h]
  have hmodes :
      Synthesis.chance (FourierOutcome.accepts b τ)
        (WithLp.toLp 2 (FourierOutcome.modeOutput b basis σ)) =
        ∑ r : Bits b, if publicEstimate (2^b) (outputIndex b r) < 3*τ/4 then m r else 0 := by
    rw [Synthesis.chance_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    let term (i : I) (s : Bool) (r : Bits b) : ℝ :=
      if FourierOutcome.accepts b τ (i,s,r) then
        Complex.normSq (FourierOutcome.modeOutput b basis σ (i,s,r)) else 0
    change (∑ i, ∑ s : Bool, ∑ r, term i s r) = _
    calc
      _ = ∑ i, ∑ r, ∑ s : Bool, term i s r :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r, ∑ i, ∑ s : Bool, term i s r := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h : publicEstimate (2^b) (outputIndex b r) < 3*τ/4 <;>
          simp [term, FourierOutcome.accepts, h, m]
  change Synthesis.chance (event b τ) (pack f) = _
  rw [hphysical, hmodes]
  simp_rw [equal]

/-- Public, uniformly sized XOR subsequence of the actual controlled walk. -/
def rawTape (b : ℕ) : List DeviceXor.Gate :=
  (FourierOutcome.controls b).flatMap (fun _ => DeviceXor.forward ++ DeviceXor.backward)

theorem rawTape_queries (b : ℕ) :
    (rawTape b).count .xorForward + (rawTape b).count .xorInverse + 4 = 4*2^b := by
  have h (l : List ℕ) :
      let trace := l.flatMap (fun _ => DeviceXor.forward ++ DeviceXor.backward)
      trace.count .xorForward = 2*l.length ∧ trace.count .xorInverse = 2*l.length := by
    induction l with
    | nil => decide
    | cons i l ih =>
      obtain ⟨h₀,h₁⟩ := ih
      simp only [List.flatMap_cons, List.count_append, h₀, h₁, List.length_cons]
      simp [DeviceXor.forward, DeviceXor.backward]
      omega
  obtain ⟨h₀,h₁⟩ := h (FourierOutcome.controls b)
  unfold rawTape
  rw [h₀,h₁]
  have he := FourierOutcome.controls_length b
  omega

/-- A gate-word implementation of each named instruction on the same
    physical Hilbert space. Its correctness and norm bounds are checked
    against the amplitude interpreter. -/
structure Compiled {b : ℕ} {V A : Type*} [Fintype V] [Fintype A]
    (perm : Equiv.Perm (Seed V A)) (x y : ℝ) (α : ℂ) where
  implementation : ClockCircuit.Instruction → Synthesis.Block (E := EuclideanSpace ℂ
    (Address b (Seed V A)))
  correct : ∀ i ∈ ClockCircuit.program b, ∀ f,
    (implementation i).ideal (pack f) = pack (ClockCircuit.step perm x y α f i)
  logicalContract : ∀ i ∈ ClockCircuit.program b, ‖(implementation i).ideal‖ ≤ 1
  physicalContract : ∀ i ∈ ClockCircuit.program b, ∀ g ∈ (implementation i).word, ‖g‖ ≤ 1

def Compiled.blocks {b : ℕ} {V A : Type*} [Fintype V] [Fintype A]
    {perm : Equiv.Perm (Seed V A)} {x y : ℝ} {α : ℂ}
    (c : Compiled (b := b) perm x y α) :=
  (ClockCircuit.program b).map c.implementation

theorem Compiled.ideal_run {b : ℕ} {V A : Type*} [Fintype V] [Fintype A]
    {perm : Equiv.Perm (Seed V A)} {x y : ℝ} {α : ℂ}
    (c : Compiled (b := b) perm x y α) :
    Synthesis.run (c.blocks.map Synthesis.Block.ideal) (pack (ClockCircuit.start α)) =
      pack (ClockCircuit.run perm x y α) := by
  have h (p : List ClockCircuit.Instruction) (subset : ∀ i ∈ p, i ∈ ClockCircuit.program b)
      (f : ClockCircuit.State b (Seed V A)) :
      Synthesis.run (p.map (fun i => (c.implementation i).ideal)) (pack f) =
        pack (p.foldl (ClockCircuit.step perm x y α) f) := by
    induction p generalizing f with
    | nil => rfl
    | cons i rest ih =>
      change Synthesis.run (rest.map (fun j => (c.implementation j).ideal))
        ((c.implementation i).ideal (pack f)) =
        pack (rest.foldl (ClockCircuit.step perm x y α) (ClockCircuit.step perm x y α f i))
      rw [c.correct _ (subset _ (by simp)), ih (fun z hz => subset z (List.mem_cons_of_mem _ hz))]
  rw [Compiled.blocks, List.map_map, ClockCircuit.run]
  change Synthesis.run ((ClockCircuit.program b).map (fun i => (c.implementation i).ideal))
    (pack (ClockCircuit.start α)) = _
  exact h _ (fun _ hi => hi) _

/-- The observed value evaluates the gate words, then measures the public
    event on the physical output register. -/
def Compiled.observed {b : ℕ} {V A : Type*} [Fintype V] [Fintype A]
    {perm : Equiv.Perm (Seed V A)} {x y : ℝ} {α : ℂ}
    (c : Compiled (b := b) perm x y α) (τ : ℝ) : ℝ :=
  Synthesis.chance (event b τ)
    (Synthesis.run (c.blocks.flatMap Synthesis.Block.word) (pack (ClockCircuit.start α)))

theorem Compiled.observed_error {b : ℕ} {V A : Type*} [Fintype V] [Fintype A]
    {perm : Equiv.Perm (Seed V A)} {x y : ℝ} {α : ℂ}
    (c : Compiled (b := b) perm x y α) (τ : ℝ)
    (stateNorm : ‖(pack (ClockCircuit.start (b := b) (V := V) (A := A) α))‖ ≤ 1) :
    |c.observed τ-Synthesis.chance (event b τ) (pack (ClockCircuit.run (b := b) perm x y α))| ≤
      2*(c.blocks.map Synthesis.Block.error).sum := by
  have logical (a : Synthesis.Block (E := EuclideanSpace ℂ (Address b (Seed V A))))
      (ha : a ∈ c.blocks) : ‖a.ideal‖ ≤ 1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact c.logicalContract i hi
  have physical (a : Synthesis.Block (E := EuclideanSpace ℂ (Address b (Seed V A))))
      (ha : a ∈ c.blocks) : ∀ g ∈ a.word, ‖g‖ ≤ 1 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact c.physicalContract i hi
  simpa only [Compiled.observed, c.ideal_run] using
    Synthesis.observed_bound c.blocks (pack (ClockCircuit.start α)) (event b τ) stateNorm logical physical

/-- The selector, seed and clock preparation is a normalized state on the
    original layout. -/
theorem start_unit {b : ℕ} {V A : Type*}
    [Fintype V] [Nonempty V] [Fintype A] (α : ℂ)
    (hα : (Fintype.card (A × (Bool × Bool)) : ℝ)*Complex.normSq α = 1) :
    ‖pack (ClockCircuit.start (b := b) (V := V) (A := A) α)‖ = 1 := by
  have hzero (q : ℕ) : (∑ r : Bits q, Complex.normSq (FourierOutcome.zeroAmplitude q r)) = 1 := by
    induction q with
    | zero =>
      change (∑ r : Unit, Complex.normSq (FourierOutcome.zeroAmplitude 0 r)) = 1
      simp [FourierOutcome.zeroAmplitude]
    | succ q ih =>
      change (∑ r : Bool × Bits q, Complex.normSq (FourierOutcome.zeroAmplitude (q+1) r)) = 1
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [FourierOutcome.zeroAmplitude, ih]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, one_pow, Fintype.sum_prod_type]
  simp only [← Complex.normSq_eq_norm_sq]
  have hseed :
      (∑ r : Bits b, ∑ js : Fin 8 × Seed V A,
        Complex.normSq ((pack (ClockCircuit.start (b := b) (V := V) (A := A) α)).ofLp
          (r,js))) =
      ∑ r : Bits b, ∑ j : Fin 8, ∑ s : Seed V A,
        Complex.normSq (FourierOutcome.zeroAmplitude b r *
          (coordinate 0 j * embedding α (uniform : V → ℂ) s)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  rw [hseed]
  have hu : (∑ v : V, Complex.normSq (uniform v)) = 1 := uniform_unit
  simp only [map_mul, ← mul_assoc, ← Finset.mul_sum,
    embedding_isometry α hα (uniform : V → ℂ), hu, mul_one]
  have hsel : (∑ j : Fin 8, Complex.normSq (coordinate 0 j)) = 1 := by
    simp [coordinate, apply_ite Complex.normSq]
  simpa only [hsel, mul_one] using hzero b

/-- A small residual guard implies nonnegative weights in the same selected
    five-term LCU. -/
theorem near_selector (x y τ : ℝ) (ht : 0 < τ) (htop : τ ≤ 1/16)
    (near : ¬ rejectsPublicly ((x : ℂ)+(y : ℂ)*Complex.I) τ) :
    1/2 ≤ x ∧ |x|+|y| ≤ 3 := by
  have hx : 1/2 ≤ x := by
    have h := (not_or.mp near).1
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, not_lt] using h
  have hy := le_of_not_gt (not_or.mp near).2
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, mul_zero,
    mul_one, zero_add, add_zero, sub_zero, zero_sub] at hy
  have hs : τ^2 ≤ (1/16 : ℝ)^2 := pow_le_pow_left₀ ht.le htop 2
  have hxx : x ≤ 2 := by
    by_contra h
    have hp : (1 : ℝ) ≤ x-1 := by linarith
    have hbad : 1 ≤ (x-1)^2 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hp 2
    nlinarith only [hy, hs, hbad, sq_nonneg y]
  have hyy : |y| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow]
    nlinarith only [hy, hs, sq_nonneg (1-x)]
  exact ⟨hx, by rw [abs_of_nonneg (by linarith)]; linarith⟩

/-- Numerical and spectral certificates for the actual programmed device
    at the specified frequency. The public instruction and address shapes
    do not depend on the defect. -/
structure InstanceData {n L bits : ℕ} {I : Type*} [Fintype I]
    (x y : ℝ) (α : ℂ) (flip : MGGVertex n → MGGVertex n)
    (defect : MGGVertex n → MGGSlot × Fin L → Bool) where
  basis : (MGGVertex n → ℂ) ≃ₗ[ℂ] (I → ℂ)
  singular : I → ℝ
  normBasis : ∀ f, coeffNorm (basis f) = coeffNorm f
  energyBasis : ∀ f,
    whitenedSnapshotEnergy α ((x : ℂ)+(y : ℂ)*Complex.I)
      (fun a : MGGSlot × Fin L => lazySlot n a.1) defect flip f =
      ∑ i, singular i^2 * Complex.normSq (basis f i)
  singularRange : ∀ i, 0 ≤ singular i ∧ singular i ≤ 4
  frame : ModeFrame (margulisTransport n L defect) x y α basis singular
  compiled : Compiled (b := bits) (margulisTransport n L defect) x y α
  errorBudget : (compiled.blocks.map Synthesis.Block.error).sum ≤ 1/24

/-- Uniform certification of the entire promised class. In the near regime
    the observed decision is computed from the gate words. In the public
    rejection regime the answer is an immediate negative. -/
theorem full_promise_detector {n L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 3 ≤ n) (flip : MGGVertex n → MGGVertex n) (hflip : Function.Involutive flip)
    (α : ℂ) (x y τ : ℝ) (ht : 0 < τ) (htop : τ ≤ 1/16)
    (hα : (Fintype.card ((MGGSlot × Fin L) × (Bool × Bool)) : ℝ)*Complex.normSq α = 1)
    (instances : ∀ defect : MGGVertex n → MGGSlot × Fin L → Bool,
      InstanceData (bits := phaseBits τ ht) (I := I) x y α flip defect) :
    let b := phaseBits τ ht
    let z : ℂ := (x : ℂ)+(y : ℂ)*Complex.I
    let report := fun defect => if rejectsPublicly z τ then 0 else (instances defect).compiled.observed τ
    (rawTape b).count .xorForward + (rawTape b).count .xorInverse + 4 = 4*2^b ∧
    2*(tape b).length = b*(b+1) ∧
    τ*(2 : ℝ)^b < 2*(34*(32*π)) ∧
    ∀ defect : MGGVertex n → MGGSlot × Fin L → Bool,
      let e := whitenedSnapshotEnergy α z (fun a : MGGSlot × Fin L => lazySlot n a.1) defect flip
      ((∃ c, coeffNorm c = 1 ∧ e c ≤ τ^2) → 2/3 ≤ report defect) ∧
      ((∀ c, coeffNorm c = 1 → (2*τ)^2 ≤ e c) → 2/3 ≤ 1-report defect) ∧
      (¬ rejectsPublicly z τ → ∀ f s,
        lcu (margulisTransport n L defect) x y (zeroSeed (embedding α f)) 0 s =
          residual α z (fun a : MGGSlot × Fin L => lazySlot n a.1) defect f s/4) := by
  dsimp only
  refine ⟨rawTape_queries _, tape_length _, phaseBits_upper τ ht htop, fun defect => ?_⟩
  let d := instances defect
  let b := phaseBits τ ht
  let z : ℂ := (x : ℂ)+(y : ℂ)*Complex.I
  let M := 2^b
  let obs := d.compiled.observed τ
  have hV : Nonempty (MGGVertex n) := ⟨⟨⟨0,by omega⟩,⟨0,by omega⟩⟩⟩
  let _ : Nonempty (MGGVertex n) := hV
  classical
  by_cases hguard : rejectsPublicly z τ
  · simp only [z] at hguard
    rw [ite_eq_left hguard]
    refine ⟨?_, by norm_num, fun h => (h hguard).elim⟩
    rintro ⟨f,hf,hel⟩
    rw [whitenedSnapshotEnergy_eq _ _ _ _ _ hflip] at hel
    exact ((outside_near_no_low hn α z τ ht htop defect f hf hα hguard).not_ge hel).elim
  · simp only [z] at hguard
    rw [ite_eq_right hguard]
    have stateNorm := (start_unit (b := b) (V := MGGVertex n)
      (A := MGGSlot × Fin L) α hα).le
    have logical a (ha : a ∈ d.compiled.blocks) : ‖a.ideal‖ ≤ 1 := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact d.compiled.logicalContract i hi
    have hnrm : ‖pack (ClockCircuit.run (b := b) (margulisTransport n L defect) x y α)‖ ≤ 1 := by
      rw [← d.compiled.ideal_run]
      exact (Synthesis.run_norm _ (fun g hg => by
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
        exact logical _ ha) _).trans stateNorm
    have err := d.compiled.observed_error τ stateNorm
    rw [ideal_chance _ _ _ _ τ d.basis d.singular d.frame d.normBasis hnrm] at err
    have hobs : |obs - lowProbability (singularMass d.basis) (fun i =>
      acceptance τ (publicEstimate M)
        (fun r => probability M (singularTurn (d.singular i)-(r.val : ℝ)/(M : ℝ))))| ≤ 1/12 := by
      exact err.trans (by linarith [d.errorBudget])
    obtain ⟨hx,hweights⟩ := near_selector x y τ ht htop hguard
    obtain ⟨yes,no,_,_,_⟩ := margulis_frequency_detector hn defect flip hflip α x y τ
      hx ht htop d.basis (singularMass d.basis) d.singular obs hα d.normBasis d.energyBasis
      (singularMass_unit d.basis d.normBasis) (singularMass_total d.basis d.normBasis)
      (singularMass_centered d.basis d.normBasis) d.singularRange hobs
    refine ⟨yes,no,fun _ f s => ?_⟩
    rw [projection_lcu]
    exact ProjectedLCU.margulis_compressed_residual x y hweights defect α f s

end

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.PhysicalDetector
