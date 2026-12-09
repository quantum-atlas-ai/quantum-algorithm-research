import QuantumAlgorithmResearch.GibbsParentHamiltonian.UnitaryMomentRule
import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicClockSymbol
import QuantumAlgorithmResearch.GibbsParentHamiltonian.HarmonicClockDilation
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-! Sharp cardinality from a truncated isometric realization of the thermal moments. -/

noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Extract distinct circle nodes, including strict positivity and an explicit dimension bound. -/
theorem finiteIsometry_distinct_circle_rule (U : E →ₗᵢ[ℂ] E) (v : E) (hv : ‖v‖ = 1) :
    ∃ s ≤ Module.finrank ℂ E, ∃ (z : Fin s → Circle) (q : Fin s → ℝ),
      Function.Injective z ∧ (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
      ∀ k : ℕ, inner ℂ v ((U.toLinearMap ^ k) v) = ∑ i, (q i : ℂ) * (z i : ℂ)^k := by
  classical
  obtain ⟨S, w, θ, hpos, hmass, hm⟩ := UnitaryMomentRule.spectral_moments U v hv
  let a := fun i => Circle.exp (θ i)
  let A := S.image a
  let Q := fun b => ∑ i ∈ S with a i = b, w i
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
  have he (f : Circle → ℂ) :
      ∑ i : Fin A.card, f (e i) = ∑ b ∈ A, f b :=
    (e.sum_comp (fun b : A => f b)).trans (Finset.sum_coe_sort A f)
  refine ⟨A.card, Finset.card_image_le.trans (by simpa using S.card_le_univ),
    fun i => (e i : Circle), fun i => Q (e i), Subtype.val_injective.comp e.injective, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp (e i).property
    exact Finset.sum_pos (fun l hl => hpos l (Finset.mem_filter.mp hl).1)
      ⟨j, Finset.mem_filter.mpr ⟨hj, hji⟩⟩
  · calc
      ∑ i : Fin A.card, Q (e i) = ∑ b ∈ A, Q b := (e.sum_comp (fun b : A => Q b)).trans
        (Finset.sum_coe_sort A Q)
      _ = ∑ i ∈ S, w i := Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem a) w
      _ = 1 := hmass
  · intro k
    rw [hm, he (fun b => (Q b : ℂ) * (b : ℂ)^k)]
    symm
    apply Finset.sum_image'
    intro i _
    dsimp only [Q]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j hj => by
      rw [← (Finset.mem_filter.mp hj).2]
      rfl)

/-- A realization of the first m thermal moments in dimension at most m+1
forces its positive rule to have exactly m+1 distinct circle phases. -/
theorem harmonicClock_sharp_rule_of_dilation {β ω : ℝ} (hb : 0 < β) (hw : ω ≠ 0)
    (m : ℕ) (hd : Module.finrank ℂ E ≤ m+1) (U : E →ₗᵢ[ℂ] E) (v : E) (hv : ‖v‖ = 1)
    (hm : ∀ k : ℕ, k ≤ m → inner ℂ v ((U.toLinearMap ^ k) v) =
       ∫ t, (Circle.exp (ω*t) : ℂ)^k ∂physicalConvolvedTimeLaw β) :
    ∃ (z : Fin (m+1) → Circle) (q : Fin (m+1) → ℝ),
      Function.Injective z ∧ (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
      ∀ k : ℕ, k ≤ m → (∫ t, (Circle.exp (ω*t) : ℂ)^k ∂physicalConvolvedTimeLaw β) =
        ∑ i, (q i : ℂ) * (z i : ℂ)^k := by
  obtain ⟨s, hs, z, q, hz, hq, hmass, hpow⟩ := finiteIsometry_distinct_circle_rule U v hv
  have h : ∀ k : ℕ, k ≤ m → (∫ t, (Circle.exp (ω*t) : ℂ)^k ∂physicalConvolvedTimeLaw β) =
      ∑ i, (q i : ℂ) * (z i : ℂ)^k := fun k hk => (hm k hk).symm.trans (hpow k)
  obtain rfl := le_antisymm (hs.trans hd) (harmonicClock_card_lower_bound hb hw m s z q h)
  exact ⟨z,q,hz,hq,hmass,h⟩


/-- Rescaling a canonical principal argument gives physical time, with no extra β
in the node: the integrated, dimensionless frequency is βω. -/
theorem physicalHarmonicClock_exact_times {β ω : ℝ} (hb : 0 < β) (hw : ω ≠ 0) (m : ℕ) :
    ∃ (q t : Fin (m+1) → ℝ),
      (∀ i, 0 < q i) ∧ (∑ i, q i) = 1 ∧
      Function.Injective (fun i => Circle.exp (ω*t i)) ∧
      (∀ i, -Real.pi < ω*t i ∧ ω*t i ≤ Real.pi) ∧
      ∀ k : ℤ, k.natAbs ≤ m →
        finiteClockMoment q t ((k : ℝ)*ω) = (fullClockSymbol β ((k : ℝ)*ω) : ℂ) := by
  letI := physicalConvolvedTimeLaw_probability hb
  obtain ⟨hd, U, v, hv, hm⟩ := physicalHarmonicClock_moment_dilation hb (β*ω) m
  obtain ⟨z, q, hinj, hq, hmass, hphase⟩ :=
    harmonicClock_sharp_rule_of_dilation hb (mul_ne_zero hb.ne' hw) m hd U v hv hm
  let t := fun i => Complex.arg (z i) / ω
  have harg (i) : ω*t i = Complex.arg (z i) := by dsimp [t]; field_simp
  have hz (i) : Circle.exp (ω*t i) = z i := by rw [harg, Circle.exp_arg]
  have ph (a t' : ℝ) (k : ℕ) :
      (Circle.exp (a*t') : ℂ)^k = Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ((k:ℝ)*a) t' := by
    change (Complex.exp ((a*t':ℝ)*Complex.I))^k = _
    rw [← Complex.exp_nat_mul]
    unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase
    congr 1
    push_cast
    ring
  have hnat (k : ℕ) (hk : k ≤ m) :
      finiteClockMoment q t ((k:ℝ)*ω) = (fullClockSymbol β ((k:ℝ)*ω) : ℂ) := by
    calc
      finiteClockMoment q t ((k:ℝ)*ω) = ∑ i, (q i : ℂ) * (z i : ℂ)^k := by
        simp only [finiteClockMoment, ← ph, hz]
      _ = (∫ u, (Circle.exp ((β*ω)*u) : ℂ)^k ∂physicalConvolvedTimeLaw β) :=
        (hphase k hk).symm
      _ = _ := by
        simp only [ph, show (k:ℝ)*(β*ω) = β*((k:ℝ)*ω) by ring]
        exact integral_bohrPhase_physicalConvolvedTimeLaw hb _
  refine ⟨q,t,hq,hmass,?_,fun i => by rw [harg]; exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩,?_⟩
  · intro i j hij
    exact hinj (by simpa only [hz] using hij)
  · intro k hk
    cases k with
    | ofNat n => simpa using hnat n (by simpa using hk)
    | negSucc n =>
      have hk' : n+1 ≤ m := hk
      have hn : ((Int.negSucc n : ℤ) : ℝ)*ω = -((n+1:ℕ)*ω) := by push_cast; ring
      rw [hn]
      have hneg (d : ℝ) : finiteClockMoment q t (-d) = conj (finiteClockMoment q t d) := by
        simp only [finiteClockMoment, Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase, map_sum, map_mul, Complex.conj_ofReal,
          ← Complex.exp_conj, Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]
      rw [hneg, hnat (n+1) hk', Complex.conj_ofReal]
      simp only [fullClockSymbol, neg_sq, mul_neg, neg_div, Real.cosh_neg]

#print axioms physicalHarmonicClock_exact_times

end QuantumAlgorithmResearch.GibbsParentHamiltonian
