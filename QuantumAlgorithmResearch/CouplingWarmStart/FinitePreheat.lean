import QuantumAlgorithmResearch.CouplingWarmStart.DyadicCoin
import Qatlib.Concepts.MixedInstrument.Contraction.ChannelHelpers
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw


/-! The actual finite selector and fresh dyadic coin drive the original
classical forward update. Their joint seed is not assumed to have the desired law. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- After the early-stopped selector, request fresh coin bits and retain both
incurred ledgers. This is sequential sampling, not reuse of a marginally fair block. -/
noncomputable def hcFiniteSeedRun (n : ℕ) (hn : 0 < n) (a d h : ℕ) :
    CostedLaw (Fin n × Bool) :=
  Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind (hcSelectorRun n hn h) (fun v =>
    (hcDyadicCoinRun a d h).map (fun z => ((v,z.1),z.2)))

noncomputable def hcFiniteSeedWeight (n : ℕ) (hn : 0 < n) (a d h : ℕ)
    (s : Fin n × Bool) : ℝ := hcSelectorProbability n hn h s.1 * hcDyadicCoinMass a d h s.2

/-- The product is proved from the same sequential fresh-bit execution. -/
theorem hcFiniteSeedRun_mass (n : ℕ) (hn : 0 < n) (a d h : ℕ) (s : Fin n × Bool) :
    (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (hcFiniteSeedRun n hn a d h) (fun z => z.1=s)).toReal =
      hcFiniteSeedWeight n hn a d h s := by
  classical
  rw [hcFiniteSeedRun, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.bind, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_bind_general]
  have he (x : Fin n × ℕ) :
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.charge x.2
        ((hcDyadicCoinRun a d h).map fun z => ((x.1,z.1),z.2))) (fun z => z.1=s) =
      Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event (hcDyadicCoinRun a d h) (fun z => z.1=s.2) *
        (if x.1=s.1 then 1 else 0) := by
    rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_charge_general, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_map]
    by_cases hx : x.1=s.1
    · simp only [hx, ↓reduceIte, mul_one]
      apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_congr
      intro z
      exact Prod.ext_iff.trans (by simp)
    · rw [if_neg hx, mul_zero]
      apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_zero
      intro z hz
      exact hx (congrArg Prod.fst hz)
  rw [Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_congr he, Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.expectation_const_mul, ENNReal.toReal_mul]
  dsimp [hcFiniteSeedWeight, hcDyadicCoinMass, hcSelectorProbability, Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.event]
  ring

/-- The same joint execution pays selector bits plus exactly h coin bits.
No host-time or address-generation assertion is hidden in this ledger. -/
theorem hcFiniteSeedRun_bit_bound (n : ℕ) (hn : 0 < n) (a d h : ℕ) :
    Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.BoundedBy (hcFiniteSeedRun n hn a d h) (h*Nat.clog 2 n+h) := by
  apply Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw.BoundedBy.bind (hcSelectorRun_bit_bound n hn h)
  intro v z hz
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact (hcDyadicCoinRun_cost a d h x hx).le

private theorem coin_nonneg (a d h : ℕ) (b : Bool) : 0 ≤ hcDyadicCoinMass a d h b :=
  ENNReal.toReal_nonneg

private theorem coin_sum (a d h : ℕ) (hd : 0 < d) (ha : a ≤ d) :
    ∑ b : Bool, hcDyadicCoinMass a d h b=1 := by
  simp only [Fintype.sum_bool, hcDyadicCoinMass_formula a d h hd ha,
    Bool.false_eq_true, ↓reduceIte]
  ring

theorem hcFiniteSeedWeight_nonneg (n : ℕ) (hn : 0 < n) (a d h : ℕ) (s : Fin n × Bool) :
    0 ≤ hcFiniteSeedWeight n hn a d h s :=
  mul_nonneg (hcSelectorProbability_nonneg n hn h s.1) (coin_nonneg a d h s.2)

theorem hcFiniteSeedWeight_sum (n : ℕ) (hn : 0 < n) (a d h : ℕ)
    (hd : 0 < d) (ha : a ≤ d) : ∑ s : Fin n × Bool, hcFiniteSeedWeight n hn a d h s=1 := by
  simp only [hcFiniteSeedWeight, Fintype.sum_prod_type, ← Finset.mul_sum, coin_sum a d h hd ha,
    mul_one, hcSelectorProbability_sum]

/-- The actual classical transition, in the original legal configuration
coordinates. This representation supplies no executable rank/unrank oracle. -/
noncomputable def hcFiniteMarginal {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (hn : 0 < n) (a d h : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  grandMarginal (hcFiniteSeedWeight n hn a d h) (hcEncodedUpdate G e)

theorem hcFiniteMarginal_stochastic {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (hn : 0 < n) (a d h : ℕ) (hd : 0 < d) (ha : a ≤ d) :
    hcFiniteMarginal G e hn a d h ∈ Matrix.colStochastic ℝ (Fin N) :=
  grandMarginal_column_stochastic _ _ (hcFiniteSeedWeight_nonneg n hn a d h)
    (hcFiniteSeedWeight_sum n hn a d h hd ha)

private theorem pushforward_abs {R : Type} [Fintype R] {N : ℕ}
    (w z : R → ℝ) (F : R → Fin N → Fin N) (x : Fin N) :
    ∑ y : Fin N, |grandMarginal w F y x-grandMarginal z F y x| ≤
      ∑ s : R, |w s-z s| := by
  classical
  have hr (y : Fin N) : |grandMarginal w F y x-grandMarginal z F y x| ≤
      ∑ s : R, if y=F s x then |w s-z s| else 0 := by
    have he : grandMarginal w F y x-grandMarginal z F y x =
        ∑ s : R, if y=F s x then w s-z s else 0 := by
      simp only [grandMarginal, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> simp
    rw [he]
    convert Finset.abs_sum_le_sum_abs (fun s : R => if y=F s x then w s-z s else 0) Finset.univ using 1
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  calc
    _ ≤ ∑ y : Fin N, ∑ s : R, if y=F s x then |w s-z s| else 0 :=
      Finset.sum_le_sum (fun y _ => hr y)
    _ = _ := by rw [Finset.sum_comm]; simp

/-- Independent seed errors add with no factor of two in total variation. -/
theorem hcFiniteSeedWeight_error (n : ℕ) (hn : 0 < n) (a d h : ℕ)
    (hd : 0 < d) (ha : a ≤ d) :
    (∑ s : Fin n × Bool,
      |hcFiniteSeedWeight n hn a d h s-hcSeedProbability ((a : ℝ)/d) s|)/2 ≤ 2/(2^h : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hs := hcSelectorProbability_error n hn h
  have hc := hcDyadicCoinMass_error a d h hd ha
  have hr (v : Fin n) (b : Bool) :
      |hcFiniteSeedWeight n hn a d h (v,b)-hcSeedProbability ((a : ℝ)/d) (v,b)| ≤
      |hcSelectorProbability n hn h v-1/(n : ℝ)| *hcDyadicCoinMass a d h b +
        (1/(n : ℝ))*|hcDyadicCoinMass a d h b-(if b then (a : ℝ)/d else 1-(a : ℝ)/d)| := by
    have he : hcFiniteSeedWeight n hn a d h (v,b)-hcSeedProbability ((a : ℝ)/d) (v,b) =
        (hcSelectorProbability n hn h v-1/(n : ℝ))*hcDyadicCoinMass a d h b +
          (1/(n : ℝ))*(hcDyadicCoinMass a d h b-(if b then (a : ℝ)/d else 1-(a : ℝ)/d)) := by
      dsimp [hcFiniteSeedWeight, hcSeedProbability]
      ring
    rw [he]
    calc
      _ ≤ _ := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_of_nonneg (coin_nonneg a d h b), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 1/(n : ℝ))]
  have hb := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) =>
    Finset.sum_le_sum (fun b (_ : b ∈ (Finset.univ : Finset Bool)) => hr v b))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, coin_sum a d h hd ha,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb
  rw [← mul_assoc, one_div_mul_cancel hnR, one_mul] at hb
  rw [Fintype.sum_prod_type]
  unfold Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV at hs
  calc
    _ ≤ (∑ v : Fin n, |hcSelectorProbability n hn h v-1/(n : ℝ)|)/2 +
        (∑ b : Bool, |hcDyadicCoinMass a d h b-(if b then (a : ℝ)/d else 1-(a : ℝ)/d)|)/2 := by
      linarith only [hb]
    _ ≤ 1/(2^h : ℝ)+1/(2^h : ℝ) := add_le_add hs hc
    _ = _ := by ring

/-- Actual finite preheat updates compare with the same original source. -/
theorem hcFiniteMarginal_error {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin N ≃ HCConfig G) (hn : 0 < n) (a d h : ℕ) (hd : 0 < d) (ha : a ≤ d) (x : Fin N) :
    Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV (fun y => hcFiniteMarginal G e hn a d h y x)
      (fun y => hcMarginal G e ((a : ℝ)/d) y x) ≤ 2/(2^h : ℝ) := by
  have hp := pushforward_abs (hcFiniteSeedWeight n hn a d h)
    (hcSeedProbability ((a : ℝ)/d)) (hcEncodedUpdate G e) x
  have hs := hcFiniteSeedWeight_error n hn a d h hd ha
  unfold Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.classicalTV hcFiniteMarginal hcMarginal
  calc
    _ ≤ (∑ s : Fin n × Bool,
        |hcFiniteSeedWeight n hn a d h s-hcSeedProbability ((a : ℝ)/d) s|)/2 := by
      linarith only [hp]
    _ ≤ _ := hs

/-- Actual finite preheat followed by basis loading; the mathematical coding
e is used only to state the n-bit density, not as a free executable table. -/
noncomputable def hcFinitePreparedDensity {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (hn : 0 < n) (a d h r : ℕ) :
    Matrix (Reg n) (Reg n) ℂ :=
  hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun (fun _ => hcFiniteMarginal G e hn a d h)
    (classicalPointMass (e.symm (hcEmpty G))) r))

theorem hcFinitePreparedDensity_density {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (hn : 0 < n) (a d h r : ℕ)
    (hd : 0 < d) (ha : a ≤ d) :
    (hcFinitePreparedDensity G e hn a d h r).PosSemidef ∧
      Matrix.trace (hcFinitePreparedDensity G e hn a d h r)=1 := by
  have hp := classicalPointMass_probability (e.symm (hcEmpty G))
  have hμ := classicalRun_probability _ (fun _ => hcFiniteMarginal_stochastic G e hn a d h hd ha)
    _ hp.1 hp.2 r
  have hD := Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal_density _ hμ.1 hμ.2
  constructor
  · exact hD.1.mul_mul_conjTranspose_same (hcCodeJ G e)
  · rw [hcFinitePreparedDensity, hcEmbed_trace]
    exact hD.2

/-- The loading discrepancy is now generated by the actual finite updates,
not supplied as a certificate against ideal classical preheat. -/
theorem hcFinitePreparedDensity_error {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Fin N ≃ HCConfig G) (hn : 0 < n) (a d h r : ℕ)
    (hd : 0 < d) (ha : a ≤ d) :
    Matrix.traceNorm (hcFinitePreparedDensity G e hn a d h r-
      hcEmbed G e (Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal (classicalRun (fun _ => hcMarginal G e ((a : ℝ)/d))
        (classicalPointMass (e.symm (hcEmpty G))) r)))/2 ≤ (r : ℝ)*(2/(2^h : ℝ)) := by
  have hp := classicalPointMass_probability (e.symm (hcEmpty G))
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have haR : (a : ℝ)/d ≤ 1 := (div_le_one hdR).mpr (by exact_mod_cast ha)
  have hP : hcMarginal G e ((a : ℝ)/d) ∈ Matrix.colStochastic ℝ (Fin N) :=
    grandMarginal_column_stochastic _ _ (hcSeedProbability_nonneg _ (by positivity) haR)
      (hcSeedProbability_sum _ hn)
  have hb := classicalRun_error _ hP (fun _ => hcFiniteMarginal G e hn a d h)
    (fun _ => hcFiniteMarginal_stochastic G e hn a d h hd ha) _ hp.1 hp.2
    (2/(2^h : ℝ)) r (fun _ _ x => hcFiniteMarginal_error G e hn a d h hd ha x)
  rw [← classicalRun_constant_eq_power] at hb
  rw [hcFinitePreparedDensity, hcEmbed_halfTrace, Qatlib.Concepts.MixedInstrument.Contraction.WarmStartErrorTransport.loadedDiagonal_halfTrace]
  exact hb

end QuantumAlgorithmResearch.CouplingWarmStart
