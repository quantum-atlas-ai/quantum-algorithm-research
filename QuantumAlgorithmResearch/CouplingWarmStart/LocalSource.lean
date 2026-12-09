import Qatlib.Concepts.ChannelTheory.Stinespring.ChannelHelpers
/-!
# The local physical SWAP is the prescribed stationary-ratio source lift

Frozen auxiliary contract `SW-LOCAL-SOURCE`:

```
theorem localSourceKraus_eq_localSwapKraus
    {F B : Type} [DecidableEq F] [DecidableEq B]
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ)
    (hp : 0 < p) (hp1 : p < 1)
    (hwF : ∀ z, 0 < wF z) (hwB : ∀ z, 0 < wB z) (e : Fin 2) :
    localSourceKraus p wF wB e = localSwapKraus (localEnvironment p) e
```

Here the actual classical map resets a free local bit to `e` and fixes every
blocked configuration. The positive weights are
`π(free(z,a)) = wF z * p_a`, `π(blocked z) = wB z`, with
`p_0 = 1-p`, `p_1 = p`. Source Kraus rows are original inputs `s`; their unique
possible nonzero column is `localClassicalUpdate e s`, with coefficient
`sqrt(p_e) * sqrt(π_s) / sqrt(π_t)`. This is the stationary-weighted *adjoint*
source convention, not the forward classical matrix.

The pointwise equality additionally needs no finiteness instances; the channel
consumer retains finite `F` and `B`. The public equality has no mass-normalization
or equality-certificate premise. Mass normalization is proved separately. The actual source map is then proved
equal to the physically implemented map of `LocalSwap`, including all coherent
inputs. No normalizing partition function or probability-table oracle is used.
Global graph addressing and finite-register relabeling are separate consumers.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators

/-- The two classical heat-bath probabilities. -/
def localBitProbability (p : ℝ) (a : Fin 2) : ℝ :=
  if a = 0 then 1-p else p

theorem localBitProbability_pos (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (a : Fin 2) :
    0 < localBitProbability p a := by
  unfold localBitProbability
  split_ifs
  · linarith
  · exact hp

theorem localBitProbability_sum (p : ℝ) : (∑ a : Fin 2, localBitProbability p a) = 1 := by
  norm_num [localBitProbability, Fin.sum_univ_two]

theorem localEnvironment_eq_sqrt_probability (p : ℝ) (a : Fin 2) :
    Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p a = (Real.sqrt (localBitProbability p a) : ℂ) := by
  unfold Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment localBitProbability
  split_ifs <;> rfl

variable {F B : Type} [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B]

/-- The same shared-coin classical update whose adjoint lift is implemented. -/
def localClassicalUpdate (e : Fin 2) : Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B → Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B
  | Sum.inl (z,_) => Sum.inl (z,e)
  | Sum.inr z => Sum.inr z

/-- Unnormalized weights are allowed at this stage; the source ratios do not
use their common normalization. -/
def localStationaryWeight (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) : Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B → ℝ
  | Sum.inl (z,a) => wF z * localBitProbability p a
  | Sum.inr z => wB z

omit [Fintype F] [Fintype B] [DecidableEq F] [DecidableEq B] in
/-- Strict local positivity supplies every denominator in the source formula. -/
theorem localStationaryWeight_pos (p : ℝ) (wF : F → ℝ) (wB : B → ℝ)
    (hp : 0 < p) (hp1 : p < 1)
    (hwF : ∀ z, 0 < wF z) (hwB : ∀ z, 0 < wB z) (s : Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) :
    0 < localStationaryWeight p wF wB s := by
  rcases s with ⟨z,a⟩ | z
  · exact mul_pos (hwF z) (localBitProbability_pos p hp hp1 a)
  · exact hwB z

omit [DecidableEq F] [DecidableEq B] in
/-- The exact mass is the sum of the context weights; normalization is not
silently assumed in the Kraus calculation. -/
theorem localStationaryWeight_mass (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) :
    (∑ s : Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B, localStationaryWeight p wF wB s) =
      (∑ z, wF z) + ∑ z, wB z := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, localStationaryWeight]
  simp_rw [← Finset.mul_sum, localBitProbability_sum, mul_one]

omit [DecidableEq F] [DecidableEq B] in
/-- A normalized choice of context weights is a normalized classical law. -/
theorem localStationaryWeight_normalized (p : ℝ) (wF : F → ℝ) (wB : B → ℝ)
    (hmass : (∑ z, wF z) + ∑ z, wB z = 1) :
    (∑ s : Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B, localStationaryWeight p wF wB s) = 1 := by
  rw [localStationaryWeight_mass, hmass]

/-- The prescribed source Kraus operator, written directly from the forward
classical map and the stationary probability ratios. -/
noncomputable def localSourceKraus (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) (e : Fin 2) :
    Matrix (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) ℂ :=
  fun s t => if t = localClassicalUpdate e s then
    (Real.sqrt (localBitProbability p e) : ℂ) *
      (Real.sqrt (localStationaryWeight p wF wB s) : ℂ) /
        (Real.sqrt (localStationaryWeight p wF wB t) : ℂ)
    else 0

private theorem local_sqrt_nonzero (u : ℝ) (hu : 0 < u) :
    (Real.sqrt u : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr hu))

private theorem local_sqrt_ratio_cancel (u a b : ℝ) (hu : 0 < u) (hb : 0 < b) :
    (Real.sqrt b : ℂ) * (Real.sqrt (u*a) : ℂ) / (Real.sqrt (u*b) : ℂ) =
      (Real.sqrt a : ℂ) := by
  rw [Real.sqrt_mul hu.le, Real.sqrt_mul hu.le]
  push_cast
  field_simp [local_sqrt_nonzero u hu, local_sqrt_nonzero b hb]

omit [Fintype F] [Fintype B] in
/-- The stationary context factors cancel, giving exactly the physical Kraus
operators. The statement is valid before normalizing the context weights. -/
theorem localSourceKraus_eq_localSwapKraus
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ)
    (hp : 0 < p) (hp1 : p < 1)
    (hwF : ∀ z, 0 < wF z) (hwB : ∀ z, 0 < wB z) (e : Fin 2) :
    localSourceKraus p wF wB e = Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapKraus (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p) e := by
  ext s t
  rcases s with ⟨z,a⟩ | z <;> rcases t with ⟨w,b⟩ | w
  · by_cases hzw : z = w
    · subst w
      by_cases hbe : b = e
      · subst b
        simp only [localSourceKraus, localClassicalUpdate, localStationaryWeight,
          Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapKraus, ↓reduceIte]
        rw [localEnvironment_eq_sqrt_probability]
        exact local_sqrt_ratio_cancel _ _ _ (hwF z) (localBitProbability_pos p hp hp1 e)
      · simp [localSourceKraus, localClassicalUpdate, Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapKraus, hbe, Ne.symm hbe]
    · simp [localSourceKraus, localClassicalUpdate, Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapKraus, hzw, Ne.symm hzw]
  · simp [localSourceKraus, localClassicalUpdate, Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapKraus]
  · simp [localSourceKraus, localClassicalUpdate, Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapKraus]
  · by_cases hzw : z = w
    · subst w
      simp only [localSourceKraus, localClassicalUpdate, localStationaryWeight,
        Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapKraus, ↓reduceIte]
      rw [localEnvironment_eq_sqrt_probability]
      exact mul_div_cancel_right₀ _ (local_sqrt_nonzero _ (hwB z))
    · simp [localSourceKraus, localClassicalUpdate, Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapKraus, hzw, Ne.symm hzw]

/-- The map obtained from the actual two source random mappings. -/
noncomputable def localSourceMap (p : ℝ) (wF : F → ℝ) (wB : B → ℝ) :
    MatrixMap (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) ℂ :=
  MatrixMap.of_kraus (localSourceKraus p wF wB) (localSourceKraus p wF wB)

/-- Equality of the whole complex-linear maps, not just their diagonal inputs. -/
theorem localSourceMap_eq_localSwapMap
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ)
    (hp : 0 < p) (hp1 : p < 1)
    (hwF : ∀ z, 0 < wF z) (hwB : ∀ z, 0 < wB z) :
    localSourceMap p wF wB = Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p) := by
  have hK : localSourceKraus p wF wB =
      Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapKraus (F := F) (B := B) (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p) := by
    funext e
    exact localSourceKraus_eq_localSwapKraus p wF wB hp hp1 hwF hwB e
  simp only [localSourceMap, Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localSwapMap, hK]

/-- The source formula has the actual prepare-SWAP-discard realization and is
CPTP. No completeness or map-equality certificate is assumed. -/
theorem localSourceMap_physical_consumer
    (p : ℝ) (wF : F → ℝ) (wB : B → ℝ)
    (hp : 0 < p) (hp1 : p < 1)
    (hwF : ∀ z, 0 < wF z) (hwB : ∀ z, 0 < wB z) :
    (localSourceMap p wF wB).IsCompletelyPositive ∧
    (localSourceMap p wF wB).IsTracePreserving ∧
    ∀ A : Matrix (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.LocalState F B) ℂ,
      localSourceMap p wF wB A = Matrix.traceRight
        ((Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localConditionalSwap (F := F) (B := B) *
            Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.prepareLocalEnvironment (F := F) (B := B) (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p)) * A *
          (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localConditionalSwap (F := F) (B := B) *
            Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.prepareLocalEnvironment (F := F) (B := B) (Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localEnvironment p))ᴴ) := by
  rw [localSourceMap_eq_localSwapMap p wF wB hp hp1 hwF hwB]
  exact Qatlib.Concepts.ChannelTheory.Stinespring.ConditionalSwapChannel.localHeatBath_physical_consumer p hp.le hp1.le

end QuantumAlgorithmResearch.CouplingWarmStart
