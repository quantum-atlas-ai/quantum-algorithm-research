import QuantumAlgorithmResearch.RitzQuantumAccess.Q1MassRitzNondegenerate
import Mathlib.Tactic.NormNum
set_option backward.isDefEq.respectTransparency false
namespace QuantumAlgorithmResearch.RitzQuantumAccess.Tests
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

private theorem check_q1_periodic_mass_ritz_nondegenerate :
∀ (N : ℕ) [NeZero N],
  let i : Fin (2*N) × Fin (2*N) := (q1AliasIndex N 0 0,q1AliasIndex N 1 0)
  i.1.val=0 ∧ i.2.val=N ∧
  (∀ j : Fin (2*N) × Fin (2*N),
    q1PeriodicRitz2D N j i =
      if j=i then ((q1RitzMeshScale N/12 : ℝ) : ℂ) else 0) ∧
  q1RitzMeshScale N/12≤‖q1PeriodicRitz2D N‖ ∧
  ‖q1PeriodicRitz2D N‖≤(4/3:ℝ)*q1RitzMeshScale N :=
  q1_periodic_mass_ritz_nondegenerate

-- This is a nonzero mode of the ORIGINAL mass operator, including N=1.
example : q1PeriodicRitz2D 1 (0,1) (0,1)=(1/48:ℂ) := by
  have h := (q1_periodic_mass_ritz_nondegenerate 1).2.2.1 (0,1)
  norm_num [q1AliasIndex,q1RitzMeshScale] at h
  exact h
example : q1PeriodicRitz2D 1 (1,0) (0,1)=0 := by
  have h := (q1_periodic_mass_ritz_nondegenerate 1).2.2.1 (1,0)
  norm_num [q1AliasIndex,q1RitzMeshScale] at h
  exact h

example : (1/432:ℝ)≤‖q1PeriodicRitz2D 3‖ := by
  have h := (q1_periodic_mass_ritz_nondegenerate 3).2.2.2.1
  norm_num [q1RitzMeshScale] at h
  exact h

-- At requested relative precision p≥4 the zero matrix misses the original target.
example (N p : ℕ) [NeZero N] (hp : 4≤p) :
    q1RitzMeshScale N/(2:ℝ)^p < ‖q1PeriodicRitz2D N‖ := by
  have hn : (0:ℝ)<((2*N:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0<2) (NeZero.pos N)
  have hk : 0<q1RitzMeshScale N := by
    exact pow_pos (one_div_pos.mpr hn) 2
  have hpow : (16:ℝ)≤(2:ℝ)^p := by
    calc
      (16:ℝ)=(2:ℝ)^4 := by norm_num
      _≤(2:ℝ)^p := pow_le_pow_right₀ (by norm_num) hp
  have hl := (q1_periodic_mass_ritz_nondegenerate N).2.2.2.1
  have he : q1RitzMeshScale N/(2:ℝ)^p≤q1RitzMeshScale N/16 :=
    div_le_div_of_nonneg_left hk.le (by norm_num) hpow
  have hs : q1RitzMeshScale N/16<q1RitzMeshScale N/12 := by linarith
  exact (he.trans_lt hs).trans_le hl

#print axioms q1_periodic_mass_ritz_nondegenerate
end QuantumAlgorithmResearch.RitzQuantumAccess.Tests
