import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingControlledLog
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.ConnectedIsingRealSeries
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TrotterFormula.GeneralOrder
/-! A canonical continuous real logarithm of the same near-identity action. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

local instance canonicalParticleCStar (n : ℕ) : CStarAlgebra (ComplexParticle n) where
local instance canonicalParticleCFC (n : ℕ) :
    ContinuousFunctionalCalculus ℂ (ComplexParticle n) IsStarNormal :=
  (inferInstance : IsometricContinuousFunctionalCalculus ℂ (ComplexParticle n)
    IsStarNormal).toContinuousFunctionalCalculus

def realPartParticle (n : ℕ) : ComplexParticle n →ₗ[ℝ] SingleParticle n :=
  Complex.reLm.mapMatrix

def canonicalRealLog {n : ℕ} (E : SingleParticle n) : SingleParticle n :=
  realPartParticle n (cfc Complex.log (E.map Complex.ofReal))

theorem canonicalRealLog_complexification {n : ℕ} (E : SingleParticle n)
    (hE : Eᵀ*E=1) (hsmall : ‖E-1‖ ≤ 1/2) :
    (canonicalRealLog E).map Complex.ofReal = cfc Complex.log (E.map Complex.ofReal) := by
  obtain ⟨K,hK⟩ := exists_real_cfc_log E hE hsmall
  have he : canonicalRealLog E=K := by
    unfold canonicalRealLog
    rw [←hK]
    ext p q
    rfl
  rw [he,hK]

theorem canonicalRealLog_skew {n : ℕ} (E : SingleParticle n)
    (hE : Eᵀ*E=1) (hsmall : ‖E-1‖ ≤ 1/2) : IsSkew (canonicalRealLog E) := by
  by_cases hn : n=0
  · subst n
    intro p q
    exact Fin.elim0 p.1
  haveI : Nonempty (MajoranaIndex n) := ⟨(⟨0,Nat.pos_of_ne_zero hn⟩,false)⟩
  have hh : ((canonicalRealLog E).map Complex.ofReal)ᴴ =
      -((canonicalRealLog E).map Complex.ofReal) := by
    rw [canonicalRealLog_complexification E hE hsmall]
    exact cfc_unitary_log_antiHermitian _ (complexification_unitary E hE)
  intro p q
  have h := congrArg (fun M : ComplexParticle n => M q p) hh
  simp only [Matrix.conjTranspose_apply,Matrix.map_apply,Matrix.neg_apply,
    Complex.star_def,Complex.conj_ofReal] at h
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_neg] using h)

theorem canonicalRealLog_norm {n : ℕ} (E : SingleParticle n)
    (hE : Eᵀ*E=1) (hsmall : ‖E-1‖ ≤ 1/2) :
    ‖canonicalRealLog E‖ ≤ (3/2 : ℝ)*‖E-1‖ := by
  rw [←complexified_norm_eq,canonicalRealLog_complexification E hE hsmall]
  have h := norm_cfc_log_le (E.map Complex.ofReal) (by rwa [complexification_sub_one_norm])
  rwa [complexification_sub_one_norm] at h

theorem exp_canonicalRealLog {n : ℕ} (E : SingleParticle n)
    (hE : Eᵀ*E=1) (hsmall : ‖E-1‖ ≤ 1/2) : NormedSpace.exp (canonicalRealLog E)=E := by
  by_cases hn : n=0
  · subst n
    ext p
    exact Fin.elim0 p.1
  haveI : Nonempty (MajoranaIndex n) := ⟨(⟨0,Nat.pos_of_ne_zero hn⟩,false)⟩
  let f := realParticleComplexification n
  apply Matrix.map_injective Complex.ofReal_injective
  change f (NormedSpace.exp (canonicalRealLog E))=f E
  calc
    _ = NormedSpace.exp (f (canonicalRealLog E)) := realParticleComplexification_exp _
    _ = f E := by
      change NormedSpace.exp ((canonicalRealLog E).map Complex.ofReal)=E.map Complex.ofReal
      rw [canonicalRealLog_complexification E hE hsmall]
      exact exp_cfc_unitary_log _ (complexification_unitary E hE)
        (by rw [complexification_sub_one_norm]; linarith)

theorem canonicalRealLog_one (n : ℕ) : canonicalRealLog (1 : SingleParticle n)=0 := by
  have h := canonicalRealLog_norm (1 : SingleParticle n) (by simp) (by simp)
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa using h) (norm_nonneg _)

theorem continuousOn_canonicalRealLog {n : ℕ} {X : Type} [TopologicalSpace X]
    {s : Set X} (E : X → SingleParticle n) (hcont : ContinuousOn E s)
    (hE : ∀ x ∈ s, (E x)ᵀ*E x=1) (hsmall : ∀ x ∈ s, ‖E x-1‖ ≤ 1/2) :
    ContinuousOn (fun x => canonicalRealLog (E x)) s := by
  have hc : ContinuousOn (fun x => (E x).map Complex.ofReal) s :=
    (realParticleComplexification n).toLinearMap.continuous_of_finiteDimensional.comp_continuousOn hcont
  have hs : ∀ x ∈ s, spectrum ℂ ((E x).map Complex.ofReal) ⊆
      Metric.closedBall (1 : ℂ) (1/2) := by
    intro x hx z hz
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (spectrum_sub_one_norm_le _ z hz).trans
      (by rw [complexification_sub_one_norm]; exact hsmall x hx)
  have hn : ∀ x ∈ s, IsStarNormal ((E x).map Complex.ofReal) :=
    fun x hx => isStarNormal_of_mem_unitary (complexification_unitary (E x) (hE x hx))
  have hf : ContinuousOn Complex.log (Metric.closedBall (1 : ℂ) (1/2)) := by
    apply continuousOn_id.clog
    intro z hz
    have hb : ‖z-1‖ ≤ (1/2 : ℝ) := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    have hr := (neg_le_abs (z-1).re).trans (Complex.abs_re_le_norm (z-1))
    simp only [Complex.sub_re,Complex.one_re] at hr
    change 0 < z.re ∨ z.im ≠ 0
    left
    linarith
  have hlog := ContinuousOn.cfc' (isCompact_closedBall (1 : ℂ) (1/2)) Complex.log hc hs hn hf
  exact (realPartParticle n).continuous_of_finiteDimensional.comp_continuousOn hlog

#print axioms canonicalRealLog_complexification
#print axioms canonicalRealLog_skew
#print axioms canonicalRealLog_norm
#print axioms exp_canonicalRealLog
#print axioms canonicalRealLog_one
#print axioms continuousOn_canonicalRealLog
end TrotterConnectedIsingResearch
