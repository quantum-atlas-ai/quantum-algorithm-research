import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchedSingletonPreparation
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.FiniteLocc.LOCCProgram.MeasurementStatisticsDefs
open Qatlib.Concepts.FiniteLocc.LOCCProgram
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Actual fair basis coins for fallback and MATCH

The n source bits are mapped bijectively to computational-basis labels.
Their literal finite average is the original maximally mixed product target.
The same singlet matching replacement preserves that exact average. These
are state targets; a paid gate-output machine is a separate obligation.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualBasisPreparation
open PhysicalGlobalState MatchingAugmentedSDP FiniteSamplingEnergy MatchedSingletonPreparation

def labelEquiv (n : ℕ) : Reg n ≃ (Fin n → Fin 2) :=
  Equiv.piCongrRight (fun _ : Fin n => finTwoEquiv.symm)

noncomputable section

def basisPath {n : ℕ} (bits : Reg n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  outerProduct (Pi.single (labelEquiv n bits) 1)

theorem basisPath_physical {n : ℕ} (bits : Reg n) :
    (basisPath bits).PosSemidef ∧ Matrix.trace (basisPath bits) = 1 := by
  refine ⟨outerProduct_posSemidef _, ?_⟩
  simp [basisPath, Matrix.trace, Matrix.diag, outerProduct_apply, Pi.single_apply]

/-- The real Boolean source enumerates every basis label exactly once. -/
theorem average_basisPath (n : ℕ) :
    fairBitAverageDensity n basisPath =
      (maximallyMixedProductState : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) := by
  have hsum : (∑ bits : Reg n, basisPath bits) = 1 := by
    rw [← (labelEquiv n).symm.sum_comp]
    ext x y
    simp [basisPath, Matrix.sum_apply, outerProduct_apply, Pi.single_apply, Matrix.one_apply]
  rw [fairBitAverageDensity, hsum, maximallyMixedProductState_eq_smul_one]
  simp [one_div, inv_pow, RCLike.real_smul_eq_coe_smul (K := ℂ)]

def singletMap {n : ℕ} : List (Fin n × Fin n) →
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
  | [] => LinearMap.id
  | (u, v) :: rest => (replaceMap u v qmcEdgeTerm).comp (singletMap rest)

theorem singletMap_physical {n : ℕ} (M : List (Fin n × Fin n)) (hM : IsValidMatching M)
    (A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hA : A.PosSemidef)
    (ht : Matrix.trace A = 1) :
    (singletMap M A).PosSemidef ∧ Matrix.trace (singletMap M A) = 1 := by
  induction M with
  | nil => exact ⟨hA, ht⟩
  | cons pair rest ih =>
    rcases pair with ⟨u, v⟩
    rcases isValidMatching_cons_iff.mp hM with ⟨hne, _, _, hrest⟩
    have h := ih hrest
    change (replaceTwoQubit u v qmcEdgeTerm (singletMap rest A)).PosSemidef ∧ _
    refine ⟨?_, ?_⟩
    · rw [qmcEdgeTerm_eq_outerProduct_singlet]
      exact replaceTwoQubit_outerProduct_posSemidef u v canonicalSinglet h.1
    · change Matrix.trace (replaceTwoQubit u v qmcEdgeTerm (singletMap rest A)) = 1
      rw [replaceTwoQubit_trace u v hne, qmcEdgeTerm_density.2, h.2, mul_one]

theorem singletMap_base_eq {n : ℕ} (M : List (Fin n × Fin n)) :
    singletMap M maximallyMixedProductState = globalSingletDensity M := by
  induction M with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨u, v⟩
    change replaceTwoQubit u v _ (singletMap rest maximallyMixedProductState) = _
    rw [ih]
    rfl

def singletPath {n : ℕ} (M : List (Fin n × Fin n)) (bits : Reg n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := singletMap M (basisPath bits)

theorem singletPath_physical {n : ℕ} (M : List (Fin n × Fin n))
    (hM : IsValidMatching M) (bits : Reg n) :
    (singletPath M bits).PosSemidef ∧ Matrix.trace (singletPath M bits) = 1 := by
  have h := basisPath_physical bits
  exact singletMap_physical M hM _ h.1 h.2

theorem average_singletPath {n : ℕ} (M : List (Fin n × Fin n)) :
    fairBitAverageDensity n (singletPath M) = globalSingletDensity M := by
  have hm : fairBitAverageDensity n (singletPath M) =
      singletMap M (fairBitAverageDensity n basisPath) := by
    simp only [fairBitAverageDensity, singletPath,
      RCLike.real_smul_eq_coe_smul (K := ℂ), map_sum, map_smul]
  rw [hm, average_basisPath, singletMap_base_eq]

/-- An explicit amplitude for the pure singlet/basis block state. -/
def singletVector {n : ℕ} : List (Fin n × Fin n) → (Fin n → Fin 2) → Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)
  | [], c => Pi.single c 1
  | (u, v) :: rest, c => fun x => canonicalSinglet (x u, x v) *
      singletVector rest c (setTwoQubits u v x (c u, c v))

theorem singletVector_support {n : ℕ} (M : List (Fin n × Fin n)) (c : Fin n → Fin 2)
    (w : Fin n) (hw : w ∉ matchingVertices M) (x : Fin n → Fin 2) (hx : x w ≠ c w) :
    singletVector M c x = 0 := by
  induction M generalizing x with
  | nil =>
    have hxc : x ≠ c := fun he => hx (congrFun he w)
    simp [singletVector, hxc]
  | cons pair rest ih =>
    rcases pair with ⟨u, v⟩
    have hwu : w ≠ u := by intro he; subst w; simp [matchingVertices] at hw
    have hwv : w ≠ v := by intro he; subst w; simp [matchingVertices] at hw
    have hrest : w ∉ matchingVertices rest := by simpa [matchingVertices, hwu, hwv] using hw
    change canonicalSinglet (x u, x v) * _ = 0
    rw [ih hrest _ (by simpa only [setTwoQubits_of_ne u v w hwu hwv] using hx), mul_zero]

private theorem replace_pure_fixed {n : ℕ} (u v : Fin n) (hne : u ≠ v)
    (φ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2)) (r : Fin 2 × Fin 2)
    (hu : ∀ x, x u ≠ r.1 → ψ x = 0) (hv : ∀ x, x v ≠ r.2 → ψ x = 0) :
    replaceTwoQubit u v (outerProduct φ) (outerProduct ψ) =
      outerProduct (fun x => φ (x u, x v) * ψ (setTwoQubits u v x r)) := by
  ext x y
  have hs : traceOutTwoQubits u v (outerProduct ψ) x y =
      ψ (setTwoQubits u v x r) * star (ψ (setTwoQubits u v y r)) := by
    unfold traceOutTwoQubits
    rw [Finset.sum_eq_single r]
    · rfl
    · intro t _ htr
      have hzero : ψ (setTwoQubits u v x t) = 0 := by
        by_cases htu : t.1 = r.1
        · have htv : t.2 ≠ r.2 := by intro he; exact htr (Prod.ext htu he)
          exact hv _ (by simpa only [setTwoQubits_snd] using htv)
        · exact hu _ (by simpa only [setTwoQubits_fst u v hne] using htu)
      simp [outerProduct_apply, hzero]
    · simp
  simp only [replaceTwoQubit, hs, outerProduct_apply, map_mul]
  change φ (x u, x v) * star (φ (y u, y v)) *
      (ψ (setTwoQubits u v x r) * star (ψ (setTwoQubits u v y r))) =
    (φ (x u, x v) * ψ (setTwoQubits u v x r)) *
      (star (φ (y u, y v)) * star (ψ (setTwoQubits u v y r)))
  ring

/-- Unlike a general replacement channel, these actual basis paths are
explicitly pure for a valid matching. No purity certificate is an input. -/
theorem singletPath_eq_outerProduct {n : ℕ} (M : List (Fin n × Fin n))
    (hM : IsValidMatching M) (bits : Reg n) :
    singletPath M bits = outerProduct (singletVector M (labelEquiv n bits)) := by
  induction M with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨u, v⟩
    rcases isValidMatching_cons_iff.mp hM with ⟨hne, hu, hv, hrest⟩
    change replaceTwoQubit u v qmcEdgeTerm (singletPath rest bits) = _
    rw [ih hrest, qmcEdgeTerm_eq_outerProduct_singlet]
    exact replace_pure_fixed u v hne canonicalSinglet _ _
      (fun x hx => singletVector_support rest _ u hu x hx)
      (fun x hx => singletVector_support rest _ v hv x hx)

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.ActualBasisPreparation
