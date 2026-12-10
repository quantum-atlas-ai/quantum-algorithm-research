import QuantumAlgorithmResearch.QuantumMaxCutConstructive.MatchedSingletonPreparation
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryComplexity.Amplification

/-! # Explicit pure amplitudes for disjoint pair replacement

A valid matching replaces disjoint tensor factors by pure pair blocks.
The amplitude is the product of pair amplitudes and all unmatched qubit
amplitudes. Normalization of the qubit factors makes the trace-out exact; no assertion
that a general replacement channel preserves purity is used.
-/

set_option autoImplicit false
open scoped BigOperators ComplexOrder

namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.BlockProductPure
open PhysicalGlobalState

noncomputable section

def matchedSet {n : ℕ} (M : List (Fin n × Fin n)) : Finset (Fin n) :=
  (matchingVertices M).toFinset

def pairPart {n : ℕ} (φ : (Fin n × Fin n) → Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2))
    (M : List (Fin n × Fin n)) (x : Fin n → Fin 2) : ℂ :=
  (M.map (fun p => φ p (x p.1, x p.2))).prod

def residual {n : ℕ} (factors : Fin n → Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (S : Finset (Fin n)) (x : Fin n → Fin 2) : ℂ :=
  ∏ w ∈ (Finset.univ \ S), factors w (x w)

def blockVector {n : ℕ} (factors : Fin n → Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (φ : (Fin n × Fin n) → Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2))
    (M : List (Fin n × Fin n)) : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2) :=
  fun x => pairPart φ M x * residual factors (matchedSet M) x

theorem matchedSet_cons {n : ℕ} (u v : Fin n) (M : List (Fin n × Fin n)) :
    matchedSet ((u, v) :: M) = insert u (insert v (matchedSet M)) := by
  simp [matchedSet, matchingVertices]

theorem residual_insert_factor {n : ℕ} (factors : Fin n → Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (S : Finset (Fin n)) (u : Fin n) (hu : u ∉ S) (x : Fin n → Fin 2) :
    residual factors S x = factors u (x u) * residual factors (insert u S) x := by
  have hs : (Finset.univ \ S) = insert u (Finset.univ \ insert u S) := by
    ext w
    by_cases hw : w = u <;> simp [hw, hu]
  unfold residual
  rw [hs, Finset.prod_insert (by simp)]

theorem pairPart_setTwo {n : ℕ} (φ : (Fin n × Fin n) → Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2))
    (M : List (Fin n × Fin n)) (u v : Fin n)
    (hu : u ∉ matchingVertices M) (hv : v ∉ matchingVertices M)
    (x : Fin n → Fin 2) (r : Fin 2 × Fin 2) :
    pairPart φ M (setTwoQubits u v x r) = pairPart φ M x := by
  unfold pairPart
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  have he := mem_matchingVertices_of_mem hp
  have h1u : p.1 ≠ u := fun h => hu (h ▸ he.1)
  have h1v : p.1 ≠ v := fun h => hv (h ▸ he.1)
  have h2u : p.2 ≠ u := fun h => hu (h ▸ he.2)
  have h2v : p.2 ≠ v := fun h => hv (h ▸ he.2)
  simp only [setTwoQubits_of_ne u v p.1 h1u h1v, setTwoQubits_of_ne u v p.2 h2u h2v]

theorem residual_setTwo {n : ℕ} (factors : Fin n → Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (S : Finset (Fin n)) (u v : Fin n) (hu : u ∈ S) (hv : v ∈ S)
    (x : Fin n → Fin 2) (r : Fin 2 × Fin 2) :
    residual factors S (setTwoQubits u v x r) = residual factors S x := by
  apply Finset.prod_congr rfl
  intro w hw
  have hs : w ∉ S := (Finset.mem_sdiff.mp hw).2
  have hwu : w ≠ u := fun h => hs (h.symm ▸ hu)
  have hwv : w ≠ v := fun h => hs (h.symm ▸ hv)
  rw [setTwoQubits_of_ne u v w hwu hwv]

private theorem replace_tensor_factors {n : ℕ} (u v : Fin n) (hne : u ≠ v)
    (φ : Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) (lu lv : Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (hu : Matrix.trace (outerProduct lu) = 1) (hv : Matrix.trace (outerProduct lv) = 1)
    (g : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2))
    (hg : ∀ x r, g (setTwoQubits u v x r) = g x) :
    replaceTwoQubit u v (outerProduct φ)
      (outerProduct (fun x => lu (x u) * lv (x v) * g x)) =
        outerProduct (fun x => φ (x u, x v) * g x) := by
  ext x y
  have hs : traceOutTwoQubits u v
      (outerProduct (fun x => lu (x u) * lv (x v) * g x)) x y = g x * star (g y) := by
    unfold traceOutTwoQubits
    simp only [outerProduct_apply, setTwoQubits_fst u v hne, setTwoQubits_snd, hg,
      map_mul, starRingEnd_apply, Fintype.sum_prod_type]
    have he (i j : Fin 2) :
        (lu i * lv j * g x) * (star (lu i) * star (lv j) * star (g y)) =
          (lu i * star (lu i)) * (lv j * star (lv j)) * (g x * star (g y)) := by ring
    simp_rw [he]
    have hf : (∑ i : Fin 2, ∑ j : Fin 2,
        (lu i * star (lu i)) * (lv j * star (lv j)) * (g x * star (g y))) =
        (∑ i : Fin 2, lu i * star (lu i)) *
          (∑ j : Fin 2, lv j * star (lv j)) * (g x * star (g y)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hf]
    change Matrix.trace (outerProduct lu) * Matrix.trace (outerProduct lv) *
      (g x * star (g y)) = g x * star (g y)
    rw [hu, hv, one_mul, one_mul]
  simp only [replaceTwoQubit, hs, outerProduct_apply, map_mul, starRingEnd_apply]
  ring

def pureMatchingMap {n : ℕ} (φ : (Fin n × Fin n) → Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) :
    List (Fin n × Fin n) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ
  | [] => LinearMap.id
  | (u, v) :: rest => (MatchedSingletonPreparation.replaceMap u v (outerProduct (φ (u, v)))).comp
      (pureMatchingMap φ rest)

theorem blockVector_nil {n : ℕ} (factors : Fin n → Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (φ : (Fin n × Fin n) → Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2)) :
    blockVector factors φ [] = PiTensorState factors := by
  funext x
  simp [blockVector, pairPart, residual, matchedSet, matchingVertices, piTensorState_apply]

/-- Exact disjoint pure-block correspondence, derived from the tensor
factors and their normalization rather than a supplied global purity claim. -/
theorem pureMatchingMap_eq_outerProduct {n : ℕ} (factors : Fin n → Qatlib.Foundations.PureStateMath.QState (Fin 2))
    (hlocal : ∀ w, Matrix.trace (outerProduct (factors w)) = 1)
    (φ : (Fin n × Fin n) → Qatlib.Foundations.PureStateMath.QState (Fin 2 × Fin 2))
    (M : List (Fin n × Fin n)) (hM : IsValidMatching M) :
    pureMatchingMap φ M (outerProduct (PiTensorState factors)) = outerProduct (blockVector factors φ M) := by
  induction M with
  | nil => rw [blockVector_nil]; rfl
  | cons pair rest ih =>
    rcases pair with ⟨u, v⟩
    rcases isValidMatching_cons_iff.mp hM with ⟨hne, hu, hv, hrest⟩
    let S := matchedSet rest
    let g : Qatlib.Foundations.PureStateMath.QState (Fin n → Fin 2) := fun x =>
      pairPart φ rest x * residual factors (insert v (insert u S)) x
    have hpre : blockVector factors φ rest = fun x => factors u (x u) * factors v (x v) * g x := by
      funext x
      have huS : u ∉ S := by simpa [S, matchedSet] using hu
      have hvS : v ∉ insert u S := by simpa [S, matchedSet, hne.symm] using hv
      unfold blockVector
      rw [residual_insert_factor factors S u huS x,
        residual_insert_factor factors (insert u S) v hvS x]
      dsimp only [g]
      ring
    have hpost : blockVector factors φ ((u, v) :: rest) = fun x => φ (u, v) (x u, x v) * g x := by
      funext x
      simp only [blockVector, pairPart, List.map_cons, List.prod_cons, matchedSet_cons]
      dsimp only [g, S, pairPart]
      rw [Finset.insert_comm u v]
      ring
    have hg (x : Fin n → Fin 2) (r : Fin 2 × Fin 2) : g (setTwoQubits u v x r) = g x := by
      dsimp only [g]
      rw [pairPart_setTwo φ rest u v hu hv,
        residual_setTwo factors _ u v (by simp) (by simp)]
    change replaceTwoQubit u v (outerProduct (φ (u, v)))
      (pureMatchingMap φ rest (outerProduct (PiTensorState factors))) = _
    rw [ih hrest, hpre, hpost]
    exact replace_tensor_factors u v hne _ _ _ (hlocal u) (hlocal v) g hg

end
end QuantumAlgorithmResearch.QuantumMaxCutConstructive.BlockProductPure
