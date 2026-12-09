import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePlacementGeometry
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePermutationClean
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSwapCX

/-! The actual reverse-cube, coordinate-first input placement word, with every
SWAP expanded into three real directed CNOTs. The data transport is proved
from the executed list rather than supplied as an encoder hypothesis. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist latticeL1Distance latticeL1Distance_self
  manhattanPath_head manhattanPath_last)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.LocalMacroCompiler
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.TriangleSpectralBound
open scoped Classical BigOperators Matrix.Norms.L2Operator

def placementEdgesFrom {d L : ℕ} (xs : List (LatticeSite d L)) :
    List (LatticeSite d (2*L) × LatticeSite d (2*L)) :=
  xs.flatMap placementPathEdges

def placementEdges (d L : ℕ) :
    List (LatticeSite d (2*L) × LatticeSite d (2*L)) :=
  placementEdgesFrom (cubeSeq d L).reverse

def placementPermutation (d L : ℕ) : Equiv.Perm (LatticeSite d (2*L)) :=
  swapRoutePermutation (placementEdges d L)

def placementCXWord (d L : ℕ) :
    List (LatticeSite d (2*L) × LatticeSite d (2*L)) :=
  routeCXWord (placementEdges d L)

private theorem placement_swap_append {V : Type} [DecidableEq V]
    (xs ys : List (V × V)) :
    swapRoutePermutation (xs++ys)=swapRoutePermutation ys*swapRoutePermutation xs := by
  induction xs with
  | nil => simp [swapRoutePermutation]
  | cons e xs ih =>
    simp only [List.cons_append,swapRoutePermutation,ih,mul_assoc]

private theorem placementEdgesFrom_cons {d L : ℕ} (x : LatticeSite d L)
    (xs : List (LatticeSite d L)) :
    placementEdgesFrom (x::xs)=placementPathEdges x++placementEdgesFrom xs := by
  simp only [placementEdgesFrom,List.flatMap_cons]

private theorem placementFrom_fixes {d L : ℕ} (xs : List (LatticeSite d L))
    (z : LatticeSite d (2*L))
    (hz : ∀ x ∈ xs, z ∉ placementPath x) :
    swapRoutePermutation (placementEdgesFrom xs) z=z := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [placementEdgesFrom_cons,placement_swap_append]
    change swapRoutePermutation (placementEdgesFrom xs)
      (swapRoutePermutation (placementPathEdges x) z)=z
    have hh : swapRoutePermutation (placementPathEdges x) z=z :=
      fullPath_route_fixes (placementPath x) z (hz x (by simp))
    rw [hh]
    exact ih (fun y hy => hz y (by simp [hy]))

private theorem placementFrom_data {d L : ℕ} (xs : List (LatticeSite d L))
    (hxs : xs.Pairwise (fun x y => siteLexLess y x))
    (y : LatticeSite d L) (hy : y ∈ xs) :
    swapRoutePermutation (placementEdgesFrom xs) (originalSite y)=doubledSite y := by
  induction xs with
  | nil => simp only [List.not_mem_nil] at hy
  | cons x xs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hxs
    rw [placementEdgesFrom_cons,placement_swap_append]
    change swapRoutePermutation (placementEdgesFrom xs)
      (swapRoutePermutation (placementPathEdges x) (originalSite y))=doubledSite y
    rcases List.mem_cons.mp hy with he | hy
    · subst y
      have hh : swapRoutePermutation (placementPathEdges x) (originalSite x)=doubledSite x :=
        fullPath_route_first (placementPath x) (originalSite x) (doubledSite x)
          (manhattanPath_head _ _) (manhattanPath_last _ _)
      rw [hh]
      exact placementFrom_fixes xs (doubledSite x)
        (fun z hz => placementPath_avoids_doubled z x (hhead z hz))
    · have hh : swapRoutePermutation (placementPathEdges x) (originalSite y)=originalSite y :=
        fullPath_route_fixes (placementPath x) (originalSite y)
          (placementPath_avoids_original x y (hhead y hy))
      rw [hh]
      exact ih htail hy

/-- Every original data wire is sent to its doubled coordinate by the ACTUAL
complete chronological placement list. No desired transport map is assumed. -/
theorem placementPermutation_data (d L : ℕ) (x : LatticeSite d L) :
    placementPermutation d L (originalSite x)=doubledSite x := by
  exact placementFrom_data (cubeSeq d L).reverse
    (cubeSeq_reverse_pairwise_lexLess d L) x (List.mem_reverse.mpr (mem_cubeSeq d L x))

theorem placementEdges_adjacent (d L : ℕ)
    (e : LatticeSite d (2*L) × LatticeSite d (2*L)) (he : e ∈ placementEdges d L) :
    latticeL1Distance e.1 e.2=1 := by
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp he
  exact (placementPathEdges_adjacent x e hx).1

theorem placementEdges_ne (d L : ℕ)
    (e : LatticeSite d (2*L) × LatticeSite d (2*L)) (he : e ∈ placementEdges d L) :
    e.1 ≠ e.2 := by
  have hd := placementEdges_adjacent d L e he
  intro h
  rw [h,latticeL1Distance_self] at hd
  omega

theorem placementCXWord_adjacent (d L : ℕ)
    (e : LatticeSite d (2*L) × LatticeSite d (2*L)) (he : e ∈ placementCXWord d L) :
    latticeL1Distance e.1 e.2=1 := by
  obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
  have hd := placementEdges_adjacent d L f hf
  simp only [swapCXWord,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  · exact hd
  · simpa only [latticeL1Distance,Nat.dist_comm] using hd
  · exact hd

theorem placementCXWord_operation (d L : ℕ) :
    operation (fun e : LatticeSite d (2*L) × LatticeSite d (2*L) => physicalCX e.1 e.2)
      (placementCXWord d L)=qubitPermMatrix (placementPermutation d L) := by
  rw [placementCXWord,routeCXWord_operation _ (placementEdges_ne d L),
    swapRouteMatrix_eq_permutation]
  rfl

theorem placementCXWord_length (d L : ℕ) :
    (placementCXWord d L).length=3*(placementEdges d L).length :=
  routeCXWord_length _

theorem placementCXWord_reverse_routes (d L : ℕ) :
    (placementCXWord d L).reverse=routeCXWord (placementEdges d L).reverse := by
  simp only [placementCXWord,routeCXWord,List.reverse_flatMap]
  congr 1

/-- The actually reversed literal CNOT list is exactly the adjoint encoder;
the decoder is not an abstract inverse substituted for the physical program. -/
theorem placementCXWord_decoder_operation (d L : ℕ) :
    operation (fun e : LatticeSite d (2*L) × LatticeSite d (2*L) => physicalCX e.1 e.2)
      (placementCXWord d L).reverse=
      (operation (fun e : LatticeSite d (2*L) × LatticeSite d (2*L) => physicalCX e.1 e.2)
        (placementCXWord d L))ᴴ := by
  have hne : ∀ e ∈ (placementEdges d L).reverse, e.1 ≠ e.2 :=
    fun e he => placementEdges_ne d L e (List.mem_reverse.mp he)
  rw [placementCXWord_reverse_routes,routeCXWord_operation _ hne,
    placementCXWord,routeCXWord_operation _ (placementEdges_ne d L)]
  have hu := swapRouteMatrix_unitary (placementEdges d L)
  have hAA : swapRouteMatrix (placementEdges d L)*
      (swapRouteMatrix (placementEdges d L))ᴴ=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hu.2
  calc
    swapRouteMatrix (placementEdges d L).reverse =
        swapRouteMatrix (placementEdges d L).reverse*1 := (mul_one _).symm
    _ = swapRouteMatrix (placementEdges d L).reverse*
        (swapRouteMatrix (placementEdges d L)*(swapRouteMatrix (placementEdges d L))ᴴ) := by
          rw [hAA]
    _ = (swapRouteMatrix (placementEdges d L).reverse*swapRouteMatrix (placementEdges d L))*
        (swapRouteMatrix (placementEdges d L))ᴴ := (mul_assoc _ _ _).symm
    _ = (swapRouteMatrix (placementEdges d L))ᴴ := by
      rw [(swapRoute_roundtrip (placementEdges d L)).1,one_mul]

def originalCleanInput (d L : ℕ) :
    Matrix (LatticeSite d (2*L) → Bool) (LatticeSite d L → Fin 2) ℂ :=
  cleanFin2Input (originalSite (d := d) (L := L))

def placementCXMatrix (d L : ℕ) :
    Matrix (LatticeSite d (2*L) → Bool) (LatticeSite d (2*L) → Bool) ℂ :=
  physicalFin2BoolRelabel
    (operation (fun e : LatticeSite d (2*L) × LatticeSite d (2*L) => physicalCX e.1 e.2)
      (placementCXWord d L))

theorem placementCXMatrix_eq_permutation (d L : ℕ) :
    placementCXMatrix d L=boolQubitPermutationMatrix (placementPermutation d L) := by
  rw [placementCXMatrix,placementCXWord_operation,physicalFin2BoolRelabel_qubitPermMatrix]

theorem placementCXMatrix_unitary (d L : ℕ) :
    placementCXMatrix d L ∈ Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ := by
  apply physicalFin2BoolRelabel_unitary
  exact routeCXWord_unitary _ (placementEdges_ne d L)

/-- Full rectangular matrix equality, including every auxiliary row and the
complete phase, for the concrete real-CNOT encoding circuit. -/
theorem placementCXMatrix_encodes (d L : ℕ) :
    placementCXMatrix d L*originalCleanInput d L=doubledCleanInput d L := by
  have hmap : (placementPermutation d L) ∘ originalSite=doubledSite := by
    funext x
    exact placementPermutation_data d L x
  rw [placementCXMatrix_eq_permutation,originalCleanInput,
    boolQubitPermutationMatrix_cleanFin2Input _ _ (originalSite_injective d L),hmap,
    cleanFin2Input_doubledSite]

/-- The original-position simulation now uses the actual encoder, with its
transport and unitarity derived above, rather than an hencode input. -/
theorem placement_original_target_error (d L : ℕ)
    (C : Matrix (LatticeSite d (2*L) → Bool) (LatticeSite d (2*L) → Bool) ℂ)
    (T : Matrix (LatticeSite d L → Fin 2) (LatticeSite d L → Fin 2) ℂ) (η : ℝ)
    (herr : ‖C*doubledCleanInput d L-doubledCleanInput d L*T‖ ≤ η) :
    ‖(placementCXMatrix d L)ᴴ*C*placementCXMatrix d L*originalCleanInput d L-
      originalCleanInput d L*T‖ ≤ η :=
  globalClean_encoder_conjugation _ _ _ C T η (placementCXMatrix_unitary d L)
    (placementCXMatrix_encodes d L) herr

/-- A real original-position full-Hamiltonian consumer: the old source theorem
selects the cutoff and segment count, and the concrete CNOT word supplies the
encoder equality. Only the per-visit implementation contracts remain inputs. -/
theorem placement_envelope_original_simulation
    (d L a b k : ℕ) (upper : ℕ → ℚ)
    (hnonneg : ∀ base, 0 < base → 0 ≤ upper base)
    (hsound : ∀ base, 0 < base → rationalDecay base a b ≤ (upper base : ℝ))
    (c t delta : ℚ) (hc : 0 ≤ c) (hd : 0 < delta)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ v, (A v).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L (L-1), (B e).IsHermitian)
    (hAnorm : ∀ v, ‖A v‖ ≤ (c : ℝ))
    (hBnorm : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ (c : ℝ)*rationalDecay (latticeDist e.1 e.2+1) a b) :
    let R := envelopeLatticeCutoff d L upper c t delta
    let r := envelopeLatticeSegments d L R k upper c t delta
    let hs := (actualLatticeSources d L R A B).map Prod.snd
    let visits := chronologicalVisits hs.length k r
    ∀ C : SuzukiVisit hs.length → Matrix (LatticeSite d (2*L) → Bool) (LatticeSite d (2*L) → Bool) ℂ,
    ∀ η : SuzukiVisit hs.length → ℝ,
      (∀ v ∈ visits, C v ∈ Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ) →
      (∀ v ∈ visits, ‖C v*doubledCleanInput d L-
        doubledCleanInput d L*doubledVisitOperation hs (t : ℝ) r v‖ ≤ η v) →
      R ≤ L-1 ∧ 0 < r ∧
        ‖(placementCXMatrix d L)ᴴ*globalChronologicalMatrix visits C*
            placementCXMatrix d L*originalCleanInput d L-
          originalCleanInput d L*NormedSpace.exp ((t : ℝ) •
            ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤
          2*(delta : ℝ)/3+(visits.map η).sum := by
  intro R r hs visits C η hC herr
  have hi := doubled_envelope_clean_simulation d L a b k upper hnonneg hsound
    c t delta hc hd A B hA hB hAnorm hBnorm C η hC herr
  exact ⟨hi.1,hi.2.1,placement_original_target_error d L _ _ _ hi.2.2.2⟩

#print axioms placementEdgesFrom
#print axioms placementEdges
#print axioms placementPermutation
#print axioms placementCXWord
#print axioms placementPermutation_data
#print axioms placementEdges_adjacent
#print axioms placementEdges_ne
#print axioms placementCXWord_adjacent
#print axioms placementCXWord_operation
#print axioms placementCXWord_length
#print axioms placementCXWord_reverse_routes
#print axioms placementCXWord_decoder_operation
#print axioms originalCleanInput
#print axioms placementCXMatrix
#print axioms placementCXMatrix_eq_permutation
#print axioms placementCXMatrix_unitary
#print axioms placementCXMatrix_encodes
#print axioms placement_original_target_error
#print axioms placement_envelope_original_simulation
end TrotterLongRangeResearch
