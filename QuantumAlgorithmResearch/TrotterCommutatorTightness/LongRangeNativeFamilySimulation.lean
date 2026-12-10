import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeSourceFamily
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeCanonicalNative

/-! The retained source labels and finite requests construct actual flattened
native programs. Global per-visit hypotheses are derived from LOCAL certificates;
the original-position encoder and decoder are also explicit native words. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem nativeSourceProgram_finite_error {d L m : ℕ} (R : ℕ) (hdim : 0 < d)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ x, (A x).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L R, (B e).IsHermitian)
    (one : LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (lab : PhysicalLabel (LatticeSite d L)) (hlab : lab ∈ latticeSourceSeq d L R)
    (v : SuzukiVisit m) (k : ℕ) (hlen : v.path.length=k)
    (r : ℕ) (c t eta : ℚ) (hc : 0 ≤ c) (heta : 0 < eta)
    (hlocal : NativeLocalSourceCertificate A B one pair lab
      (finiteProviderTime k r c t eta v) ((eta : ℝ)/2))
    (hnorm : nativeLocalSourceNorm A B lab ≤ (c : ℝ)) :
    ‖physicalFin2BoolRelabel (selectedNativeWordMatrix
        (nativeSourceProgram R hdim one pair lab hlab (finiteProviderTime k r c t eta v)))*
        doubledCleanInput d L-
      doubledCleanInput d L*NormedSpace.exp
        (visitTime (t : ℝ) r v • physicalLabelGenerator A B lab)‖ ≤ 13*(eta : ℝ)/16 := by
  let P := requestTimeBits c eta
  let work := requestTimeWorkBits k P r t
  let q := finiteProviderTime k r c t eta v
  have hprec : (|t/(2*r)| * (v.path.length : ℚ))*
      Qatlib.Foundations.IntervalArith.IntervalOps.unit work ≤
        Qatlib.Foundations.IntervalArith.IntervalOps.unit P/4 := by
    simpa only [hlen] using requestTimeWorkBits_safe k P r t
  have hround := roundedSuzukiTime_error v.path work t r P hprec
  have htime : |(q : ℝ)-visitTime (t : ℝ) r v| ≤
      (5/8 : ℝ)*(Qatlib.Foundations.IntervalArith.IntervalOps.unit P : ℝ) := by
    simpa only [q,finiteProviderTime,visitTime,Rat.cast_div,Rat.cast_mul,
      Rat.cast_ofNat,Rat.cast_natCast] using hround
  have hallow : (c : ℝ)*(5/8 : ℝ)*(Qatlib.Foundations.IntervalArith.IntervalOps.unit P : ℝ)+
      (eta : ℝ)/2 ≤ 13*(eta : ℝ)/16 := by
    have hQ := request_implementation_allowance c eta heta
    have hR := (Rat.cast_le (K := ℝ)).2 hQ
    push_cast at hR
    exact hR
  have hs := nativeSourceProgram_timed_error R hdim A B hA hB one pair lab hlab q
    (visitTime (t : ℝ) r v) ((eta : ℝ)/2) hlocal
  have hcR : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hn := (mul_le_mul_of_nonneg_left hnorm (abs_nonneg ((q : ℝ)-visitTime (t : ℝ) r v))).trans
    (mul_le_mul_of_nonneg_right htime hcR)
  exact hs.trans (by linarith)

def nativeFiniteVisitProgram (d L R : ℕ) (hdim : 0 < d)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (k r : ℕ) (c t eta : ℚ)
    (v : SuzukiVisit ((actualLatticeSources d L R A B).map Prod.snd).length) :
    List (SelectedNativeInstruction (LatticeSite d (2*L))) :=
  nativeSourceProgram R hdim one pair (nativeVisitSourceLabel d L R A B v)
    (nativeVisitSourceLabel_mem d L R A B v) (finiteProviderTime k r c t eta v)

def nativeFiniteWord (d L R : ℕ) (hdim : 0 < d)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (k r : ℕ) (c t eta : ℚ) : List (SelectedNativeInstruction (LatticeSite d (2*L))) :=
  (chronologicalVisits ((actualLatticeSources d L R A B).map Prod.snd).length k r).flatMap
    (nativeFiniteVisitProgram d L R hdim A B one pair k r c t eta)

theorem selectedNative_flatMap_matrix {S P : Type} [Fintype P] [DecidableEq P]
    (xs : List S) (word : S → List (SelectedNativeInstruction P)) :
    physicalFin2BoolRelabel (selectedNativeWordMatrix (xs.flatMap word))=
      globalChronologicalMatrix xs (fun x => physicalFin2BoolRelabel (selectedNativeWordMatrix (word x))) := by
  induction xs with
  | nil => simp [List.flatMap_nil,selectedNativeWordMatrix,operation,
      physicalFin2BoolRelabel_one,globalChronologicalMatrix]
  | cons x xs ih =>
    rw [List.flatMap_cons,selectedNativeWordMatrix_append,physicalFin2BoolRelabel_mul,ih]
    simp only [globalChronologicalMatrix,List.reverse_cons,List.map_append,List.map_cons,
      List.map_nil,List.prod_append,List.prod_cons,List.prod_nil,mul_one]

def nativePlacementWord (d L : ℕ) : List (SelectedNativeInstruction (LatticeSite d (2*L))) :=
  selectedRouteCXProgram (placementEdges d L)

theorem nativePlacementWord_matrix (d L : ℕ) :
    physicalFin2BoolRelabel (selectedNativeWordMatrix (nativePlacementWord d L))=placementCXMatrix d L := by
  change physicalFin2BoolRelabel (selectedNativeWordMatrix (selectedRouteCXProgram (placementEdges d L)))=
    physicalFin2BoolRelabel (operation (fun e => physicalCX e.1 e.2) (routeCXWord (placementEdges d L)))
  rw [selectedRouteCXProgram_matrix _ (placementEdges_ne d L),
    routeCXWord_operation _ (placementEdges_ne d L)]

def nativeOriginalInputProgram (d L R : ℕ) (hdim : 0 < d)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (k r : ℕ) (c t eta : ℚ) : List (SelectedNativeInstruction (LatticeSite d (2*L))) :=
  nativePlacementWord d L ++ nativeFiniteWord d L R hdim A B one pair k r c t eta ++
    selectedNativeAdjointWord (nativePlacementWord d L)

theorem nativeOriginalInputProgram_matrix (d L R : ℕ) (hdim : 0 < d)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (k r : ℕ) (c t eta : ℚ) :
    physicalFin2BoolRelabel (selectedNativeWordMatrix
      (nativeOriginalInputProgram d L R hdim A B one pair k r c t eta))=
      (placementCXMatrix d L)ᴴ*
        globalChronologicalMatrix
          (chronologicalVisits ((actualLatticeSources d L R A B).map Prod.snd).length k r)
          (fun v => physicalFin2BoolRelabel (selectedNativeWordMatrix
            (nativeFiniteVisitProgram d L R hdim A B one pair k r c t eta v)))*
        placementCXMatrix d L := by
  rw [nativeOriginalInputProgram,selectedNativeWordMatrix_append,selectedNativeWordMatrix_append,
    physicalFin2BoolRelabel_mul,physicalFin2BoolRelabel_mul,selectedNativeAdjointWord_matrix,
    physicalFin2BoolRelabel_conjTranspose,nativePlacementWord_matrix,nativeFiniteWord,selectedNative_flatMap_matrix]
  exact (Matrix.mul_assoc _ _ _).symm

set_option maxHeartbeats 400000 in
/-- Automatically chosen R/r and the original full Hamiltonian are consumed
by one actual flattened native program. Only LOCAL word certificates remain. -/
theorem nativeFamily_envelope_original_simulation
    (d L a b k : ℕ) (hdim : 0 < d) (upper : ℕ → ℚ)
    (hnonneg : ∀ base, 0 < base → 0 ≤ upper base)
    (hsound : ∀ base, 0 < base → rationalDecay base a b ≤ (upper base : ℝ))
    (c t delta eta : ℚ) (hc : 0 ≤ c) (hd : 0 < delta) (heta : 0 < eta)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ x, (A x).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L (L-1), (B e).IsHermitian)
    (hAnorm : ∀ x, ‖A x‖ ≤ (c : ℝ))
    (hBnorm : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ (c : ℝ)*rationalDecay (latticeDist e.1 e.2+1) a b)
    (one : LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3))) :
    let R := envelopeLatticeCutoff d L upper c t delta
    let r := envelopeLatticeSegments d L R k upper c t delta
    (∀ lab ∈ latticeSourceSeq d L R, ∀ q : ℚ,
      NativeLocalSourceCertificate A B one pair lab q ((eta : ℝ)/2)) →
    R ≤ L-1 ∧ 0 < r ∧
      ‖physicalFin2BoolRelabel (selectedNativeWordMatrix
          (nativeOriginalInputProgram d L R hdim A B one pair k r c t eta))*originalCleanInput d L-
        originalCleanInput d L*NormedSpace.exp ((t : ℝ) •
          ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤
        2*(delta : ℝ)/3+(r*(2*(latticeSourceSeq d L R).length*5^k) : ℕ)*(13*(eta : ℝ)/16) := by
  intro R r hlocal
  let hs := (actualLatticeSources d L R A B).map Prod.snd
  let visits := chronologicalVisits hs.length k r
  let W := nativeFiniteVisitProgram d L R hdim A B one pair k r c t eta
  let C := fun v => physicalFin2BoolRelabel (selectedNativeWordMatrix (W v))
  have hR : R ≤ L-1 := envelopeLatticeCutoff_bound d L upper c t delta
  have hsub (e) (he : e ∈ pairSeq d L R) : e ∈ pairSeq d L (L-1) := by
    have hh := (mem_pairSeq R e.1 e.2).mp he
    exact (mem_pairSeq (L-1) e.1 e.2).mpr ⟨hh.1,hh.2.trans hR⟩
  have hu (v : SuzukiVisit hs.length) (_hv : v ∈ visits) :
      C v ∈ Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ :=
    nativeSourceProgram_unitary R hdim A B one pair _ (nativeVisitSourceLabel_mem d L R A B v)
      _ _ (hlocal _ (nativeVisitSourceLabel_mem d L R A B v) _)
  have he (v : SuzukiVisit hs.length) (hv : v ∈ visits) :
      ‖C v*doubledCleanInput d L-doubledCleanInput d L*doubledVisitOperation hs (t : ℝ) r v‖ ≤
        13*(eta : ℝ)/16 := by
    have hlen := originalVisits_path_length hs.length k r v (List.mem_reverse.mp hv)
    have hh := nativeSourceProgram_finite_error R hdim A B hA (fun e he => hB e (hsub e he))
      one pair _ (nativeVisitSourceLabel_mem d L R A B v) v k hlen r c t eta hc heta
      (hlocal _ (nativeVisitSourceLabel_mem d L R A B v) _)
      (nativeLocalSourceNorm_le R a b hR (c : ℝ) (by exact_mod_cast hc) A B hAnorm hBnorm
        _ (nativeVisitSourceLabel_mem d L R A B v))
    have hg : hs.get v.origin=physicalLabelGenerator A B (nativeVisitSourceLabel d L R A B v) :=
      nativeVisitSourceLabel_generator d L R A B v
    change ‖C v*doubledCleanInput d L-
      doubledCleanInput d L*NormedSpace.exp (visitTime (t : ℝ) r v • hs.get v.origin)‖ ≤ _
    rw [hg]
    exact hh
  have ht := placement_envelope_original_simulation d L a b k upper hnonneg hsound
    c t delta hc hd A B hA hB hAnorm hBnorm C (fun _ => 13*(eta : ℝ)/16) hu he
  refine ⟨ht.1,ht.2.1,?_⟩
  rw [nativeOriginalInputProgram_matrix]
  have hlen : visits.length=r*(2*(latticeSourceSeq d L R).length*5^k) := by
    simp only [visits,chronologicalVisits,List.length_reverse,originalVisits_length,
      hs,actualSources_length_labels]
  have hterr : ‖(placementCXMatrix d L)ᴴ*globalChronologicalMatrix visits C*
      placementCXMatrix d L*originalCleanInput d L-
      originalCleanInput d L*NormedSpace.exp ((t : ℝ) •
        ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤
      2*(delta : ℝ)/3+(visits.map (fun _ => 13*(eta : ℝ)/16)).sum := ht.2.2
  rw [List.map_const',List.sum_replicate,nsmul_eq_mul,hlen] at hterr
  exact hterr

#print axioms nativeSourceProgram_finite_error
#print axioms nativeFiniteVisitProgram
#print axioms nativeFiniteWord
#print axioms selectedNative_flatMap_matrix
#print axioms nativePlacementWord
#print axioms nativePlacementWord_matrix
#print axioms nativeOriginalInputProgram
#print axioms nativeOriginalInputProgram_matrix
#print axioms nativeFamily_envelope_original_simulation
end TrotterLongRangeResearch
