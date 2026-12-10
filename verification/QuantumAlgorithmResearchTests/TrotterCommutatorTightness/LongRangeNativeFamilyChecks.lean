import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangePositiveNativeCertificate
import QuantumAlgorithmResearchTests.TrotterCommutatorTightness.LongRangeInputPlacementChecks

/-! Independent full-type consumption of the positive-time original-H
certificate, plus zero-source executions which retain their actual routes. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist latticeL1Distance)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- The implementation input is only the selected positive LOCAL certificate.
The output names the actual original-input list directly, not a free C matrix. -/
theorem nativeFamilyCheck_full_certificate
    (d L a b k : ℕ) (hdim : 0<d) (upper : ℕ → ℚ)
    (hu0 : ∀ n, 0<n → 0≤upper n)
    (hu1 : ∀ n, 0<n → rationalDecay n a b ≤ (upper n : ℝ))
    (c t delta : ℚ) (hc : 0≤c) (hd : 0<delta)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ x, (A x).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L (L-1), (B e).IsHermitian)
    (hnA : ∀ x, ‖A x‖ ≤ (c : ℝ))
    (hnB : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ (c : ℝ)*rationalDecay (latticeDist e.1 e.2+1) a b)
    (positiveOne : LatticeSite d L → ℚ → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (positivePair : LatticeSite d L × LatticeSite d L → ℚ → ℚ →
      List (SelectedNativeInstruction (Fin 3))) :
    let R := envelopeLatticeCutoff d L upper c t delta
    let r := envelopeLatticeSegments d L R k upper c t delta
    let N := r*(2*(latticeSourceSeq d L R).length*5^k)
    let eta := delta/(3*(N : ℚ))
    let one := fun x q => canonicalSelectedNativeWord (positiveOne x) q (eta/2)
    let pair := fun e q => canonicalSelectedNativeWord (positivePair e) q (eta/2)
    let program := nativeOriginalInputProgram d L R hdim A B one pair k r c t eta
    (∀ lab ∈ latticeSourceSeq d L R,
      PositiveNativeSourceContract A B positiveOne positivePair lab (eta/2)) →
    R ≤ L-1 ∧ 0<r ∧
      physicalFin2BoolRelabel (selectedNativeWordMatrix program) ∈
        Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ ∧
      (∀ g ∈ program, selectedNativeNearest (fun x y => latticeL1Distance x y=1) g) ∧
      ‖physicalFin2BoolRelabel (selectedNativeWordMatrix program)*originalCleanInput d L-
        originalCleanInput d L*NormedSpace.exp ((t : ℝ) •
          ((actualLatticeSources d L (L-1) A B).map Prod.snd).sum)‖ ≤ 15*(delta : ℝ)/16 ∧
      program.length=2*(nativePlacementWord d L).length+
        nativeFiniteLocalLengthSum d L R A B one pair k r c t eta+
          (24*pairRoutingSum d L R+12*(pairSeq d L R).length)*5^k*r :=
  positiveNative_envelope_original_certificate d L a b k hdim upper hu0 hu1
    c t delta hc hd A B hA hB hnA hnB positiveOne positivePair

def nativeFamilyCheck_zeroA (d L : ℕ) :
    LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ := fun _ => 0

def nativeFamilyCheck_zeroB (d L : ℕ) :
    LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun _ => 0

def nativeFamilyCheck_emptyOne (d L : ℕ) :
    LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)) := fun _ _ => []

def nativeFamilyCheck_emptyPair (d L : ℕ) :
    LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3)) := fun _ _ => []

def nativeFamilyCheck_twoZeroProgram : List (SelectedNativeInstruction (LatticeSite 1 4)) :=
  nativeOriginalInputProgram 1 2 1 (by decide) (nativeFamilyCheck_zeroA 1 2)
    (nativeFamilyCheck_zeroB 1 2) (nativeFamilyCheck_emptyOne 1 2) (nativeFamilyCheck_emptyPair 1 2)
    0 1 1 0 1

theorem nativeFamilyCheck_twoZero_six_visits :
    (chronologicalVisits ((actualLatticeSources 1 2 1 (nativeFamilyCheck_zeroA 1 2)
      (nativeFamilyCheck_zeroB 1 2)).map Prod.snd).length 0 1).length=6 := by
  rw [chronologicalVisits,List.length_reverse,originalVisits_length,actualSources_length_labels]
  have hpair : (pairSeq 1 2 1).length=1 := by
    have hh := pairSeq_length_closed 1 2 1 (by decide)
    norm_num at hh
    omega
  rw [latticeSourceSeq_length,hpair]
  norm_num

theorem nativeFamilyCheck_twoZero_core_length :
    (nativeFiniteWord 1 2 1 (by decide) (nativeFamilyCheck_zeroA 1 2)
      (nativeFamilyCheck_zeroB 1 2) (nativeFamilyCheck_emptyOne 1 2) (nativeFamilyCheck_emptyPair 1 2)
      0 1 1 0 1).length=12 := by
  rw [nativeFiniteWord_length,doubledCXVisitCharge_two_site]
  have hlocal (lab : PhysicalLabel (LatticeSite 1 2)) (q : ℚ) :
      nativeLocalSourceLength (nativeFamilyCheck_emptyOne 1 2) (nativeFamilyCheck_emptyPair 1 2)
        lab q=0 := by cases lab <;> rfl
  simp only [nativeFiniteLocalLengthSum,hlocal,List.sum_map_zero,Nat.zero_add]

theorem nativeFamilyCheck_twoZero_length : nativeFamilyCheck_twoZeroProgram.length=18 := by
  rw [nativeFamilyCheck_twoZeroProgram,nativeOriginalInputProgram_length,nativeFamilyCheck_twoZero_core_length]
  have henc : (nativePlacementWord 1 2).length=3 := by decide
  rw [henc]

private theorem nativeFamilyCheck_emptyLocal_matrix {d L : ℕ} (R : ℕ) (hdim : 0<d)
    (lab : PhysicalLabel (LatticeSite d L)) (hlab : lab ∈ latticeSourceSeq d L R) (q : ℚ) :
    physicalFin2BoolRelabel (selectedNativeWordMatrix
      (nativeSourceProgram R hdim (nativeFamilyCheck_emptyOne d L)
        (nativeFamilyCheck_emptyPair d L) lab hlab q))=1 := by
  cases lab with
  | inl x =>
    simp only [nativeSourceProgram,nativeFamilyCheck_emptyOne,doubledNativeOnsiteProgram,
      List.map_nil,selectedNativeWordMatrix,operation,physicalFin2BoolRelabel_one]
  | inr e =>
    dsimp only [nativeSourceProgram,nativeFamilyCheck_emptyPair,doubledNativePairProgram]
    rw [selectedRoutedProgram_matrix _ (fun z hz =>
      (doubledVisitPrefixEdges_adjacent _ _ _ _ z hz).2)]
    simp only [selectedNativeWordMatrix,operation,embedSelected_one,physicalFin2BoolRelabel_one]

/-- Complete ambient identity: the paid zero-local routes cancel without
requiring any intermediate auxiliary reset or discarding output rows. -/
theorem nativeFamilyCheck_emptyWords_matrix (d L R : ℕ) (hdim : 0<d)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k r : ℕ) (c t eta : ℚ) :
    physicalFin2BoolRelabel (selectedNativeWordMatrix
      (nativeOriginalInputProgram d L R hdim A B (nativeFamilyCheck_emptyOne d L)
        (nativeFamilyCheck_emptyPair d L) k r c t eta))=1 := by
  rw [nativeOriginalInputProgram_matrix]
  have hcore :
      globalChronologicalMatrix
        (chronologicalVisits ((actualLatticeSources d L R A B).map Prod.snd).length k r)
        (fun v => physicalFin2BoolRelabel (selectedNativeWordMatrix
          (nativeFiniteVisitProgram d L R hdim A B (nativeFamilyCheck_emptyOne d L)
            (nativeFamilyCheck_emptyPair d L) k r c t eta v)))=1 := by
    simp only [nativeFiniteVisitProgram,nativeFamilyCheck_emptyLocal_matrix,
      globalChronologicalMatrix,List.map_const',List.prod_replicate,one_pow]
  rw [hcore,mul_one]
  simpa only [Matrix.star_eq_conjTranspose] using! (placementCXMatrix_unitary d L).1

theorem nativeFamilyCheck_twoZero_matrix :
    physicalFin2BoolRelabel (selectedNativeWordMatrix nativeFamilyCheck_twoZeroProgram)=1 :=
  nativeFamilyCheck_emptyWords_matrix 1 2 1 (by decide) _ _ 0 1 1 0 1

theorem nativeFamilyCheck_twoZero_nonempty : nativeFamilyCheck_twoZeroProgram≠[] := by
  intro h
  have hlen := nativeFamilyCheck_twoZero_length
  rw [h,List.length_nil] at hlen
  omega

private theorem nativeFamilyCheck_no_labels (R : ℕ) : latticeSourceSeq 1 0 R=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro lab _
  cases lab with
  | inl x => exact Fin.elim0 (x 0)
  | inr e => exact Fin.elim0 (e.1 0)

/-- Empty lattice, rather than zero time: no source visits or placement gates
exist, independently of the requested local family or precision value. -/
theorem nativeFamilyCheck_empty_program (R k r : ℕ)
    (A : LatticeSite 1 0 → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite 1 0 × LatticeSite 1 0 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite 1 0 → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite 1 0 × LatticeSite 1 0 → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (c t eta : ℚ) : nativeOriginalInputProgram 1 0 R (by decide) A B one pair k r c t eta=[] := by
  have hlen : ((actualLatticeSources 1 0 R A B).map Prod.snd).length=0 := by
    rw [actualSources_length_labels,nativeFamilyCheck_no_labels,List.length_nil]
  have hcore : nativeFiniteWord 1 0 R (by decide) A B one pair k r c t eta=[] := by
    simp [nativeFiniteWord,chronologicalVisits,originalVisits,hlen]
  have henc : nativePlacementWord 1 0=[] := by
    change (placementCXWord 1 0).map Sum.inr=[]
    rw [placementCheck_empty 0,List.map_nil]
  simp only [nativeOriginalInputProgram,henc,hcore,List.nil_append,selectedNativeAdjointWord,
    List.reverse_nil,List.map_nil]

theorem nativeFamilyCheck_auto_empty (k : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ)
    (A : LatticeSite 1 0 → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite 1 0 × LatticeSite 1 0 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (positiveOne : LatticeSite 1 0 → ℚ → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (positivePair : LatticeSite 1 0 × LatticeSite 1 0 → ℚ → ℚ →
      List (SelectedNativeInstruction (Fin 3))) :
    let R := envelopeLatticeCutoff 1 0 upper c t delta
    let r := envelopeLatticeSegments 1 0 R k upper c t delta
    let N := r*(2*(latticeSourceSeq 1 0 R).length*5^k)
    N=0 ∧ positiveNativeEnvelopeProgram 1 0 k (by decide) upper c t delta A B positiveOne positivePair=[] := by
  intro R r N
  constructor
  · simp only [N,nativeFamilyCheck_no_labels,List.length_nil,Nat.mul_zero,Nat.zero_mul]
  · exact nativeFamilyCheck_empty_program R k r A B _ _ c t _

theorem nativeFamilyCheck_auto_empty_matrix (k : ℕ) (upper : ℕ → ℚ) (c t delta : ℚ)
    (A : LatticeSite 1 0 → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite 1 0 × LatticeSite 1 0 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (positiveOne : LatticeSite 1 0 → ℚ → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (positivePair : LatticeSite 1 0 × LatticeSite 1 0 → ℚ → ℚ →
      List (SelectedNativeInstruction (Fin 3))) :
    physicalFin2BoolRelabel (selectedNativeWordMatrix
      (positiveNativeEnvelopeProgram 1 0 k (by decide) upper c t delta A B positiveOne positivePair))=1 := by
  rw [(nativeFamilyCheck_auto_empty k upper c t delta A B positiveOne positivePair).2]
  exact physicalFin2BoolRelabel_one

#print axioms nativeFamilyCheck_full_certificate
#print axioms nativeFamilyCheck_twoZero_six_visits
#print axioms nativeFamilyCheck_twoZero_core_length
#print axioms nativeFamilyCheck_twoZero_length
#print axioms nativeFamilyCheck_emptyWords_matrix
#print axioms nativeFamilyCheck_twoZero_matrix
#print axioms nativeFamilyCheck_twoZero_nonempty
#print axioms nativeFamilyCheck_empty_program
#print axioms nativeFamilyCheck_auto_empty
#print axioms nativeFamilyCheck_auto_empty_matrix
end TrotterLongRangeResearch
