import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeSelectedNativeVisit
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeFiniteProviderWord
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLatticeProviderInputs

/-! Dispatch actual local native words by retained original source labels.
Only local line-nearest/full-matrix certificates are inputs. The physical
program, its unitary/clean properties, and its source orientation are derived. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist latticeL1Distance)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def firstPositiveAxis {d L : ℕ} (x y : LatticeSite d L)
    (h : FirstPositive (latticeDisplacement x y)) : Fin d := Classical.choose h

theorem firstPositiveAxis_lt {d L : ℕ} (x y : LatticeSite d L)
    (h : FirstPositive (latticeDisplacement x y)) :
    (x (firstPositiveAxis x y h)).val < (y (firstPositiveAxis x y h)).val := by
  have hh := (Classical.choose_spec h).1
  change 0 < ((y (firstPositiveAxis x y h)).val : ℤ)-
    ((x (firstPositiveAxis x y h)).val : ℤ) at hh
  exact_mod_cast (sub_pos.mp hh)

theorem firstPositiveAxis_before {d L : ℕ} (x y : LatticeSite d L)
    (h : FirstPositive (latticeDisplacement x y)) (i : Fin d)
    (hi : i < firstPositiveAxis x y h) : x i=y i := by
  have hh := (Classical.choose_spec h).2 i hi
  change ((y i).val : ℤ)-((x i).val : ℤ)=0 at hh
  apply Fin.ext
  exact_mod_cast (sub_eq_zero.mp hh).symm

/-- Certificates concern the concrete local native word, not a global visit. -/
def NativeLocalSourceCertificate {V : Type}
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : V → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : V × V → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (lab : PhysicalLabel V) (q : ℚ) (η : ℝ) : Prop :=
  match lab with
  | .inl x =>
    (∀ g ∈ one x q, selectedNativeLineNearest g) ∧
      ‖selectedNativeWordMatrix (one x q)-helperFirstLift
        (relabelGate onsiteConfigEquiv (NormedSpace.exp ((q : ℝ) • ((-Complex.I) • A x))))‖ ≤ η
  | .inr e =>
    (∀ g ∈ pair e q, selectedNativeLineNearest g) ∧
      ‖selectedNativeWordMatrix (pair e q)-helperFirstLift
        (relabelGate pairConfigEquiv (NormedSpace.exp ((q : ℝ) • ((-Complex.I) • B e))))‖ ≤ η

def nativeLocalSourceNorm {V : Type}
    (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (B : V × V → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : PhysicalLabel V → ℝ
  | .inl x => ‖(-Complex.I) • A x‖
  | .inr e => ‖(-Complex.I) • B e‖

/-- The pair axis is selected from the complete FirstPositive witness, so
all earlier coordinates agree, matching the first-different-axis convention. -/
def nativeSourceProgram {d L : ℕ} (R : ℕ) (hdim : 0 < d)
    (one : LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (lab : PhysicalLabel (LatticeSite d L)) (hlab : lab ∈ latticeSourceSeq d L R)
    (q : ℚ) : List (SelectedNativeInstruction (LatticeSite d (2*L))) :=
  match lab, hlab with
  | .inl x, _ => doubledNativeOnsiteProgram x ⟨0,hdim⟩ (one x q)
  | .inr e, he =>
    let hp := ((latticeSourceSeq_pair R e.1 e.2).mp he).1
    doubledNativePairProgram e.1 e.2 (firstPositiveAxis e.1 e.2 hp)
      (firstPositiveAxis_lt e.1 e.2 hp) (pair e q)

theorem nativeSourceProgram_unitary {d L : ℕ} (R : ℕ) (hdim : 0 < d)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (lab : PhysicalLabel (LatticeSite d L)) (hlab : lab ∈ latticeSourceSeq d L R)
    (q : ℚ) (η : ℝ) (hlocal : NativeLocalSourceCertificate A B one pair lab q η) :
    physicalFin2BoolRelabel (selectedNativeWordMatrix
      (nativeSourceProgram R hdim one pair lab hlab q)) ∈
      Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ := by
  cases lab with
  | inl x => exact doubledNativeOnsite_unitary x ⟨0,hdim⟩ (one x q) hlocal.1
  | inr e => exact doubledNativePair_unitary _ _ _ _ (pair e q) hlocal.1

theorem nativeSourceProgram_nearest {d L : ℕ} (R : ℕ) (hdim : 0 < d)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (lab : PhysicalLabel (LatticeSite d L)) (hlab : lab ∈ latticeSourceSeq d L R)
    (q : ℚ) (η : ℝ) (hlocal : NativeLocalSourceCertificate A B one pair lab q η) :
    ∀ g ∈ nativeSourceProgram R hdim one pair lab hlab q,
      selectedNativeNearest (fun a b => latticeL1Distance a b=1) g := by
  cases lab with
  | inl x => exact doubledNativeOnsite_nearest x ⟨0,hdim⟩ (one x q) hlocal.1
  | inr e => exact doubledNativePair_nearest _ _ _ _ (pair e q) hlocal.1

private theorem native_negI_skew {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) : ((-Complex.I) • A)ᴴ= -((-Complex.I) • A) := by
  simp [Matrix.conjTranspose_smul,hA.eq]

/-- Real source time theta is compared with the finite request q, with the
local source norm (not a caller-supplied global error) paying the difference. -/
theorem nativeSourceProgram_timed_error {d L : ℕ} (R : ℕ) (hdim : 0 < d)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hA : ∀ x, (A x).IsHermitian)
    (hB : ∀ e ∈ pairSeq d L R, (B e).IsHermitian)
    (one : LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (lab : PhysicalLabel (LatticeSite d L)) (hlab : lab ∈ latticeSourceSeq d L R)
    (q : ℚ) (theta η : ℝ) (hlocal : NativeLocalSourceCertificate A B one pair lab q η) :
    ‖physicalFin2BoolRelabel (selectedNativeWordMatrix
        (nativeSourceProgram R hdim one pair lab hlab q))*doubledCleanInput d L-
      doubledCleanInput d L*NormedSpace.exp (theta • physicalLabelGenerator A B lab)‖ ≤
        η+|(q : ℝ)-theta| * nativeLocalSourceNorm A B lab := by
  cases lab with
  | inl x =>
    have hh := doubledNativeOnsite_timed_error x ⟨0,hdim⟩ (one x q)
      ((-Complex.I) • A x) (native_negI_skew _ (hA x)) (q : ℝ) theta η hlocal.2
    simpa only [nativeSourceProgram,physicalLabelGenerator,onsiteHamiltonianSource,
      embedOneQubit_smul,nativeLocalSourceNorm] using hh
  | inr e =>
    have hp := (latticeSourceSeq_pair R e.1 e.2).mp hlab
    have he : e ∈ pairSeq d L R := (mem_pairSeq R e.1 e.2).mpr hp
    have hh := doubledNativePair_timed_error e.1 e.2 (firstPositiveAxis e.1 e.2 hp.1)
      (firstPositiveAxis_lt e.1 e.2 hp.1) (pair e q)
      ((-Complex.I) • B e) (native_negI_skew _ (hB e he)) (q : ℝ) theta η hlocal.2
    simpa only [nativeSourceProgram,physicalLabelGenerator,pairHamiltonianSource,
      embedTwoQubit_smul,nativeLocalSourceNorm] using hh

theorem nativeLocalSourceNorm_le {d L : ℕ} (R a b : ℕ) (hR : R ≤ L-1)
    (c : ℝ) (hc : 0 ≤ c)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hAnorm : ∀ x, ‖A x‖ ≤ c)
    (hBnorm : ∀ e ∈ pairSeq d L (L-1),
      ‖B e‖ ≤ c*rationalDecay (latticeDist e.1 e.2+1) a b)
    (lab : PhysicalLabel (LatticeSite d L)) (hlab : lab ∈ latticeSourceSeq d L R) :
    nativeLocalSourceNorm A B lab ≤ c := by
  cases lab with
  | inl x => simpa only [nativeLocalSourceNorm,norm_smul,norm_neg,Complex.norm_I,one_mul] using hAnorm x
  | inr e =>
    have hp := (latticeSourceSeq_pair R e.1 e.2).mp hlab
    have he : e ∈ pairSeq d L (L-1) :=
      (mem_pairSeq (L-1) e.1 e.2).mpr ⟨hp.1,hp.2.trans hR⟩
    have hh := (hBnorm e he).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (rationalDecay_le_one (latticeDist e.1 e.2+1) a b (by omega)) hc)
    simpa only [nativeLocalSourceNorm,norm_smul,norm_neg,Complex.norm_I,one_mul] using hh

theorem actualSources_length_labels (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ((actualLatticeSources d L R A B).map Prod.snd).length=(latticeSourceSeq d L R).length := by
  rw [← physicalLabelGenerator_latticeSourceSeq,List.length_map]

def nativeVisitSourceLabel (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (v : SuzukiVisit ((actualLatticeSources d L R A B).map Prod.snd).length) :
    PhysicalLabel (LatticeSite d L) :=
  (latticeSourceSeq d L R).get (Fin.cast (actualSources_length_labels d L R A B) v.origin)

theorem nativeVisitSourceLabel_mem (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (v : SuzukiVisit ((actualLatticeSources d L R A B).map Prod.snd).length) :
    nativeVisitSourceLabel d L R A B v ∈ latticeSourceSeq d L R := List.get_mem _ _

theorem nativeVisitSourceLabel_generator (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (v : SuzukiVisit ((actualLatticeSources d L R A B).map Prod.snd).length) :
    ((actualLatticeSources d L R A B).map Prod.snd).get v.origin=
      physicalLabelGenerator A B (nativeVisitSourceLabel d L R A B v) := by
  have hget {S T : Type} (labels : List S) (f : S → T) (hs : List T)
      (h : labels.map f=hs) (i : Fin hs.length) :
      hs.get i=f (labels.get (Fin.cast (by rw [← h,List.length_map]) i)) := by
    subst hs
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  exact hget _ _ _ (physicalLabelGenerator_latticeSourceSeq d L R A B) v.origin

#print axioms firstPositiveAxis
#print axioms firstPositiveAxis_lt
#print axioms firstPositiveAxis_before
#print axioms NativeLocalSourceCertificate
#print axioms nativeLocalSourceNorm
#print axioms nativeSourceProgram
#print axioms nativeSourceProgram_unitary
#print axioms nativeSourceProgram_nearest
#print axioms nativeSourceProgram_timed_error
#print axioms nativeLocalSourceNorm_le
#print axioms actualSources_length_labels
#print axioms nativeVisitSourceLabel
#print axioms nativeVisitSourceLabel_mem
#print axioms nativeVisitSourceLabel_generator
end TrotterLongRangeResearch
