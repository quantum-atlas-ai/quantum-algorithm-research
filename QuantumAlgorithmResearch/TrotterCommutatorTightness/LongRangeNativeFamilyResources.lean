import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeFamilySimulation

/-! Nearest-neighbor legality, unitarity and exact instruction charges for
the same actual flattened program used by the original-input simulator.
Routing is charged even when a selected local request has an empty word. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeL1Distance)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem selectedNativeAdjointWord_nearest_relation {P : Type} (R : P → P → Prop)
    (word : List (SelectedNativeInstruction P))
    (hw : ∀ g ∈ word, selectedNativeNearest R g) :
    ∀ g ∈ selectedNativeAdjointWord word, selectedNativeNearest R g := by
  intro g hg
  change g ∈ word.reverse.map selectedNativeAdjointInstruction at hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  have hh := hw f (List.mem_reverse.mp hf)
  cases f <;> exact hh

theorem nativePlacementWord_nearest (d L : ℕ) :
    ∀ g ∈ nativePlacementWord d L,
      selectedNativeNearest (fun a b => latticeL1Distance a b=1) g := by
  apply selectedRouteCXProgram_nearest _
    (fun a b hab => by simpa only [latticeL1Distance,Nat.dist_comm] using hab)
  exact placementEdges_adjacent d L

theorem nativePlacementWord_length (d L : ℕ) :
    (nativePlacementWord d L).length=3*(placementEdges d L).length := by
  simp only [nativePlacementWord,selectedRouteCXProgram,List.length_map,routeCXWord_length]

def nativeLocalSourceLength {V : Type}
    (one : V → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : V × V → ℚ → List (SelectedNativeInstruction (Fin 3))) :
    PhysicalLabel V → ℚ → ℕ
  | .inl x, q => (one x q).length
  | .inr e, q => (pair e q).length

/-- The subtraction form is valid for genuine pair sources because their
positive coordinate forces a nonzero logical distance. -/
theorem doubledLabelRouteCX_pair_sub {d L R : ℕ}
    (e : LatticeSite d L × LatticeSite d L)
    (he : Sum.inr e ∈ latticeSourceSeq d L R) :
    doubledLabelRouteCX (Sum.inr e)=12*latticeL1Distance e.1 e.2-6 := by
  have hp := ((latticeSourceSeq_pair R e.1 e.2).mp he).1
  have hd := doubled_neighbor_distance e.1 e.2 (firstPositiveAxis e.1 e.2 hp)
    (firstPositiveAxis_lt e.1 e.2 hp)
  change 12*(latticeL1Distance e.1 e.2-1)+6=12*latticeL1Distance e.1 e.2-6
  omega

theorem nativeSourceProgram_length {d L : ℕ} (R : ℕ) (hdim : 0<d)
    (one : LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (lab : PhysicalLabel (LatticeSite d L)) (hlab : lab ∈ latticeSourceSeq d L R) (q : ℚ) :
    (nativeSourceProgram R hdim one pair lab hlab q).length=
      nativeLocalSourceLength one pair lab q+doubledLabelRouteCX lab := by
  cases lab with
  | inl x =>
    simp only [nativeSourceProgram,doubledNativeOnsiteProgram,List.length_map,
      nativeLocalSourceLength,doubledLabelRouteCX,Nat.add_zero]
  | inr e =>
    have hp := ((latticeSourceSeq_pair R e.1 e.2).mp hlab).1
    have hl := doubledNativePairProgram_length e.1 e.2 (firstPositiveAxis e.1 e.2 hp)
      (firstPositiveAxis_lt e.1 e.2 hp) (pair e q)
    have hd := doubled_neighbor_distance e.1 e.2 (firstPositiveAxis e.1 e.2 hp)
      (firstPositiveAxis_lt e.1 e.2 hp)
    change (doubledNativePairProgram e.1 e.2 (firstPositiveAxis e.1 e.2 hp)
      (firstPositiveAxis_lt e.1 e.2 hp) (pair e q)).length=
        (pair e q).length+(12*(latticeL1Distance e.1 e.2-1)+6)
    omega

private theorem nativeResources_sum_fin_cast {m n : ℕ} (h : m=n) (f : Fin n → ℕ) :
    (∑ i : Fin m, f (Fin.cast h i))=∑ i : Fin n, f i := by
  cases h
  rfl

/-- Charges retain every original occurrence and source position, even when
different sources happen to have equal matrices or the request time is zero. -/
theorem nativeVisitSource_route_sum (d L R k r : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ((chronologicalVisits ((actualLatticeSources d L R A B).map Prod.snd).length k r).map
      (fun v => doubledLabelRouteCX (nativeVisitSourceLabel d L R A B v))).sum=
      doubledCXVisitCharge d L R k r := by
  simp only [nativeVisitSourceLabel]
  rw [chronologicalVisits_weight_sum
    ((actualLatticeSources d L R A B).map Prod.snd).length k r
    (fun i => doubledLabelRouteCX ((latticeSourceSeq d L R).get
      (Fin.cast (actualSources_length_labels d L R A B) i)))]
  rw [nativeResources_sum_fin_cast (actualSources_length_labels d L R A B)
    (fun i => doubledLabelRouteCX ((latticeSourceSeq d L R).get i)),
    doubledCXVisitCharge,originalVisits_weight_sum (latticeSourceSeq d L R).length k r
      (fun i => doubledLabelRouteCX ((latticeSourceSeq d L R).get i))]

def nativeFiniteLocalLengthSum (d L R : ℕ)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (k r : ℕ) (c t eta : ℚ) : ℕ :=
  ((chronologicalVisits ((actualLatticeSources d L R A B).map Prod.snd).length k r).map
    (fun v => nativeLocalSourceLength one pair (nativeVisitSourceLabel d L R A B v)
      (finiteProviderTime k r c t eta v))).sum

section Family
variable (d L R : ℕ) (hdim : 0<d)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : LatticeSite d L × LatticeSite d L → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (one : LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 2)))
    (pair : LatticeSite d L × LatticeSite d L → ℚ → List (SelectedNativeInstruction (Fin 3)))
    (k r : ℕ) (c t eta : ℚ)

theorem nativeFiniteWord_nearest (η : ℝ)
    (hlocal : ∀ v ∈ chronologicalVisits ((actualLatticeSources d L R A B).map Prod.snd).length k r,
      NativeLocalSourceCertificate A B one pair (nativeVisitSourceLabel d L R A B v)
        (finiteProviderTime k r c t eta v) η) :
    ∀ g ∈ nativeFiniteWord d L R hdim A B one pair k r c t eta,
      selectedNativeNearest (fun a b => latticeL1Distance a b=1) g := by
  intro g hg
  obtain ⟨v,hv,hg⟩ := List.mem_flatMap.mp hg
  exact nativeSourceProgram_nearest R hdim A B one pair _
    (nativeVisitSourceLabel_mem d L R A B v) _ η (hlocal v hv) g hg

theorem nativeFiniteWord_unitary (η : ℝ)
    (hlocal : ∀ v ∈ chronologicalVisits ((actualLatticeSources d L R A B).map Prod.snd).length k r,
      NativeLocalSourceCertificate A B one pair (nativeVisitSourceLabel d L R A B v)
        (finiteProviderTime k r c t eta v) η) :
    physicalFin2BoolRelabel (selectedNativeWordMatrix
      (nativeFiniteWord d L R hdim A B one pair k r c t eta)) ∈
        Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ := by
  rw [nativeFiniteWord,selectedNative_flatMap_matrix]
  apply globalChronologicalMatrix_unitary
  intro v hv
  exact nativeSourceProgram_unitary R hdim A B one pair _
    (nativeVisitSourceLabel_mem d L R A B v) _ η (hlocal v hv)

theorem nativeOriginalInputProgram_nearest (η : ℝ)
    (hlocal : ∀ v ∈ chronologicalVisits ((actualLatticeSources d L R A B).map Prod.snd).length k r,
      NativeLocalSourceCertificate A B one pair (nativeVisitSourceLabel d L R A B v)
        (finiteProviderTime k r c t eta v) η) :
    ∀ g ∈ nativeOriginalInputProgram d L R hdim A B one pair k r c t eta,
      selectedNativeNearest (fun a b => latticeL1Distance a b=1) g := by
  intro g hg
  simp only [nativeOriginalInputProgram,List.mem_append] at hg
  rcases hg with (he | hf) | hd
  · exact nativePlacementWord_nearest d L g he
  · exact nativeFiniteWord_nearest d L R hdim A B one pair k r c t eta η hlocal g hf
  · exact selectedNativeAdjointWord_nearest_relation _ _ (nativePlacementWord_nearest d L) g hd

theorem nativeOriginalInputProgram_unitary (η : ℝ)
    (hlocal : ∀ v ∈ chronologicalVisits ((actualLatticeSources d L R A B).map Prod.snd).length k r,
      NativeLocalSourceCertificate A B one pair (nativeVisitSourceLabel d L R A B v)
        (finiteProviderTime k r c t eta v) η) :
    physicalFin2BoolRelabel (selectedNativeWordMatrix
      (nativeOriginalInputProgram d L R hdim A B one pair k r c t eta)) ∈
        Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ := by
  rw [nativeOriginalInputProgram_matrix]
  have hd : (placementCXMatrix d L)ᴴ ∈ Matrix.unitaryGroup (LatticeSite d (2*L) → Bool) ℂ := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem (placementCXMatrix_unitary d L)
  have hf := nativeFiniteWord_unitary d L R hdim A B one pair k r c t eta η hlocal
  rw [nativeFiniteWord,selectedNative_flatMap_matrix] at hf
  exact mul_mem (mul_mem hd hf) (placementCXMatrix_unitary d L)

theorem nativeFiniteWord_length :
    (nativeFiniteWord d L R hdim A B one pair k r c t eta).length=
      nativeFiniteLocalLengthSum d L R A B one pair k r c t eta+doubledCXVisitCharge d L R k r := by
  rw [nativeFiniteWord,List.length_flatMap]
  have he :
      ((chronologicalVisits ((actualLatticeSources d L R A B).map Prod.snd).length k r).map
        (fun v => (nativeFiniteVisitProgram d L R hdim A B one pair k r c t eta v).length))=
      ((chronologicalVisits ((actualLatticeSources d L R A B).map Prod.snd).length k r).map
        (fun v => nativeLocalSourceLength one pair (nativeVisitSourceLabel d L R A B v)
          (finiteProviderTime k r c t eta v)+
            doubledLabelRouteCX (nativeVisitSourceLabel d L R A B v))) := by
    apply List.map_congr_left
    intro v _
    exact nativeSourceProgram_length R hdim one pair _
      (nativeVisitSourceLabel_mem d L R A B v) _
  rw [he,List.sum_map_add,nativeVisitSource_route_sum]
  rfl

theorem nativeFiniteWord_length_closed :
    (nativeFiniteWord d L R hdim A B one pair k r c t eta).length=
      nativeFiniteLocalLengthSum d L R A B one pair k r c t eta+
        (24*pairRoutingSum d L R+12*(pairSeq d L R).length)*5^k*r := by
  rw [nativeFiniteWord_length,doubledCXVisitCharge_eq]

theorem nativeOriginalInputProgram_length :
    (nativeOriginalInputProgram d L R hdim A B one pair k r c t eta).length=
      2*(nativePlacementWord d L).length+
        (nativeFiniteWord d L R hdim A B one pair k r c t eta).length := by
  simp only [nativeOriginalInputProgram,List.length_append,selectedNativeAdjointWord_length]
  omega

theorem nativeOriginalInputProgram_length_closed :
    (nativeOriginalInputProgram d L R hdim A B one pair k r c t eta).length=
      2*(nativePlacementWord d L).length+
        nativeFiniteLocalLengthSum d L R A B one pair k r c t eta+
          (24*pairRoutingSum d L R+12*(pairSeq d L R).length)*5^k*r := by
  rw [nativeOriginalInputProgram_length,nativeFiniteWord_length_closed]
  omega
end Family

#print axioms selectedNativeAdjointWord_nearest_relation
#print axioms nativePlacementWord_nearest
#print axioms nativePlacementWord_length
#print axioms nativeLocalSourceLength
#print axioms doubledLabelRouteCX_pair_sub
#print axioms nativeSourceProgram_length
#print axioms nativeVisitSource_route_sum
#print axioms nativeFiniteLocalLengthSum
#print axioms nativeFiniteWord_nearest
#print axioms nativeFiniteWord_unitary
#print axioms nativeOriginalInputProgram_nearest
#print axioms nativeOriginalInputProgram_unitary
#print axioms nativeFiniteWord_length
#print axioms nativeFiniteWord_length_closed
#print axioms nativeOriginalInputProgram_length
#print axioms nativeOriginalInputProgram_length_closed
end TrotterLongRangeResearch
