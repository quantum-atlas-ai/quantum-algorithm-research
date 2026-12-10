import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeAddressXor
import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeAxisWords

/-! Full-space error accounting for the same actual transport word, middle
word, and whole inverse transport word. Local approximation bounds remain
explicit inputs until the actual numerical producer is connected. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

def nativeIntegerWord {n : ℕ} (word : List (SelectedNativeInstruction (Fin n))) :
    Matrix (Fin (2^n)) (Fin (2^n)) ℂ :=
  relabelGate (nativeBigEndianEquiv n) (selectedNativeWordMatrix word)

theorem nativeIntegerWord_append {n : ℕ} (xs ys : List (SelectedNativeInstruction (Fin n))) :
    nativeIntegerWord (xs++ys)=nativeIntegerWord ys*nativeIntegerWord xs := by
  rw [nativeIntegerWord,selectedNativeWordMatrix_append,CircuitRelabel.relabelGate_mul]
  rfl

theorem nativeIntegerWord_inverse {n : ℕ} (word : List (SelectedNativeInstruction (Fin n))) :
    nativeIntegerWord (selectedNativeAdjointWord word)=(nativeIntegerWord word)ᴴ := by
  rw [nativeIntegerWord,selectedNativeAdjointWord_matrix]
  rfl

theorem nativeIntegerWord_unitary {n : ℕ} (word : List (SelectedNativeInstruction (Fin n)))
    (valid : ∀ g ∈ word, selectedNativeValid g) :
    nativeIntegerWord word ∈ Matrix.unitaryGroup (Fin (2^n)) ℂ := by
  exact (relabelGate_mem_unitaryGroup _ _).mpr (selectedNativeWordMatrix_unitary word valid)

theorem nativeGrayFrameProduct_unitary {n : ℕ} (x y : Fin n → Fin 2) :
    nativeGrayFrameProduct x y ∈ Matrix.unitaryGroup (Fin (2^n)) ℂ :=
  signedTransport_unitary _ _ (nativeGrayPrefix_legal x y)

theorem nativeGrayMiddle_distinct {n : ℕ} (x y : Fin n → Fin 2) (hxy : x ≠ y) :
    nativeBigEndianEquiv n (nativeGrayEndpoint x y (nativeGrayPrefix x y)) ≠
      nativeBigEndianEquiv n y := by
  intro he
  apply nativeGrayPrefix_avoid x y hxy
  rw [← he,← nativeGrayTargets_end]
  exact signedTransportEnd_mem _ _

theorem nativeGrayMiddle_unitary {n : ℕ} (x y : Fin n → Fin 2) (hxy : x ≠ y)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    matrixFrameMatrix ⟨nativeBigEndianEquiv n (nativeGrayEndpoint x y (nativeGrayPrefix x y)),
      nativeBigEndianEquiv n y,A⟩ ∈ Matrix.unitaryGroup (Fin (2^n)) ℂ :=
  matrixFrameMatrix_unitary _ ⟨nativeGrayMiddle_distinct x y hxy,hA⟩

def nativeFrameActualWord {n : ℕ} (transport middle : List (SelectedNativeInstruction (Fin n))) :
    List (SelectedNativeInstruction (Fin n)) :=
  transport++middle++selectedNativeAdjointWord transport

theorem nativeFrameActualWord_matrix {n : ℕ}
    (transport middle : List (SelectedNativeInstruction (Fin n))) :
    nativeIntegerWord (nativeFrameActualWord transport middle)=
      (nativeIntegerWord transport)ᴴ*nativeIntegerWord middle*nativeIntegerWord transport := by
  simp only [nativeFrameActualWord,nativeIntegerWord_append,nativeIntegerWord_inverse,
    Matrix.mul_assoc]

theorem nativeFrameActualWord_length {n : ℕ}
    (transport middle : List (SelectedNativeInstruction (Fin n))) :
    (nativeFrameActualWord transport middle).length=2*transport.length+middle.length := by
  simp only [nativeFrameActualWord,List.length_append,selectedNativeAdjointWord_length]
  omega

theorem nativeFrameActualWord_nearest {n : ℕ}
    (transport middle : List (SelectedNativeInstruction (Fin n)))
    (ht : ∀ g ∈ transport, selectedNativeLineNearest g)
    (hm : ∀ g ∈ middle, selectedNativeLineNearest g) :
    ∀ g ∈ nativeFrameActualWord transport middle, selectedNativeLineNearest g := by
  intro g hg
  simp only [nativeFrameActualWord,List.mem_append] at hg
  rcases hg with (h|h)|h
  · exact ht g h
  · exact hm g h
  · exact selectedNativeAdjointWord_nearest _ ht g h

/-- Full-space bound for the very same actual word; no exact spectator fixing
is asserted for the approximate transport. -/
theorem nativeFrameActualWord_error {n : ℕ} (x y : Fin n → Fin 2) (hxy : x ≠ y)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (transport middle : List (SelectedNativeInstruction (Fin n))) (t u : ℝ)
    (ht : ∀ g ∈ transport, selectedNativeValid g)
    (hm : ∀ g ∈ middle, selectedNativeValid g)
    (htransport : ‖nativeIntegerWord transport-nativeGrayFrameProduct x y‖≤t)
    (hmiddle : ‖nativeIntegerWord middle-
      matrixFrameMatrix ⟨nativeBigEndianEquiv n (nativeGrayEndpoint x y (nativeGrayPrefix x y)),
        nativeBigEndianEquiv n y,A⟩‖≤u) :
    ‖nativeIntegerWord (nativeFrameActualWord transport middle)-
      matrixFrameMatrix ⟨nativeBigEndianEquiv n x,nativeBigEndianEquiv n y,A⟩‖≤2*t+u := by
  let S := nativeIntegerWord transport
  let C := nativeIntegerWord middle
  let R := nativeGrayFrameProduct x y
  let M := matrixFrameMatrix (⟨nativeBigEndianEquiv n (nativeGrayEndpoint x y (nativeGrayPrefix x y)),
      nativeBigEndianEquiv n y,A⟩ : MatrixFrame (2^n))
  have hS : S ∈ Matrix.unitaryGroup (Fin (2^n)) ℂ := nativeIntegerWord_unitary transport ht
  have hC : C ∈ Matrix.unitaryGroup (Fin (2^n)) ℂ := nativeIntegerWord_unitary middle hm
  have hR : R ∈ Matrix.unitaryGroup (Fin (2^n)) ℂ := nativeGrayFrameProduct_unitary x y
  have hSstar : Sᴴ ∈ Matrix.unitaryGroup (Fin (2^n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.star_eq_conjTranspose] using! hS.1
  have h1 := Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing.contractive_product_error C S C R
    (l2_norm_unitary_le_one hC) (l2_norm_unitary_le_one hR)
  have h2 := Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing.contractive_product_error Sᴴ (C*S) Rᴴ (C*R)
    (l2_norm_unitary_le_one hSstar) (l2_norm_unitary_le_one (mul_mem hC hR))
  have hstar : ‖Sᴴ-Rᴴ‖=‖S-R‖ := by
    rw [← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
  rw [hstar] at h2
  have hRstar : ‖Rᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]
    exact l2_norm_unitary_le_one hR
  have h3 : ‖Rᴴ*C*R-Rᴴ*M*R‖ ≤ u := by
    rw [← Matrix.sub_mul,← Matrix.mul_sub]
    exact (l2_norm_sandwich_le Rᴴ (C-M) R hRstar (l2_norm_unitary_le_one hR)).trans hmiddle
  have h4 := norm_sub_le_norm_sub_add_norm_sub (Sᴴ*C*S) (Rᴴ*C*R) (Rᴴ*M*R)
  have hfinal := nativeGrayFrameProduct_conjugation x y hxy A
  change Rᴴ*M*R=_ at hfinal
  rw [nativeFrameActualWord_matrix,← hfinal]
  change ‖Sᴴ*C*S-Rᴴ*M*R‖≤_
  simp only [sub_self,norm_zero,add_zero] at h1
  simp only [Matrix.mul_assoc] at h3 h4 ⊢
  linarith

#print axioms nativeIntegerWord
#print axioms nativeIntegerWord_append
#print axioms nativeIntegerWord_inverse
#print axioms nativeIntegerWord_unitary
#print axioms nativeGrayFrameProduct_unitary
#print axioms nativeGrayMiddle_distinct
#print axioms nativeGrayMiddle_unitary
#print axioms nativeFrameActualWord
#print axioms nativeFrameActualWord_matrix
#print axioms nativeFrameActualWord_length
#print axioms nativeFrameActualWord_nearest
#print axioms nativeFrameActualWord_error
end TrotterLongRangeResearch
