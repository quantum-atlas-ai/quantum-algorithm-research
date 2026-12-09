import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeFrameWordError

/-! Independent complete-type consumers of same-word frame error accounting.
The ideal local block A is not assumed unitary. Exact spectator restoration
is asserted for ideal conjugation or exact same-word cancellation only, never
for a general approximate transport. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open MatchingAugmentedSDP TriangleSpectralBound UPMMacroPreparation LocalMacroCompiler
open scoped Classical BigOperators Matrix.Norms.L2Operator

/-- Literal physical words and the actual big-endian relabeling appear in
both premises and conclusion. There is deliberately no unitary premise on A. -/
theorem nativeFrameWordCheck_error {n : ℕ} (x y : Fin n → Fin 2) (hxy : x≠y)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (transport middle : List (SelectedNativeInstruction (Fin n))) (t u : ℝ)
    (ht : ∀ g ∈ transport, selectedNativeValid g)
    (hm : ∀ g ∈ middle, selectedNativeValid g)
    (htransport : ‖relabelGate (nativeBigEndianEquiv n)
      (selectedNativeWordMatrix transport)-nativeGrayFrameProduct x y‖≤t)
    (hmiddle : ‖relabelGate (nativeBigEndianEquiv n) (selectedNativeWordMatrix middle)-
      matrixFrameMatrix ⟨nativeBigEndianEquiv n (nativeGrayEndpoint x y (nativeGrayPrefix x y)),
        nativeBigEndianEquiv n y,A⟩‖≤u) :
    ‖relabelGate (nativeBigEndianEquiv n)
        (selectedNativeWordMatrix (transport++middle++selectedNativeAdjointWord transport))-
      matrixFrameMatrix ⟨nativeBigEndianEquiv n x,nativeBigEndianEquiv n y,A⟩‖≤2*t+u :=
  nativeFrameActualWord_error x y hxy A transport middle t u ht hm htransport hmiddle

theorem nativeFrameWordCheck_matrix {n : ℕ}
    (transport middle : List (SelectedNativeInstruction (Fin n))) :
    relabelGate (nativeBigEndianEquiv n)
      (selectedNativeWordMatrix (transport++middle++selectedNativeAdjointWord transport))=
      (relabelGate (nativeBigEndianEquiv n) (selectedNativeWordMatrix transport))ᴴ*
      relabelGate (nativeBigEndianEquiv n) (selectedNativeWordMatrix middle)*
      relabelGate (nativeBigEndianEquiv n) (selectedNativeWordMatrix transport) :=
  nativeFrameActualWord_matrix transport middle

theorem nativeFrameWordCheck_inverse {n : ℕ}
    (transport : List (SelectedNativeInstruction (Fin n))) :
    relabelGate (nativeBigEndianEquiv n)
      (selectedNativeWordMatrix (selectedNativeAdjointWord transport))=
      (relabelGate (nativeBigEndianEquiv n) (selectedNativeWordMatrix transport))ᴴ :=
  nativeIntegerWord_inverse transport

theorem nativeFrameWordCheck_length {n : ℕ}
    (transport middle : List (SelectedNativeInstruction (Fin n))) :
    (transport++middle++selectedNativeAdjointWord transport).length=
      2*transport.length+middle.length :=
  nativeFrameActualWord_length transport middle

theorem nativeFrameWordCheck_nearest {n : ℕ}
    (transport middle : List (SelectedNativeInstruction (Fin n)))
    (ht : ∀ g ∈ transport, selectedNativeLineNearest g)
    (hm : ∀ g ∈ middle, selectedNativeLineNearest g) :
    ∀ g ∈ transport++middle++selectedNativeAdjointWord transport,
      selectedNativeLineNearest g :=
  nativeFrameActualWord_nearest transport middle ht hm

/-- The target is outside the ideal transport path; this is not an assertion
that an arbitrary approximate transport fixes that target exactly. -/
theorem nativeFrameWordCheck_targetAvoidance {n : ℕ} (x y : Fin n → Fin 2) (hxy : x≠y) :
    nativeBigEndianEquiv n y ∉ nativeBigEndianEquiv n x::
      nativeGrayTargets x y (nativeGrayPrefix x y) :=
  nativeGrayPrefix_avoid x y hxy

theorem nativeFrameWordCheck_middleDistinct {n : ℕ} (x y : Fin n → Fin 2) (hxy : x≠y) :
    nativeBigEndianEquiv n (nativeGrayEndpoint x y (nativeGrayPrefix x y))≠
      nativeBigEndianEquiv n y :=
  nativeGrayMiddle_distinct x y hxy

private theorem nativeFrameWordCheck_frameFixes {D : ℕ} (p q r : Fin D)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hrp : r≠p) (hrq : r≠q) :
    matrixFrameMatrix (⟨p,q,A⟩ : MatrixFrame D)*ᵥ Qatlib.Foundations.PureStateMath.Ket r=
      Qatlib.Foundations.PureStateMath.Ket r := by
  funext v
  have hcol : (matrixFrameMatrix (⟨p,q,A⟩ : MatrixFrame D)*ᵥ Qatlib.Foundations.PureStateMath.Ket r) v=
      matrixFrameMatrix (⟨p,q,A⟩ : MatrixFrame D) v r := by
    simp [Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
  rw [hcol,matrixFrameMatrix_entry]
  by_cases hvp : v=p
  · subst v
    simp [Qatlib.Foundations.PureStateMath.Ket,hrp,hrq,Ne.symm hrp]
  · by_cases hvq : v=q
    · subst v
      simp [Qatlib.Foundations.PureStateMath.Ket,hrp,hrq,Ne.symm hrq,hvp]
    · simp [Qatlib.Foundations.PureStateMath.Ket,hvp,hvq]

/-- Ideal full conjugation restores every basis vector outside the addressed
pair, even if that vector was moved during the intermediate transport. -/
theorem nativeFrameWordCheck_idealSpectator {n : ℕ} (x y : Fin n → Fin 2) (hxy : x≠y)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (r : Fin (2^n))
    (hrx : r≠nativeBigEndianEquiv n x) (hry : r≠nativeBigEndianEquiv n y) :
    ((nativeGrayFrameProduct x y)ᴴ*
      matrixFrameMatrix ⟨nativeBigEndianEquiv n (nativeGrayEndpoint x y (nativeGrayPrefix x y)),
        nativeBigEndianEquiv n y,A⟩*nativeGrayFrameProduct x y)*ᵥ Qatlib.Foundations.PureStateMath.Ket r=
      Qatlib.Foundations.PureStateMath.Ket r := by
  rw [nativeGrayFrameProduct_conjugation x y hxy A]
  exact nativeFrameWordCheck_frameFixes _ _ _ A hrx hry

theorem nativeFrameWordCheck_emptyTransportLiteral :
    nativeFrameActualWord ([] : List (SelectedNativeInstruction (Fin 1)))
      [.inl (0,0),.inl (1,0)]=[.inl (0,0),.inl (1,0)] := rfl

theorem nativeFrameWordCheck_emptyTransportLength :
    (nativeFrameActualWord ([] : List (SelectedNativeInstruction (Fin 1)))
      [.inl (0,0),.inl (1,0)]).length=2 := by decide

theorem nativeFrameWordCheck_emptyTransportMatrix :
    nativeIntegerWord (nativeFrameActualWord ([] : List (SelectedNativeInstruction (Fin 1)))
      [.inl (0,0),.inl (1,0)])=
      nativeIntegerWord ([.inl (0,0),.inl (1,0)] : List (SelectedNativeInstruction (Fin 1))) := rfl

/-- Any valid actual transport, followed by its same inverse, cancels on
the entire register, with no reset, postselection or clean-input premise. -/
theorem nativeFrameWordCheck_emptyMiddle {n : ℕ}
    (transport : List (SelectedNativeInstruction (Fin n)))
    (ht : ∀ g ∈ transport, selectedNativeValid g) :
    nativeIntegerWord (nativeFrameActualWord transport [])=1 := by
  rw [nativeFrameActualWord_matrix]
  have hempty : nativeIntegerWord ([] : List (SelectedNativeInstruction (Fin n)))=1 := by
    simp [nativeIntegerWord,selectedNativeWordMatrix,operation,CircuitRelabel.relabelGate_one]
  rw [hempty,Matrix.mul_one]
  simpa only [Matrix.star_eq_conjTranspose] using! (nativeIntegerWord_unitary transport ht).1

def nativeFrameWordCheck_transport : List (SelectedNativeInstruction (Fin 2)) :=
  [.inl (1,0),.inr (0,1)]

theorem nativeFrameWordCheck_nonemptyLiteral :
    nativeFrameActualWord nativeFrameWordCheck_transport []=
      [.inl (1,0),.inr (0,1),.inr (0,1),.inl (3,0)] := by decide

theorem nativeFrameWordCheck_nonemptyLength :
    (nativeFrameActualWord nativeFrameWordCheck_transport []).length=4 := by decide

theorem nativeFrameWordCheck_nonemptyNearest :
    ∀ g ∈ nativeFrameActualWord nativeFrameWordCheck_transport [], selectedNativeLineNearest g := by
  rw [nativeFrameWordCheck_nonemptyLiteral]
  simp [selectedNativeLineNearest,Nat.dist]

theorem nativeFrameWordCheck_nonemptyMatrix :
    nativeIntegerWord (nativeFrameActualWord nativeFrameWordCheck_transport [])=1 := by
  apply nativeFrameWordCheck_emptyMiddle
  simp [nativeFrameWordCheck_transport,selectedNativeValid,Fin.ext_iff]

/-- Concrete two-step ideal path 4→0→2 avoids q=3. The intermediate
addresses are not asserted to be unchanged spectators during transport. -/
theorem nativeFrameWordCheck_twoStepAvoidance :
    (nativeGrayTargets (![1,0,0] : Fin 3 → Fin 2) ![0,1,1]
      (nativeGrayPrefix ![1,0,0] ![0,1,1])).map Fin.val=[0,2] ∧
    nativeBigEndianEquiv 3 (![0,1,1] : Fin 3 → Fin 2) ∉
      nativeBigEndianEquiv 3 (![1,0,0] : Fin 3 → Fin 2)::
        nativeGrayTargets ![1,0,0] ![0,1,1] (nativeGrayPrefix ![1,0,0] ![0,1,1]) := by decide

#print axioms nativeFrameWordCheck_error
#print axioms nativeFrameWordCheck_matrix
#print axioms nativeFrameWordCheck_inverse
#print axioms nativeFrameWordCheck_length
#print axioms nativeFrameWordCheck_nearest
#print axioms nativeFrameWordCheck_targetAvoidance
#print axioms nativeFrameWordCheck_middleDistinct
#print axioms nativeFrameWordCheck_idealSpectator
#print axioms nativeFrameWordCheck_emptyTransportLiteral
#print axioms nativeFrameWordCheck_emptyTransportLength
#print axioms nativeFrameWordCheck_emptyTransportMatrix
#print axioms nativeFrameWordCheck_emptyMiddle
#print axioms nativeFrameWordCheck_transport
#print axioms nativeFrameWordCheck_nonemptyLiteral
#print axioms nativeFrameWordCheck_nonemptyLength
#print axioms nativeFrameWordCheck_nonemptyNearest
#print axioms nativeFrameWordCheck_nonemptyMatrix
#print axioms nativeFrameWordCheck_twoStepAvoidance
end TrotterLongRangeResearch
