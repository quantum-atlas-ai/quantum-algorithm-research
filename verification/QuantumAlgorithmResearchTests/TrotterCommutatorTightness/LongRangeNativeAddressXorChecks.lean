import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeNativeAddressXor

/-! Independent full-type consumers of the literal big-endian XOR address
bridge. Finite exports retain every intermediate address in chronological
order; neither the tests nor the exports certify a numerical native word. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
noncomputable section
namespace TrotterLongRangeResearch
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.IntervalArith.IntervalOps Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators

theorem nativeAddressCheck_flip {n : ℕ} (x : Fin n → Fin 2) (w : Fin n) :
    (nativeBigEndianEquiv n
      (Function.update x w (if x w=0 then (1 : Fin 2) else 0))).val=
      (nativeBigEndianEquiv n x).val ^^^ (1 <<< (n-1-w.val)) :=
  nativeBigEndian_flip_xor x w

theorem nativeAddressCheck_differingList {n : ℕ} (x y : Fin n → Fin 2)
    (ws : List (Fin n)) (hws : ws.Nodup) (hdiff : ∀ w ∈ ws, x w≠y w) :
    (nativeGrayTargets x y ws).map Fin.val=
      nativeXorAddressTargets (nativeBigEndianEquiv n x).val ws :=
  nativeGrayTargets_literalXor x y ws hws hdiff

theorem nativeAddressCheck_prefix {n : ℕ} (x y : Fin n → Fin 2) :
    (nativeGrayTargets x y (nativeGrayPrefix x y)).map Fin.val=
      nativeXorAddressTargets (nativeBigEndianEquiv n x).val (nativeGrayPrefix x y) :=
  nativeGrayPrefix_literalXor x y

/-- Equal addresses are outside compile_frame's distinct-input domain, but
the total address definitions still return an empty prefix and trace. -/
theorem nativeAddressCheck_equalPrefix {n : ℕ} (x : Fin n → Fin 2) :
    nativeGrayPrefix x x=[] := by
  simp [nativeGrayPrefix,nativeDifferentWires]

theorem nativeAddressCheck_equalTrace {n : ℕ} (x : Fin n → Fin 2) :
    nativeXorAddressTargets (nativeBigEndianEquiv n x).val (nativeGrayPrefix x x)=[] := by
  rw [nativeAddressCheck_equalPrefix]
  rfl

theorem nativeAddressCheck_oneBit :
    nativeXorAddressTargets (n:=1) 0 [0]=[1] ∧
    nativeXorAddressTargets (n:=1) 1 [0]=[0] := by decide

theorem nativeAddressCheck_twoBitEnds :
    nativeXorAddressTargets (n:=2) 0 [0,1]=[2,3] ∧
    nativeXorAddressTargets (n:=2) 3 [0,1]=[1,0] := by decide

theorem nativeAddressCheck_threeBitEnds :
    nativeXorAddressTargets (n:=3) 0 [0,2]=[4,5] ∧
    nativeXorAddressTargets (n:=3) 7 [0,2]=[3,2] := by decide

theorem nativeAddressCheck_singleDifference :
    nativeGrayPrefix (![1,0,0] : Fin 3 → Fin 2) ![1,0,1]=[] ∧
    (nativeGrayTargets (![1,0,0] : Fin 3 → Fin 2) ![1,0,1]
      (nativeGrayPrefix ![1,0,0] ![1,0,1])).map Fin.val=[] := by decide

/-- p=4 and q=1 differ in two bits: the real prefix has exactly one step. -/
theorem nativeAddressCheck_fourToOne :
    nativeDifferentWires (![1,0,0] : Fin 3 → Fin 2) ![0,0,1]=[0,2] ∧
    nativeGrayPrefix (![1,0,0] : Fin 3 → Fin 2) ![0,0,1]=[0] ∧
    (nativeGrayTargets (![1,0,0] : Fin 3 → Fin 2) ![0,0,1]
      (nativeGrayPrefix ![1,0,0] ![0,0,1])).map Fin.val=[0] ∧
    nativeXorAddressTargets (n:=3) 4 [0]=[0] := by decide

/-- p=4 to q=3 uses two actual prefix steps, with masks 4 then 2. -/
theorem nativeAddressCheck_fourToThree :
    nativeGrayPrefix (![1,0,0] : Fin 3 → Fin 2) ![0,1,1]=[0,1] ∧
    ([0,1] : List (Fin 3)).map (fun w => (1 : ℕ) <<< (3-1-w.val))=[4,2] ∧
    (nativeGrayTargets (![1,0,0] : Fin 3 → Fin 2) ![0,1,1]
      (nativeGrayPrefix ![1,0,0] ![0,1,1])).map Fin.val=[0,2] ∧
    nativeXorAddressTargets (n:=3) 4 [0,1]=[0,2] := by decide

theorem nativeAddressCheck_emptyZeroWidth :
    nativeXorAddressTargets (n:=0) 0 []=[] := rfl

#print axioms nativeAddressCheck_flip
#print axioms nativeAddressCheck_differingList
#print axioms nativeAddressCheck_prefix
#print axioms nativeAddressCheck_equalPrefix
#print axioms nativeAddressCheck_equalTrace
#print axioms nativeAddressCheck_oneBit
#print axioms nativeAddressCheck_twoBitEnds
#print axioms nativeAddressCheck_threeBitEnds
#print axioms nativeAddressCheck_singleDifference
#print axioms nativeAddressCheck_fourToOne
#print axioms nativeAddressCheck_fourToThree
#print axioms nativeAddressCheck_emptyZeroWidth

private def nativeAddressCheckRecords (n : ℕ) :
    List ((ℕ × ℕ × ℕ) × List (List ℕ)) :=
  (List.finRange (2^n)).flatMap (fun p =>
    ((List.finRange (2^n)).filter (fun q => decide (p≠q))).map (fun q =>
      let x := (nativeBigEndianEquiv n).symm p
      let y := (nativeBigEndianEquiv n).symm q
      let ws := nativeGrayPrefix x y
      ((n,p.val,q.val),
        [List.ofFn (fun w => (x w).val),List.ofFn (fun w => (y w).val),
         (nativeDifferentWires x y).map Fin.val,ws.map Fin.val,
         ws.map (fun w => (1 : ℕ) <<< (n-1-w.val)),
         (nativeGrayTargets x y ws).map Fin.val,
         nativeXorAddressTargets (nativeBigEndianEquiv n x).val ws])))

/- All distinct ordered pairs for n=1,2,3: 2+12+56=70 cases.
Each record is ((n,p,q),[pBits,qBits,differing,prefix,masks,updates,xors]). -/
#eval "NATIVE_ADDRESS_XOR_BEGIN"
#eval IO.println <| reprStr (nativeAddressCheckRecords 1++nativeAddressCheckRecords 2++nativeAddressCheckRecords 3)
#eval "NATIVE_ADDRESS_XOR_END"
end TrotterLongRangeResearch
