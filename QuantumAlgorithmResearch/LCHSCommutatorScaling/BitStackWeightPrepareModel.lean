import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackZeroTailPayoffModel
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Three signed raw coefficients become actual nonnegative weight/tail tapes,
then two complete zero-tail payoff producers. Every sign is really discarded
from a paid copy; all original signed sources and k survive. Tail positivity
is not assumed. These data decode to the original two native label matrices;
this module does not construct the entire quantum controller or RawSchedule. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

/-- Keep finite stack indices identical across the model and its consumers. -/
theorem weightPrepareStacks_neZero : NeZero 50 := ⟨by decide⟩

attribute [local instance] weightPrepareStacks_neZero zeroTailPayoffStacks_neZero

def weightPrepareTail1 (v : Fin 3 → List Bool) : ℕ := binaryLSBValue (v 0)+binaryLSBValue (v 2)
def weightPrepareTail0 (v : Fin 3 → List Bool) : ℕ := weightPrepareTail1 v+binaryLSBValue (v 1)

def weightPreparePC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 2897) : Fin s ↪ Fin 2897 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 2897 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def weightPrepareCopyC0 : Fin 3 ↪ Fin 49 := ⟨![0,4,31],by decide⟩
def weightPrepareCopyC1 : Fin 3 ↪ Fin 49 := ⟨![1,5,31],by decide⟩
def weightPrepareCopyC2 : Fin 3 ↪ Fin 49 := ⟨![2,6,31],by decide⟩
def weightPrepareCopyW0 : Fin 3 ↪ Fin 49 := ⟨![4,32,31],by decide⟩
def weightPrepareCopyW2 : Fin 3 ↪ Fin 49 := ⟨![6,33,31],by decide⟩
def weightPrepareTail1Ports : Fin 4 ↪ Fin 49 := ⟨![32,33,31,8],by decide⟩
def weightPrepareCopyT1 : Fin 3 ↪ Fin 49 := ⟨![8,32,31],by decide⟩
def weightPrepareCopyW1 : Fin 3 ↪ Fin 49 := ⟨![5,33,31],by decide⟩
def weightPrepareTail0Ports : Fin 4 ↪ Fin 49 := ⟨![32,33,31,7],by decide⟩
def weightPrepareFirst : Fin 32 ↪ Fin 49 := ⟨![5,9,3,10,11,12,13,14,15,16,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,17,18,19,47,7,48],by decide⟩
def weightPrepareSecond : Fin 32 ↪ Fin 49 := ⟨![6,20,3,21,22,23,24,25,26,27,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,28,29,30,47,8,48],by decide⟩

def weightPrepareBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 2897) (ports : Fin k ↪ Fin 49)
    (next : Fin 2897) (i : Fin s) : BitStackInstruction 2897 50 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (weightPreparePC offset h) (reservedPorts ports) instr

def binaryWeightPrepareProgram : Fin 2897 → BitStackInstruction 2897 50 := fun pc =>
  if h : pc.val < 9 then
    weightPrepareBlock binaryCopyProgram 0 (by decide) weightPrepareCopyC0 9 ⟨pc.val-0,by omega⟩
  else if pc.val = 9 then .pop 4 10 10 10
  else if h : pc.val < 19 then
    weightPrepareBlock binaryCopyProgram 10 (by decide) weightPrepareCopyC1 19 ⟨pc.val-10,by omega⟩
  else if pc.val = 19 then .pop 5 20 20 20
  else if h : pc.val < 29 then
    weightPrepareBlock binaryCopyProgram 20 (by decide) weightPrepareCopyC2 29 ⟨pc.val-20,by omega⟩
  else if pc.val = 29 then .pop 6 30 30 30
  else if h : pc.val < 39 then
    weightPrepareBlock binaryCopyProgram 30 (by decide) weightPrepareCopyW0 39 ⟨pc.val-30,by omega⟩
  else if h : pc.val < 48 then
    weightPrepareBlock binaryCopyProgram 39 (by decide) weightPrepareCopyW2 48 ⟨pc.val-39,by omega⟩
  else if h : pc.val < 66 then
    weightPrepareBlock binaryStackAddProgram 48 (by decide) weightPrepareTail1Ports 66 ⟨pc.val-48,by omega⟩
  else if h : pc.val < 75 then
    weightPrepareBlock binaryCopyProgram 66 (by decide) weightPrepareCopyT1 75 ⟨pc.val-66,by omega⟩
  else if h : pc.val < 84 then
    weightPrepareBlock binaryCopyProgram 75 (by decide) weightPrepareCopyW1 84 ⟨pc.val-75,by omega⟩
  else if h : pc.val < 102 then
    weightPrepareBlock binaryStackAddProgram 84 (by decide) weightPrepareTail0Ports 102 ⟨pc.val-84,by omega⟩
  else if h : pc.val < 1499 then
    weightPrepareBlock binaryZeroTailPayoffProgram 102 (by decide) weightPrepareFirst 1499 ⟨pc.val-102,by omega⟩
  else if h : pc.val < 2896 then
    weightPrepareBlock binaryZeroTailPayoffProgram 1499 (by decide) weightPrepareSecond 2896 ⟨pc.val-1499,by omega⟩
  else .halt

/-- Specification only: the corresponding full G93 output, with its actual
source magnitude and produced canonical tail. No reference state is an input. -/
def weightPrepareReference (v : Fin 3 → List Bool) (ks : List Bool) (j : Fin 2) : BitStackConfig 1397 32 :=
  let ns := if j=0 then v 1 else v 2
  let ds := (if j=0 then weightPrepareTail0 v else weightPrepareTail1 v).bits
  let N := binaryLSBValue ns
  let D := zeroTailPayoffDen (binaryLSBValue ds)
  let k := binaryLSBValue ks
  let z := integerDyadicBisection (N : ℤ) D k
  let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
  let w := integerDyadicPayoff (N : ℤ) D k
  binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
    w.cosine.toNat w.sine.toNat w.den.toNat

def binaryWeightPrepareInput (sign : Fin 3 → Bool) (v : Fin 3 → List Bool) (ks : List Bool) : BitStackConfig 2897 50 :=
  ⟨0,![sign 0::v 0,sign 1::v 1,sign 2::v 2,ks,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩
def binaryWeightPrepareOutput (sign : Fin 3 → Bool) (v : Fin 3 → List Bool) (ks : List Bool) : BitStackConfig 2897 50 :=
  let a := weightPrepareReference v ks 0
  let b := weightPrepareReference v ks 1
  ⟨2896,![sign 0::v 0,sign 1::v 1,sign 2::v 2,ks,v 0,v 1,v 2,(weightPrepareTail0 v).bits,(weightPrepareTail1 v).bits,a.tapes 1,a.tapes 3,a.tapes 4,a.tapes 5,a.tapes 6,a.tapes 7,a.tapes 8,a.tapes 9,a.tapes 26,a.tapes 27,a.tapes 28,b.tapes 1,b.tapes 3,b.tapes 4,b.tapes 5,b.tapes 6,b.tapes 7,b.tapes 8,b.tapes 9,b.tapes 26,b.tapes 27,b.tapes 28,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩
def binaryWeightPrepareBudget (v : Fin 3 → List Bool) (ks : List Bool) : ℕ :=
  let k := binaryLSBValue ks
  134217728*(k+1)*((v 0).length+(v 1).length+(v 2).length+ks.length+k+3)^2

def weightPrepareReadCS (run : BitStackConfig 2897 50) (j : Fin 2) : ℚ × ℚ :=
  if j=0 then ((binaryLSBValue (run.tapes 17) : ℚ)/(binaryLSBValue (run.tapes 19) : ℚ),
    (binaryLSBValue (run.tapes 18) : ℚ)/(binaryLSBValue (run.tapes 19) : ℚ))
  else ((binaryLSBValue (run.tapes 28) : ℚ)/(binaryLSBValue (run.tapes 30) : ℚ),
    (binaryLSBValue (run.tapes 29) : ℚ)/(binaryLSBValue (run.tapes 30) : ℚ))

def BinaryWeightPrepareContract : Prop :=
  ∀ (sign : Fin 3 → Bool) (v : Fin 3 → List Bool) (ks : List Bool),
    let fuel := binaryWeightPrepareBudget v ks
    let input := binaryWeightPrepareInput sign v ks
    let run := bitStackRun binaryWeightPrepareProgram fuel input
    let a := weightPrepareReference v ks 0
    let b := weightPrepareReference v ks 1
    run = binaryWeightPrepareOutput sign v ks ∧
    run.tapes 0 = sign 0::v 0 ∧ run.tapes 1 = sign 1::v 1 ∧ run.tapes 2 = sign 2::v 2 ∧
    run.tapes 3 = ks ∧ run.tapes 4 = v 0 ∧ run.tapes 5 = v 1 ∧ run.tapes 6 = v 2 ∧
    run.tapes 7 = (weightPrepareTail0 v).bits ∧ run.tapes 8 = (weightPrepareTail1 v).bits ∧
    (∀ i : Fin 32, run.tapes (reservedPorts weightPrepareFirst i) = a.tapes i) ∧
    (∀ i : Fin 32, run.tapes (reservedPorts weightPrepareSecond i) = b.tapes i) ∧
    0 < binaryLSBValue (run.tapes 19) ∧ 0 < binaryLSBValue (run.tapes 30) ∧
    (∀ i : Fin 50, 31 ≤ i.val → run.tapes i = []) ∧
    binaryWeightPrepareProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryWeightPrepareProgram (fuel+extra) input = binaryWeightPrepareOutput sign v ks) ∧
    (∀ j, (bitStackRun binaryWeightPrepareProgram j input).tapes 49 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryWeightPrepareProgram j input) ≤
      (v 0).length+(v 1).length+(v 2).length+3+ks.length+fuel)

def WeightPrepareRawConsumer : Prop :=
  ∀ (sign : Fin 3 → Bool) (v : Fin 3 → List Bool) (ks : List Bool),
    let k := binaryLSBValue ks
    let w := rationalRescaledWeights (binarySignedValue (sign 0) (v 0) : ℚ)
      (binarySignedValue (sign 1) (v 1) : ℚ) (binarySignedValue (sign 2) (v 2) : ℚ)
    let run := bitStackRun binaryWeightPrepareProgram (binaryWeightPrepareBudget v ks)
      (binaryWeightPrepareInput sign v ks)
    ∀ j : Fin 2,
      let cs := weightPrepareReadCS run j
      cs = rationalPayoffCS (rationalWeightRatio w j) k ∧
      rationalThreeLabelRotationData j cs.1 cs.2 = rationalThreeLabelGateData w k j

def WeightPrepareAllIntConsumer : Prop :=
  ∀ (C : Fin 3 → ℤ) (k : ℕ),
    let sign := fun i => decide (C i<0)
    let v := fun i => (C i).natAbs.bits
    let w := rationalRescaledWeights (C 0 : ℚ) (C 1 : ℚ) (C 2 : ℚ)
    let run := bitStackRun binaryWeightPrepareProgram (binaryWeightPrepareBudget v k.bits)
      (binaryWeightPrepareInput sign v k.bits)
    ∀ j : Fin 2,
      let cs := weightPrepareReadCS run j
      cs = rationalPayoffCS (rationalWeightRatio w j) k ∧
      rationalThreeLabelRotationData j cs.1 cs.2 = rationalThreeLabelGateData w k j

def BinaryWeightPreparePackage : Prop :=
  BinaryWeightPrepareContract ∧ WeightPrepareRawConsumer ∧ WeightPrepareAllIntConsumer

end QuantumAlgorithmResearch.LCHSCommutatorScaling
