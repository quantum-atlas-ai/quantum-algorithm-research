import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackTaylorRecordModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackRecordPhaseModel
set_option backward.isDefEq.respectTransparency false
/-! One compiled sequential program generates the complete Taylor record and
passes those same physical tapes directly into the paid rounding/square program.
Original N/D and binary precision/count are supplied and preserved. A record,
scale tape or rounded seed is never an input of the composed machine. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition
open QuantumAlgorithmResearch.DenseHistory

def generatedPhaseTaylorPorts : Fin 26 ↪ Fin 33 :=
  ⟨![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],by decide⟩
def generatedPhaseRoundPorts : Fin 31 ↪ Fin 33 :=
  ⟨![8,9,10,2,3,4,5,6,7,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32],by decide⟩

def binaryGeneratedPhaseProgram : Fin 2909 → BitStackInstruction 2909 34 :=
  seqProgram binaryTaylorRecordProgram binaryRecordPhaseProgram
    generatedPhaseTaylorPorts generatedPhaseRoundPorts 0

def generatedPhaseFrame (nn : Bool) (ns ds ps ks : List Bool) : Fin 33 → List Bool :=
  ![nn::ns,ds,ps,ks,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]

def binaryGeneratedPhaseInput (nn : Bool) (ns ds ps ks : List Bool) : BitStackConfig 2909 34 :=
  seqInput (q:=1876) 0 (generatedPhaseFrame nn ns ds ps ks)

def generatedPhaseRecord (nn : Bool) (ns ds ps : List Bool) : IntegerHornerRecord :=
  integerTaylorRecord (binarySignedValue nn ns) (binaryLSBValue ds) (binaryLSBValue ps)

def generatedPhaseValue (nn : Bool) (ns ds ps ks : List Bool) : ℤ × ℤ :=
  integerDyadicSquares (2^(binaryLSBValue ps))
    (integerHornerRound (2^(binaryLSBValue ps)) (generatedPhaseRecord nn ns ds ps))
    (binaryLSBValue ks)

def binaryGeneratedPhaseOutput (nn : Bool) (ns ds ps ks : List Bool)
    (z : IntegerHornerRecord) (y : ℤ × ℤ) : BitStackConfig 2909 34 :=
  ⟨2908, ![nn::ns,ds,ps,ks,[],decide (y.1<0)::y.1.natAbs.bits,
    decide (y.2<0)::y.2.natAbs.bits,[],decide (z.re<0)::z.re.natAbs.bits,
    decide (z.im<0)::z.im.natAbs.bits,z.den.bits,
    [],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩

/-- Uses mathematical intermediate values to state a cost, never to supply
those values to the executable machine. The single transfer pop is paid. -/
def binaryGeneratedPhaseBudget (nn : Bool) (ns ds ps ks : List Bool) : ℕ :=
  let z := generatedPhaseRecord nn ns ds ps
  binaryTaylorRecordBudget nn ns ds ps+1+
    binaryRecordPhaseBudget (decide (z.re<0)) (decide (z.im<0))
      z.re.natAbs.bits z.im.natAbs.bits z.den.bits ps ks

def BinaryGeneratedPhaseContract : Prop :=
  ∀ (nn : Bool) (ns ds ps ks : List Bool), 0 < binaryLSBValue ds →
    let z := generatedPhaseRecord nn ns ds ps
    let y := generatedPhaseValue nn ns ds ps ks
    let fuel := binaryGeneratedPhaseBudget nn ns ds ps ks
    let input := binaryGeneratedPhaseInput nn ns ds ps ks
    let run := bitStackRun binaryGeneratedPhaseProgram fuel input
    run = binaryGeneratedPhaseOutput nn ns ds ps ks z y ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = ps ∧ run.tapes 3 = ks ∧
    (binarySignedTapeValue (run.tapes 5),binarySignedTapeValue (run.tapes 6)) = y ∧
    run.tapes 8 = decide (z.re<0)::z.re.natAbs.bits ∧
    run.tapes 9 = decide (z.im<0)::z.im.natAbs.bits ∧ run.tapes 10 = z.den.bits ∧
    (∀ i : Fin 34, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 5 → i ≠ 6 →
      i ≠ 8 → i ≠ 9 → i ≠ 10 → run.tapes i = []) ∧
    binaryGeneratedPhaseProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryGeneratedPhaseProgram (fuel+extra) input =
      binaryGeneratedPhaseOutput nn ns ds ps ks z y) ∧
    (∀ k : ℕ, (bitStackRun binaryGeneratedPhaseProgram k input).tapes 33 = []) ∧
    (∀ k : ℕ, k ≤ fuel → bitStackStoredBits (bitStackRun binaryGeneratedPhaseProgram k input) ≤
      ns.length+ds.length+ps.length+ks.length+1+fuel)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
