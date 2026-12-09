import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackBisectionModel
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Actual payoff production on the original probability domain. Two complete
bisections consume the same raw D/k; COPY/SUB produces D-N before the second.
All postprocessing is actual unsigned arithmetic; its non-underflow follows
from the original bisection invariants. Intermediate records are retained as
outputs, not supplied inputs. Zero-tail branch production is not included. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

/-- A stable local nonzero witness for the payoff machine's thirty tape indices. -/
theorem payoffStacks_neZero : NeZero 30 := ⟨by decide⟩

attribute [local instance] payoffStacks_neZero

def payoffPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 1365) : Fin s ↪ Fin 1365 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 1365 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def payoffFirst : Fin 22 ↪ Fin 29 := ⟨![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],by decide⟩
def payoffCopyD : Fin 3 ↪ Fin 29 := ⟨![1,10,11],by decide⟩
def payoffCopyN : Fin 3 ↪ Fin 29 := ⟨![0,12,11],by decide⟩
def payoffComplement : Fin 4 ↪ Fin 29 := ⟨![10,12,11,3],by decide⟩
def payoffSecond : Fin 22 ↪ Fin 29 := ⟨![3,1,2,10,5,11,8,9,12,13,14,15,16,17,18,19,20,21,22,23,24,25],by decide⟩
def payoffCopyF : Fin 3 ↪ Fin 29 := ⟨![4,10,11],by decide⟩
def payoffCopyY : Fin 3 ↪ Fin 29 := ⟨![8,12,11],by decide⟩
def payoffAddR : Fin 4 ↪ Fin 29 := ⟨![10,12,11,13],by decide⟩
def payoffCopyX : Fin 3 ↪ Fin 29 := ⟨![6,10,11],by decide⟩
def payoffMulM : Fin 8 ↪ Fin 29 := ⟨![10,6,12,14,15,16,11,17],by decide⟩
def payoffCopyR : Fin 3 ↪ Fin 29 := ⟨![13,10,11],by decide⟩
def payoffMulR : Fin 8 ↪ Fin 29 := ⟨![10,13,12,18,15,16,11,17],by decide⟩
def payoffCopyRR : Fin 3 ↪ Fin 29 := ⟨![18,10,11],by decide⟩
def payoffCopyMM : Fin 3 ↪ Fin 29 := ⟨![14,12,11],by decide⟩
def payoffCosine : Fin 4 ↪ Fin 29 := ⟨![10,12,11,26],by decide⟩
def payoffDen : Fin 4 ↪ Fin 29 := ⟨![18,14,11,28],by decide⟩
def payoffCopyTwice : Fin 3 ↪ Fin 29 := ⟨![6,10,11],by decide⟩
def payoffSine : Fin 8 ↪ Fin 29 := ⟨![10,13,12,27,15,16,11,17],by decide⟩

def payoffBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 1365) (ports : Fin k ↪ Fin 29)
    (next : Fin 1365) (i : Fin s) : BitStackInstruction 1365 30 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (payoffPC offset h) (reservedPorts ports) instr

def binaryPayoffProgram : Fin 1365 → BitStackInstruction 1365 30 := fun pc =>
  if h : pc.val < 471 then
    payoffBlock binaryBisectionProgram 0 (by decide) payoffFirst 471 ⟨pc.val-0,by omega⟩
  else if h : pc.val < 480 then
    payoffBlock binaryCopyProgram 471 (by decide) payoffCopyD 480 ⟨pc.val-471,by omega⟩
  else if h : pc.val < 489 then
    payoffBlock binaryCopyProgram 480 (by decide) payoffCopyN 489 ⟨pc.val-480,by omega⟩
  else if h : pc.val < 507 then
    payoffBlock binaryStackSubProgram 489 (by decide) payoffComplement 507 ⟨pc.val-489,by omega⟩
  else if h : pc.val < 978 then
    payoffBlock binaryBisectionProgram 507 (by decide) payoffSecond 978 ⟨pc.val-507,by omega⟩
  else if h : pc.val < 987 then
    payoffBlock binaryCopyProgram 978 (by decide) payoffCopyF 987 ⟨pc.val-978,by omega⟩
  else if h : pc.val < 996 then
    payoffBlock binaryCopyProgram 987 (by decide) payoffCopyY 996 ⟨pc.val-987,by omega⟩
  else if h : pc.val < 1014 then
    payoffBlock binaryStackAddProgram 996 (by decide) payoffAddR 1014 ⟨pc.val-996,by omega⟩
  else if h : pc.val < 1023 then
    payoffBlock binaryCopyProgram 1014 (by decide) payoffCopyX 1023 ⟨pc.val-1014,by omega⟩
  else if h : pc.val < 1112 then
    payoffBlock binaryStackMulProgram 1023 (by decide) payoffMulM 1112 ⟨pc.val-1023,by omega⟩
  else if h : pc.val < 1121 then
    payoffBlock binaryCopyProgram 1112 (by decide) payoffCopyR 1121 ⟨pc.val-1112,by omega⟩
  else if h : pc.val < 1210 then
    payoffBlock binaryStackMulProgram 1121 (by decide) payoffMulR 1210 ⟨pc.val-1121,by omega⟩
  else if h : pc.val < 1219 then
    payoffBlock binaryCopyProgram 1210 (by decide) payoffCopyRR 1219 ⟨pc.val-1210,by omega⟩
  else if h : pc.val < 1228 then
    payoffBlock binaryCopyProgram 1219 (by decide) payoffCopyMM 1228 ⟨pc.val-1219,by omega⟩
  else if h : pc.val < 1246 then
    payoffBlock binaryStackSubProgram 1228 (by decide) payoffCosine 1246 ⟨pc.val-1228,by omega⟩
  else if h : pc.val < 1264 then
    payoffBlock binaryStackAddProgram 1246 (by decide) payoffDen 1264 ⟨pc.val-1246,by omega⟩
  else if h : pc.val < 1273 then
    payoffBlock binaryCopyProgram 1264 (by decide) payoffCopyTwice 1273 ⟨pc.val-1264,by omega⟩
  else if pc.val = 1273 then .push 10 false 1274
  else if h : pc.val < 1363 then
    payoffBlock binaryStackMulProgram 1274 (by decide) payoffSine 1363 ⟨pc.val-1274,by omega⟩
  else if pc.val = 1363 then .pop 13 1364 1363 1363
  else .halt

def binaryPayoffInput (ns ds ks : List Bool) : BitStackConfig 1365 30 :=
  ⟨0,![ns,ds,ks,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]⟩
def binaryPayoffOutput (ns ds ks : List Bool) (x xh y yh c s d : ℕ) : BitStackConfig 1365 30 :=
  ⟨1364,![ns,ds,ks,(binaryLSBValue ds-binaryLSBValue ns).bits,
    bisectionScaleTape (binaryLSBValue ks),bisectionScaleTape (binaryLSBValue ks),
    x.bits,xh.bits,y.bits,yh.bits,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],c.bits,s.bits,d.bits,[]]⟩
def binaryPayoffBudget (ns ds ks : List Bool) : ℕ :=
  let k := binaryLSBValue ks
  1048576*(k+1)*(ns.length+ds.length+ks.length+k+2)^2

def BinaryPayoffContract : Prop :=
  ∀ (ns ds ks : List Bool), 0 < binaryLSBValue ds → binaryLSBValue ns ≤ binaryLSBValue ds →
    let N := binaryLSBValue ns
    let D := binaryLSBValue ds
    let k := binaryLSBValue ks
    let z := integerDyadicBisection (N : ℤ) D k
    let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
    let w := integerDyadicPayoff (N : ℤ) D k
    let fuel := binaryPayoffBudget ns ds ks
    let input := binaryPayoffInput ns ds ks
    let run := bitStackRun binaryPayoffProgram fuel input
    run = binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
      w.cosine.toNat w.sine.toNat w.den.toNat ∧
    run.tapes 0 = ns ∧ run.tapes 1 = ds ∧ run.tapes 2 = ks ∧
    run.tapes 3 = (D-N).bits ∧
    run.tapes 4 = bisectionScaleTape k ∧ run.tapes 5 = bisectionScaleTape k ∧
    (binaryLSBValue (run.tapes 26) : ℤ) = w.cosine ∧
    (binaryLSBValue (run.tapes 27) : ℤ) = w.sine ∧
    (binaryLSBValue (run.tapes 28) : ℤ) = w.den ∧
    0 < binaryLSBValue (run.tapes 28) ∧
    (run.tapes 26).length = w.cosine.toNat.size ∧
    (run.tapes 27).length = w.sine.toNat.size ∧
    (run.tapes 28).length = w.den.toNat.size ∧
    (∀ i : Fin 30, (10 ≤ i.val ∧ i.val < 26) ∨ i.val = 29 → run.tapes i = []) ∧
    binaryPayoffProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryPayoffProgram (fuel+extra) input =
      binaryPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
        w.cosine.toNat w.sine.toNat w.den.toNat) ∧
    (∀ j, (bitStackRun binaryPayoffProgram j input).tapes 29 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryPayoffProgram j input) ≤
      ns.length+ds.length+ks.length+fuel)

def PayoffAllNatConsumer : Prop :=
  ∀ (N D k : ℕ), 0 < D → N ≤ D →
    let w := integerDyadicPayoff (N : ℤ) D k
    let run := bitStackRun binaryPayoffProgram (binaryPayoffBudget N.bits D.bits k.bits)
      (binaryPayoffInput N.bits D.bits k.bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (w.cosine,w.sine,w.den)

def PayoffRationalConsumer : Prop :=
  ∀ (N D k : ℕ), 0 < D → N ≤ D →
    let run := bitStackRun binaryPayoffProgram (binaryPayoffBudget N.bits D.bits k.bits)
      (binaryPayoffInput N.bits D.bits k.bits)
    0 < binaryLSBValue (run.tapes 28) ∧
    ((binaryLSBValue (run.tapes 26) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ),
      (binaryLSBValue (run.tapes 27) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ)) =
      rationalPayoffCS ((N : ℚ)/(D : ℚ)) k

def BinaryPayoffPackage : Prop :=
  BinaryPayoffContract ∧ PayoffAllNatConsumer ∧ PayoffRationalConsumer

end QuantumAlgorithmResearch.LCHSCommutatorScaling
