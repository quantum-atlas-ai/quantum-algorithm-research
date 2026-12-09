import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackPayoffModel
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Actual zero-tail entry for payoff generation. The original denominator is
copied and normalized by an actual ADD-zero. A real pop checks its canonical
zero encoding; the empty branch pushes one and the other branches restore the
popped bit. The entire G92 runs on that positive produced denominator. Raw D=0
is permitted only with N≤D, which forces N=0 and agrees with totalized division.
No tail, clock, payoff or effective denominator is supplied for free. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

/-- Keep finite stack numerals identical across the model and its consumers. -/
theorem zeroTailPayoffStacks_neZero : NeZero 32 := ⟨by decide⟩

attribute [local instance] zeroTailPayoffStacks_neZero

def zeroTailPayoffDen (D : ℕ) : ℕ := if D=0 then 1 else D

def zeroTailPayoffPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 1397) : Fin s ↪ Fin 1397 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 1397 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def zeroTailPayoffCopyD : Fin 3 ↪ Fin 31 := ⟨![30,3,10],by decide⟩
def zeroTailPayoffNormalizeD : Fin 4 ↪ Fin 31 := ⟨![3,10,11,1],by decide⟩
def zeroTailPayoffBody : Fin 30 ↪ Fin 31 := ⟨![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],by decide⟩

def zeroTailPayoffBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 1397) (ports : Fin k ↪ Fin 31)
    (next : Fin 1397) (i : Fin s) : BitStackInstruction 1397 32 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (zeroTailPayoffPC offset h) (reservedPorts ports) instr

def binaryZeroTailPayoffProgram : Fin 1397 → BitStackInstruction 1397 32 := fun pc =>
  if h : pc.val < 9 then
    zeroTailPayoffBlock binaryCopyProgram 0 (by decide) zeroTailPayoffCopyD 9 ⟨pc.val,h⟩
  else if h : pc.val < 27 then
    zeroTailPayoffBlock binaryStackAddProgram 9 (by decide) zeroTailPayoffNormalizeD 27 ⟨pc.val-9,by omega⟩
  else if pc.val = 27 then .pop 1 28 29 30
  else if pc.val = 28 then .push 1 true 31
  else if pc.val = 29 then .push 1 false 31
  else if pc.val = 30 then .push 1 true 31
  else if h : pc.val < 1396 then
    zeroTailPayoffBlock binaryPayoffProgram 31 (by decide) zeroTailPayoffBody 1396 ⟨pc.val-31,by omega⟩
  else .halt

def binaryZeroTailPayoffInput (ns ds ks : List Bool) : BitStackConfig 1397 32 :=
  ⟨0,![ns,[],ks,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],ds,[]]⟩
def binaryZeroTailPayoffOutput (ns ds ks : List Bool) (x xh y yh c s d : ℕ) : BitStackConfig 1397 32 :=
  ⟨1396,![ns,(zeroTailPayoffDen (binaryLSBValue ds)).bits,ks,(zeroTailPayoffDen (binaryLSBValue ds)-binaryLSBValue ns).bits,bisectionScaleTape (binaryLSBValue ks),bisectionScaleTape (binaryLSBValue ks),x.bits,xh.bits,y.bits,yh.bits,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],c.bits,s.bits,d.bits,[],ds,[]]⟩
def binaryZeroTailPayoffBudget (ns ds ks : List Bool) : ℕ :=
  let k := binaryLSBValue ks
  8388608*(k+1)*(ns.length+ds.length+ks.length+k+2)^2

def BinaryZeroTailPayoffContract : Prop :=
  ∀ (ns ds ks : List Bool), binaryLSBValue ns ≤ binaryLSBValue ds →
    let N := binaryLSBValue ns
    let D := zeroTailPayoffDen (binaryLSBValue ds)
    let k := binaryLSBValue ks
    let z := integerDyadicBisection (N : ℤ) D k
    let z' := integerDyadicBisection ((D-N : ℕ) : ℤ) D k
    let w := integerDyadicPayoff (N : ℤ) D k
    let fuel := binaryZeroTailPayoffBudget ns ds ks
    let input := binaryZeroTailPayoffInput ns ds ks
    let run := bitStackRun binaryZeroTailPayoffProgram fuel input
    run = binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
      w.cosine.toNat w.sine.toNat w.den.toNat ∧
    run.tapes 0 = ns ∧ run.tapes 30 = ds ∧ run.tapes 2 = ks ∧
    run.tapes 1 = D.bits ∧ binaryLSBValue (run.tapes 1) = D ∧
    0 < binaryLSBValue (run.tapes 1) ∧ (run.tapes 1).length ≤ ds.length+1 ∧
    (binaryLSBValue (run.tapes 26) : ℤ) = w.cosine ∧
    (binaryLSBValue (run.tapes 27) : ℤ) = w.sine ∧
    (binaryLSBValue (run.tapes 28) : ℤ) = w.den ∧
    0 < binaryLSBValue (run.tapes 28) ∧
    (run.tapes 26).length = w.cosine.toNat.size ∧
    (run.tapes 27).length = w.sine.toNat.size ∧
    (run.tapes 28).length = w.den.toNat.size ∧
    (∀ i : Fin 32, (10 ≤ i.val ∧ i.val < 26) ∨ i.val = 29 ∨ i.val = 31 → run.tapes i = []) ∧
    binaryZeroTailPayoffProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryZeroTailPayoffProgram (fuel+extra) input =
      binaryZeroTailPayoffOutput ns ds ks z.low.toNat z.high.toNat z'.low.toNat z'.high.toNat
        w.cosine.toNat w.sine.toNat w.den.toNat) ∧
    (∀ j, (bitStackRun binaryZeroTailPayoffProgram j input).tapes 31 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryZeroTailPayoffProgram j input) ≤
      ns.length+ds.length+ks.length+fuel)

def ZeroTailPayoffAllNatConsumer : Prop :=
  ∀ (N D k : ℕ), N ≤ D →
    let w := integerDyadicPayoff (N : ℤ) (zeroTailPayoffDen D) k
    let run := bitStackRun binaryZeroTailPayoffProgram (binaryZeroTailPayoffBudget N.bits D.bits k.bits)
      (binaryZeroTailPayoffInput N.bits D.bits k.bits)
    ((binaryLSBValue (run.tapes 26) : ℤ),(binaryLSBValue (run.tapes 27) : ℤ),
      (binaryLSBValue (run.tapes 28) : ℤ)) = (w.cosine,w.sine,w.den)

/-- Includes the original totalized zero ratio, because the real entry has
produced a positive effective denominator instead of invoking raw D0 bisection. -/
def ZeroTailPayoffRationalConsumer : Prop :=
  ∀ (N D k : ℕ), N ≤ D →
    let run := bitStackRun binaryZeroTailPayoffProgram (binaryZeroTailPayoffBudget N.bits D.bits k.bits)
      (binaryZeroTailPayoffInput N.bits D.bits k.bits)
    0 < binaryLSBValue (run.tapes 28) ∧
    ((binaryLSBValue (run.tapes 26) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ),
      (binaryLSBValue (run.tapes 27) : ℚ)/(binaryLSBValue (run.tapes 28) : ℚ)) =
      rationalPayoffCS ((N : ℚ)/(D : ℚ)) k

def BinaryZeroTailPayoffPackage : Prop :=
  BinaryZeroTailPayoffContract ∧ ZeroTailPayoffAllNatConsumer ∧ ZeroTailPayoffRationalConsumer

end QuantumAlgorithmResearch.LCHSCommutatorScaling
