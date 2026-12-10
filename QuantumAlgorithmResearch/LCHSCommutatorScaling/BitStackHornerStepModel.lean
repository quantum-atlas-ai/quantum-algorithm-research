import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedMulModel
set_option backward.isDefEq.respectTransparency false
/-! A physical in-place integer Horner step. Only N and D are preserved;
the divisor counter and record are replaced by d-1 and (d*D*Q-N*B,N*A,d*D*Q).
All copies, signs, products, subtraction, old denominator deletion and ordered
writeback are real instructions. This is one loop body, not a record producer. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly

def hornerStepPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 953) : Fin s ↪ Fin 953 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 953 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩

def hornerStepCopyDCount : Fin 3 ↪ Fin 17 := ⟨![2,6,8],by decide⟩
def hornerStepCopyD : Fin 3 ↪ Fin 17 := ⟨![1,7,8],by decide⟩
def hornerStepCopyQ : Fin 3 ↪ Fin 17 := ⟨![5,7,8],by decide⟩
def hornerStepCopyN : Fin 3 ↪ Fin 17 := ⟨![0,6,8],by decide⟩
def hornerStepCopyProduct : Fin 3 ↪ Fin 17 := ⟨![10,6,8],by decide⟩
def hornerStepMulDD : Fin 9 ↪ Fin 17 := ⟨![6,7,8,9,12,13,14,15,16],by decide⟩
def hornerStepMulQ : Fin 9 ↪ Fin 17 := ⟨![9,7,8,10,12,13,14,15,16],by decide⟩
def hornerStepMulB : Fin 9 ↪ Fin 17 := ⟨![6,4,8,11,12,13,14,15,16],by decide⟩
def hornerStepMulA : Fin 9 ↪ Fin 17 := ⟨![6,3,8,4,12,13,14,15,16],by decide⟩
def hornerStepSub : Fin 8 ↪ Fin 17 := ⟨![10,11,8,12,13,3,14,15],by decide⟩
def hornerStepDecrement : Fin 4 ↪ Fin 17 := ⟨![2,6,8,7],by decide⟩

def hornerStepBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 953) (ports : Fin k ↪ Fin 17)
    (next : Fin 953) (i : Fin s) : BitStackInstruction 953 18 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (hornerStepPC offset h) (reservedPorts ports) instr

def binaryHornerStepProgram : Fin 953 → BitStackInstruction 953 18 := fun pc =>
  if h : pc.val < 9 then
    hornerStepBlock binaryCopyProgram 0 (by decide) hornerStepCopyDCount 9 ⟨pc.val,h⟩
  else if h : pc.val < 18 then
    hornerStepBlock binaryCopyProgram 9 (by decide) hornerStepCopyD 18 ⟨pc.val-9,by omega⟩
  else if pc.val = 18 then .push 6 false 19
  else if pc.val = 19 then .push 7 false 20
  else if h : pc.val < 209 then
    hornerStepBlock binarySignedMulProgram 20 (by decide) hornerStepMulDD 209 ⟨pc.val-20,by omega⟩
  else if h : pc.val < 218 then
    hornerStepBlock binaryCopyProgram 209 (by decide) hornerStepCopyQ 218 ⟨pc.val-209,by omega⟩
  else if pc.val = 218 then .push 7 false 219
  else if h : pc.val < 408 then
    hornerStepBlock binarySignedMulProgram 219 (by decide) hornerStepMulQ 408 ⟨pc.val-219,by omega⟩
  else if h : pc.val < 417 then
    hornerStepBlock binaryCopyProgram 408 (by decide) hornerStepCopyN 417 ⟨pc.val-408,by omega⟩
  else if h : pc.val < 606 then
    hornerStepBlock binarySignedMulProgram 417 (by decide) hornerStepMulB 606 ⟨pc.val-417,by omega⟩
  else if h : pc.val < 615 then
    hornerStepBlock binaryCopyProgram 606 (by decide) hornerStepCopyN 615 ⟨pc.val-606,by omega⟩
  else if h : pc.val < 804 then
    hornerStepBlock binarySignedMulProgram 615 (by decide) hornerStepMulA 804 ⟨pc.val-615,by omega⟩
  else if h : pc.val < 813 then
    hornerStepBlock binaryCopyProgram 804 (by decide) hornerStepCopyProduct 814 ⟨pc.val-804,by omega⟩
  else if h : pc.val < 919 then
    hornerStepBlock binarySignedArithmeticProgram 813 (by decide) hornerStepSub 919
      ⟨pc.val-813,by omega⟩
  else if pc.val = 919 then .pop 5 920 919 919
  else if pc.val = 920 then .pop 6 921 921 921
  else if pc.val = 921 then .pop 6 924 922 923
  else if pc.val = 922 then .push 7 false 921
  else if pc.val = 923 then .push 7 true 921
  else if pc.val = 924 then .pop 7 927 925 926
  else if pc.val = 925 then .push 5 false 924
  else if pc.val = 926 then .push 5 true 924
  else if pc.val = 927 then .push 6 true 928
  else if h : pc.val < 946 then
    hornerStepBlock binaryStackSubProgram 928 (by decide) hornerStepDecrement 946
      ⟨pc.val-928,by omega⟩
  else if pc.val = 946 then .pop 7 949 947 948
  else if pc.val = 947 then .push 6 false 946
  else if pc.val = 948 then .push 6 true 946
  else if pc.val = 949 then .pop 6 952 950 951
  else if pc.val = 950 then .push 2 false 949
  else if pc.val = 951 then .push 2 true 949
  else .halt

def binaryHornerStepInput (nn na nb : Bool) (ns ds js as bs qs : List Bool) :
    BitStackConfig 953 18 :=
  ⟨0, ![nn::ns,ds,js,na::as,nb::bs,qs,[],[],[],[],[],[],[],[],[],[],[],[]]⟩

/-- Record outputs occupy the same input ports and all work is empty. -/
def binaryHornerStepOutput (nn : Bool) (ns ds : List Bool) (j : ℕ)
    (a b : ℤ) (q : ℕ) : BitStackConfig 953 18 :=
  ⟨952, ![nn::ns,ds,j.bits,decide (a<0)::a.natAbs.bits,
    decide (b<0)::b.natAbs.bits,q.bits,[],[],[],[],[],[],[],[],[],[],[],[]]⟩

/-- Counts all physical source lengths; all twelve calls and writeback are paid. -/
def binaryHornerStepBudget (ns ds js as bs qs : List Bool) : ℕ :=
  1024*(ns.length+ds.length+js.length+as.length+bs.length+qs.length+1)^2

def BinaryHornerStepContract : Prop :=
  ∀ (nn na nb : Bool) (ns ds js as bs qs : List Bool),
    let n := binarySignedValue nn ns
    let a := binarySignedValue na as
    let b := binarySignedValue nb bs
    let j := binaryLSBValue js
    let q := j*binaryLSBValue ds*binaryLSBValue qs
    let ar := (q : ℤ)-n*b
    let br := n*a
    let fuel := binaryHornerStepBudget ns ds js as bs qs
    let input := binaryHornerStepInput nn na nb ns ds js as bs qs
    let run := bitStackRun binaryHornerStepProgram fuel input
    run = binaryHornerStepOutput nn ns ds (j-1) ar br q ∧
    run.tapes 0 = nn::ns ∧ run.tapes 1 = ds ∧
    binaryLSBValue (run.tapes 2) = j-1 ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) = (ar,br) ∧
    binaryLSBValue (run.tapes 5) = q ∧
    (run.tapes 2).length = (j-1).size ∧
    (run.tapes 3).length = 1+ar.natAbs.size ∧
    (run.tapes 4).length = 1+br.natAbs.size ∧
    (run.tapes 5).length = q.size ∧
    (∀ i : Fin 18, 6 ≤ i.val → run.tapes i = []) ∧
    binaryHornerStepProgram run.pc = .halt ∧
    (∀ extra : ℕ, bitStackRun binaryHornerStepProgram (fuel+extra) input =
      binaryHornerStepOutput nn ns ds (j-1) ar br q) ∧
    (∀ t : ℕ, (bitStackRun binaryHornerStepProgram t input).tapes 17 = []) ∧
    (∀ t : ℕ, t ≤ fuel →
      bitStackStoredBits (bitStackRun binaryHornerStepProgram t input) ≤
        ns.length+ds.length+js.length+as.length+bs.length+qs.length+3+fuel)

/-- All integer coordinates and natural counter/denominators, including zero. -/
def BinaryHornerStepAllIntConsumer : Prop :=
  ∀ (N A B : ℤ) (D j Q : ℕ),
    let q := j*D*Q
    let run := bitStackRun binaryHornerStepProgram
      (binaryHornerStepBudget N.natAbs.bits D.bits j.bits A.natAbs.bits B.natAbs.bits Q.bits)
      (binaryHornerStepInput (decide (N<0)) (decide (A<0)) (decide (B<0))
        N.natAbs.bits D.bits j.bits A.natAbs.bits B.natAbs.bits Q.bits)
    run = binaryHornerStepOutput (decide (N<0)) N.natAbs.bits D.bits (j-1)
      ((q : ℤ)-N*B) (N*A) q ∧
    (binarySignedTapeValue (run.tapes 3),binarySignedTapeValue (run.tapes 4)) =
      ((q : ℤ)-N*B,N*A) ∧ binaryLSBValue (run.tapes 5) = q

def BinaryHornerStepPackage : Prop :=
  BinaryHornerStepContract ∧ BinaryHornerStepAllIntConsumer
end QuantumAlgorithmResearch.LCHSCommutatorScaling
