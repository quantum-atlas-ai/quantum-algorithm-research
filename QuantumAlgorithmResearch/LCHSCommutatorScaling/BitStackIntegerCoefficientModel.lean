import QuantumAlgorithmResearch.LCHSCommutatorScaling.BitStackSignedMulModel
set_option backward.isDefEq.respectTransparency false
/-! A real integer coefficient table for the same already-rounded phase.
All eight signed source tapes are preserved. Twelve copies and eight signed
multiplications produce the three integer coefficients; q=y*Dv is shared,
then physically deleted. Positive scaling and original LCHS consumption are
separate semantic obligations, not promises for this arithmetic program. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open BitStackComposition BitStackAssembly
open scoped BigOperators

def integerCoefficientTuple (x y A Da W Dw V Dv : ℤ) : ℤ × ℤ × ℤ :=
  (x*Da*Dw*V,W*y*Da*Dv,A*y*Dw*Dv)

def coefficientPC {s : ℕ} (offset : ℕ) (h : offset+s ≤ 1622) : Fin s ↪ Fin 1622 :=
  ⟨fun i => ⟨offset+i.val,by omega⟩,by
    intro i j hij
    apply Fin.ext
    have hv := congrArg (fun a : Fin 1622 => a.val) hij
    change offset+i.val = offset+j.val at hv
    omega⟩
def coefficientPorts_cy : Fin 3 ↪ Fin 22 := ⟨![1,8,16],by decide⟩
def coefficientPorts_cvd : Fin 3 ↪ Fin 22 := ⟨![7,9,16],by decide⟩
def coefficientPorts_mq : Fin 9 ↪ Fin 22 := ⟨![8,9,16,10,17,18,19,20,21],by decide⟩
def coefficientPorts_cx : Fin 3 ↪ Fin 22 := ⟨![0,8,16],by decide⟩
def coefficientPorts_cad : Fin 3 ↪ Fin 22 := ⟨![3,9,16],by decide⟩
def coefficientPorts_mxa : Fin 9 ↪ Fin 22 := ⟨![8,9,16,11,17,18,19,20,21],by decide⟩
def coefficientPorts_cwd : Fin 3 ↪ Fin 22 := ⟨![5,9,16],by decide⟩
def coefficientPorts_mxaw : Fin 9 ↪ Fin 22 := ⟨![11,9,16,12,17,18,19,20,21],by decide⟩
def coefficientPorts_cv : Fin 3 ↪ Fin 22 := ⟨![6,9,16],by decide⟩
def coefficientPorts_mc0 : Fin 9 ↪ Fin 22 := ⟨![12,9,16,13,17,18,19,20,21],by decide⟩
def coefficientPorts_cw : Fin 3 ↪ Fin 22 := ⟨![4,8,16],by decide⟩
def coefficientPorts_cq : Fin 3 ↪ Fin 22 := ⟨![10,9,16],by decide⟩
def coefficientPorts_mwq : Fin 9 ↪ Fin 22 := ⟨![8,9,16,11,17,18,19,20,21],by decide⟩
def coefficientPorts_cad2 : Fin 3 ↪ Fin 22 := ⟨![3,9,16],by decide⟩
def coefficientPorts_mc1 : Fin 9 ↪ Fin 22 := ⟨![11,9,16,14,17,18,19,20,21],by decide⟩
def coefficientPorts_ca : Fin 3 ↪ Fin 22 := ⟨![2,8,16],by decide⟩
def coefficientPorts_cq2 : Fin 3 ↪ Fin 22 := ⟨![10,9,16],by decide⟩
def coefficientPorts_maq : Fin 9 ↪ Fin 22 := ⟨![8,9,16,11,17,18,19,20,21],by decide⟩
def coefficientPorts_cwd2 : Fin 3 ↪ Fin 22 := ⟨![5,9,16],by decide⟩
def coefficientPorts_mc2 : Fin 9 ↪ Fin 22 := ⟨![11,9,16,15,17,18,19,20,21],by decide⟩

def coefficientBlock {s k : ℕ} (P : Fin s → BitStackInstruction s k)
    (offset : ℕ) (h : offset+s ≤ 1622) (ports : Fin k ↪ Fin 22)
    (next : Fin 1622) (i : Fin s) : BitStackInstruction 1622 23 :=
  match P i with
  | .halt => paidJump next
  | instr => mapInstruction (coefficientPC offset h) (reservedPorts ports) instr

def binaryIntegerCoefficientProgram : Fin 1622 → BitStackInstruction 1622 23 := fun pc =>
  if h : pc.val < 9 then
    coefficientBlock binaryCopyProgram 0 (by decide) coefficientPorts_cy 9
      ⟨pc.val-0,by omega⟩
  else if h : pc.val < 18 then
    coefficientBlock binaryCopyProgram 9 (by decide) coefficientPorts_cvd 18
      ⟨pc.val-9,by omega⟩
  else if h : pc.val < 207 then
    coefficientBlock binarySignedMulProgram 18 (by decide) coefficientPorts_mq 207
      ⟨pc.val-18,by omega⟩
  else if h : pc.val < 216 then
    coefficientBlock binaryCopyProgram 207 (by decide) coefficientPorts_cx 216
      ⟨pc.val-207,by omega⟩
  else if h : pc.val < 225 then
    coefficientBlock binaryCopyProgram 216 (by decide) coefficientPorts_cad 225
      ⟨pc.val-216,by omega⟩
  else if h : pc.val < 414 then
    coefficientBlock binarySignedMulProgram 225 (by decide) coefficientPorts_mxa 414
      ⟨pc.val-225,by omega⟩
  else if h : pc.val < 423 then
    coefficientBlock binaryCopyProgram 414 (by decide) coefficientPorts_cwd 423
      ⟨pc.val-414,by omega⟩
  else if h : pc.val < 612 then
    coefficientBlock binarySignedMulProgram 423 (by decide) coefficientPorts_mxaw 612
      ⟨pc.val-423,by omega⟩
  else if h : pc.val < 621 then
    coefficientBlock binaryCopyProgram 612 (by decide) coefficientPorts_cv 621
      ⟨pc.val-612,by omega⟩
  else if h : pc.val < 810 then
    coefficientBlock binarySignedMulProgram 621 (by decide) coefficientPorts_mc0 810
      ⟨pc.val-621,by omega⟩
  else if h : pc.val < 819 then
    coefficientBlock binaryCopyProgram 810 (by decide) coefficientPorts_cw 819
      ⟨pc.val-810,by omega⟩
  else if h : pc.val < 828 then
    coefficientBlock binaryCopyProgram 819 (by decide) coefficientPorts_cq 828
      ⟨pc.val-819,by omega⟩
  else if h : pc.val < 1017 then
    coefficientBlock binarySignedMulProgram 828 (by decide) coefficientPorts_mwq 1017
      ⟨pc.val-828,by omega⟩
  else if h : pc.val < 1026 then
    coefficientBlock binaryCopyProgram 1017 (by decide) coefficientPorts_cad2 1026
      ⟨pc.val-1017,by omega⟩
  else if h : pc.val < 1215 then
    coefficientBlock binarySignedMulProgram 1026 (by decide) coefficientPorts_mc1 1215
      ⟨pc.val-1026,by omega⟩
  else if h : pc.val < 1224 then
    coefficientBlock binaryCopyProgram 1215 (by decide) coefficientPorts_ca 1224
      ⟨pc.val-1215,by omega⟩
  else if h : pc.val < 1233 then
    coefficientBlock binaryCopyProgram 1224 (by decide) coefficientPorts_cq2 1233
      ⟨pc.val-1224,by omega⟩
  else if h : pc.val < 1422 then
    coefficientBlock binarySignedMulProgram 1233 (by decide) coefficientPorts_maq 1422
      ⟨pc.val-1233,by omega⟩
  else if h : pc.val < 1431 then
    coefficientBlock binaryCopyProgram 1422 (by decide) coefficientPorts_cwd2 1431
      ⟨pc.val-1422,by omega⟩
  else if h : pc.val < 1620 then
    coefficientBlock binarySignedMulProgram 1431 (by decide) coefficientPorts_mc2 1620
      ⟨pc.val-1431,by omega⟩
  else if pc.val = 1620 then .pop 10 1621 1620 1620
  else .halt

def coefficientSourceFrame (nn : Fin 8 → Bool) (xs : Fin 8 → List Bool) :
    Fin 22 → List Bool := fun i =>
  if h : i.val < 8 then nn ⟨i.val,h⟩::xs ⟨i.val,h⟩ else []

def coefficientRawValues (nn : Fin 8 → Bool) (xs : Fin 8 → List Bool) : ℤ × ℤ × ℤ :=
  let v := fun i => binarySignedValue (nn i) (xs i)
  integerCoefficientTuple (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)

def coefficientOutputFrame (nn : Fin 8 → Bool) (xs : Fin 8 → List Bool)
    (c : ℤ × ℤ × ℤ) : Fin 22 → List Bool := fun i =>
  if i.val = 13 then decide (c.1<0)::c.1.natAbs.bits
  else if i.val = 14 then decide (c.2.1<0)::c.2.1.natAbs.bits
  else if i.val = 15 then decide (c.2.2<0)::c.2.2.natAbs.bits
  else coefficientSourceFrame nn xs i

def binaryIntegerCoefficientInput (nn : Fin 8 → Bool) (xs : Fin 8 → List Bool) :
    BitStackConfig 1622 23 := ⟨0,Fin.snoc (coefficientSourceFrame nn xs) []⟩
def binaryIntegerCoefficientOutput (nn : Fin 8 → Bool) (xs : Fin 8 → List Bool)
    (c : ℤ × ℤ × ℤ) : BitStackConfig 1622 23 :=
  ⟨1621,Fin.snoc (coefficientOutputFrame nn xs c) []⟩

def coefficientMagnitudeWidth (xs : Fin 8 → List Bool) : ℕ := ∑ i, (xs i).length
def binaryIntegerCoefficientBudget (xs : Fin 8 → List Bool) : ℕ :=
  8192*(coefficientMagnitudeWidth xs+1)^2

def BinaryIntegerCoefficientContract : Prop :=
  ∀ (nn : Fin 8 → Bool) (xs : Fin 8 → List Bool),
    let c := coefficientRawValues nn xs
    let fuel := binaryIntegerCoefficientBudget xs
    let input := binaryIntegerCoefficientInput nn xs
    let run := bitStackRun binaryIntegerCoefficientProgram fuel input
    run = binaryIntegerCoefficientOutput nn xs c ∧
    (∀ i : Fin 8, run.tapes ⟨i.val,by omega⟩ = nn i::xs i) ∧
    (binarySignedTapeValue (run.tapes 13),binarySignedTapeValue (run.tapes 14),
      binarySignedTapeValue (run.tapes 15)) = c ∧
    (run.tapes 13).length = 1+c.1.natAbs.size ∧
    (run.tapes 14).length = 1+c.2.1.natAbs.size ∧
    (run.tapes 15).length = 1+c.2.2.natAbs.size ∧
    (∀ i : Fin 23, 8 ≤ i.val → i ≠ 13 → i ≠ 14 → i ≠ 15 → run.tapes i = []) ∧
    binaryIntegerCoefficientProgram run.pc = .halt ∧
    (∀ extra, bitStackRun binaryIntegerCoefficientProgram (fuel+extra) input =
      binaryIntegerCoefficientOutput nn xs c) ∧
    (∀ j, (bitStackRun binaryIntegerCoefficientProgram j input).tapes 22 = []) ∧
    (∀ j, j ≤ fuel → bitStackStoredBits (bitStackRun binaryIntegerCoefficientProgram j input) ≤
      coefficientMagnitudeWidth xs+8+fuel)

def BinaryIntegerCoefficientAllIntConsumer : Prop :=
  ∀ v : Fin 8 → ℤ,
    let nn := fun i => decide (v i<0)
    let xs := fun i => (v i).natAbs.bits
    let run := bitStackRun binaryIntegerCoefficientProgram (binaryIntegerCoefficientBudget xs)
      (binaryIntegerCoefficientInput nn xs)
    (binarySignedTapeValue (run.tapes 13),binarySignedTapeValue (run.tapes 14),
      binarySignedTapeValue (run.tapes 15)) =
        integerCoefficientTuple (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)

def BinaryIntegerCoefficientPackage : Prop :=
  BinaryIntegerCoefficientContract ∧ BinaryIntegerCoefficientAllIntConsumer

end QuantumAlgorithmResearch.LCHSCommutatorScaling
