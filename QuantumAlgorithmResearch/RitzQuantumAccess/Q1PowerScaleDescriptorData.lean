import QuantumAlgorithmResearch.RitzQuantumAccess.Q1LiteralDescriptorData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1CosWordData
set_option backward.isDefEq.respectTransparency false
/-! Actual doubling and binary scale construction before finite literal emission.
Charges use the existing word-scan model; full DAG assembly and host runtime
are separate boundaries. No power or mathematical label drives emitted data. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false

structure Q1PowerTwoRun where
  value : ℕ
  charge : ℕ
structure Q1TaylorScaleDescriptorRun where
  scale : ℕ
  width : ℕ
  value : List ℕ
  charge : ℕ

def q1PowerTwo : ℕ → Q1PowerTwoRun
  | 0 => ⟨1,64⟩
  | e+1 =>
    let r := q1PowerTwo e
    let v := r.value+r.value
    ⟨v,r.charge+16*(r.value.size+v.size+e.size+(e+1).size+4)+16⟩
def q1PowerTwoChargeBound (e : ℕ) : ℕ := 256*(e+8)^2

def q1PowerLiteralDescriptor (zeroWire oneWire w e : ℕ) : Q1LiteralPointerRun :=
  let p := q1PowerTwo e
  let r := q1LiteralPointers zeroWire oneWire w (p.value:ℤ)
  let setup := q1PiBinaryPrimitiveCharge [(zeroWire:ℤ),(oneWire:ℤ),(w:ℤ),(e:ℤ),(p.value:ℤ)]
  ⟨r.value,p.charge+r.charge+setup⟩
def q1PowerLiteralDescriptorChargeBound (zeroWire oneWire w e : ℕ) : ℕ :=
  1048576*(w+e+zeroWire.size+oneWire.size+16)^2

/-- Fixed multiplication by seven uses only shared doublings and additions. -/
def q1TaylorLiteralZero (w : ℕ) : ℕ :=
  let u := w+1
  let twice := u+u
  let four := twice+twice
  four+twice+u

def q1TaylorScaleDescriptor (w a j : ℕ) : Q1TaylorScaleDescriptorRun :=
  let p := q1PowerTwo (a+5)
  let m := gaussianSignedMul ((j+1:ℕ):ℤ) (p.value:ℤ)
  let scale := m.value.natAbs
  let E := max w scale.size+1
  let z := q1TaylorLiteralZero w
  let r := q1LiteralPointers z (z+1) E (scale:ℤ)
  let u := w+1
  let twice := u+u
  let four := twice+twice
  let setup := q1PiBinaryPrimitiveCharge [(w:ℤ),(a:ℤ),(j:ℤ),((j+1:ℕ):ℤ),
    (p.value:ℤ),m.value,(E:ℤ),(u:ℤ),(twice:ℤ),(four:ℤ),(z:ℤ),((z+1:ℕ):ℤ)]
  ⟨scale,E,r.value,p.charge+m.charge+r.charge+setup⟩
def q1TaylorScaleDescriptorChargeBound (w a j : ℕ) : ℕ :=
  4194304*(w+a+j.size+16)^2

def q1TaylorStepLiteralSlot (w D j : ℕ) (k : Fin (q1TaylorStepOperandWidth w D j+1)) :
    Fin (8*(q1TaylorStepOperandWidth w D j+1)) :=
  ⟨7*(q1TaylorStepOperandWidth w D j+1)+k.val,by have := k.isLt; nlinarith⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
