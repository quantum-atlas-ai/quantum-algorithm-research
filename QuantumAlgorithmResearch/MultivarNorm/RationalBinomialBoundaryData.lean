module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialStructuralData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
/-! # Numeric-boundary interpretation in the existing source tariff

Encoding charges zero/parity/shift operations at their binary input widths.
Decoding charges the actual double/add operands. Cells still mean cumulative
Bool-list cons, not integer allocation, live heap or a concrete machine's time.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

/-- The actual binary recursion supplies the encoded list; no free Nat.bits call. -/
def encode (n : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool) :=
  if h : n = 0 then ⟨[],1,0⟩ else
    let r := encode n.div2
    ⟨n.bodd::r.value,r.work+4+3*n.size,r.cells+1⟩
termination_by n
decreasing_by exact Nat.binaryRec_decreasing h

/-- Actual numerical reconstruction, including the width of its shifted intermediate. -/
def decode : List Bool → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ
  | [] => ⟨0,1,0⟩
  | b::bs =>
    let r := decode bs
    ⟨b.toNat+2*r.value,r.work+3+r.value.size+(2*r.value).size,r.cells⟩

/-- Both conversion boundaries now belong to the interpreted root call. -/
def root (n : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ :=
  let e := encode n
  let r := rootBits e.value
  let d := decode r.value
  ⟨d.value,e.work+r.work+d.work+2,e.cells+r.cells+d.cells⟩

/-- Encoded inputs are shared by gcd and both divisions; actual quotients are decoded. -/
def reduce (a d : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (ℕ × ℕ) :=
  let x := encode a
  let y := encode d
  let g := gcd x.value y.value
  let q := divmod g.value x.value
  let r := divmod g.value y.value
  let u := decode q.value.1
  let v := decode r.value.1
  ⟨(u.value,v.value),x.work+y.work+g.work+q.work+r.work+u.work+v.work+5,
    x.cells+y.cells+g.cells+q.cells+r.cells+u.cells+v.cells⟩

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
