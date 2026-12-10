module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialBoundaryNormalization
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.RationalData
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
/-! # Complete source-tariff arithmetic and grid interfaces

Actual conversions and child results feed each branch. Work is a source tariff;
cells count fresh Bool cons only, not integer objects or live machine memory.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

/-- Decode first, then attach the supplied sign at the reconstructed width. -/
def attach (s : Bool) (xs : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℤ :=
  let r := decode xs
  ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s r.value,r.work+3+r.value.size,r.cells⟩

def signedAdd (s t : Bool) (xs ys : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℤ :=
  let x := length xs
  let y := length ys
  let k := max x.value y.value
  let base := x.work+y.work+maxWork x.value y.value+3
  if Bool.xor s t then
    let c := compare k xs ys true
    let d := if c.value then subtract k ys xs true else subtract k xs ys true
    let r := attach (if c.value then t else s) d.value.1
    ⟨r.value,base+c.work+d.work+r.work,x.cells+y.cells+c.cells+d.cells+r.cells⟩
  else
    let a := add k xs ys false
    let r := attach s a.value
    ⟨r.value,base+a.work+r.work,x.cells+y.cells+a.cells+r.cells⟩

/-- Preserve the untrimmed product list when a later signed sum consumes it. -/
def mulBits (a b : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool) :=
  let x := encode a
  let y := encode b
  let r := mul x.value y.value
  ⟨r.value,x.work+y.work+r.work+2,x.cells+y.cells+r.cells⟩

def natMul (a b : ℕ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ :=
  let r := mulBits a b
  let d := decode r.value
  ⟨d.value,r.work+d.work+1,r.cells+d.cells⟩

def intMul (a b : ℤ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℤ :=
  let r := natMul a.natAbs b.natAbs
  let s := Bool.xor (decide (a < 0)) (decide (b < 0))
  ⟨Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s r.value,r.work+6+a.natAbs.size+b.natAbs.size+r.value.size,r.cells⟩

def intAdd (a b : ℤ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℤ :=
  let x := encode a.natAbs
  let y := encode b.natAbs
  let r := signedAdd (decide (a < 0)) (decide (b < 0)) x.value y.value
  ⟨r.value,x.work+y.work+r.work+4+a.natAbs.size+b.natAbs.size,x.cells+y.cells+r.cells⟩

def intSub (a b : ℤ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℤ :=
  let r := intAdd a (-b)
  ⟨r.value,r.work+2+b.natAbs.size,r.cells⟩

def ratMul (a b : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℚ :=
  let n := natMul a.num.natAbs b.num.natAbs
  let d := natMul a.den b.den
  let s := Bool.xor (decide (a.num < 0)) (decide (b.num < 0))
  let r := signed (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s n.value) d.value
  ⟨r.value,n.work+d.work+r.work+8+a.num.natAbs.size+b.num.natAbs.size+n.value.size,
    n.cells+d.cells+r.cells⟩

def ratDiv (a b : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℚ :=
  let n := natMul a.num.natAbs b.den
  let d := natMul a.den b.num.natAbs
  let s := Bool.xor (decide (a.num < 0)) (decide (b.num < 0))
  let r := signed (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialSignedMagnitude s n.value) d.value
  ⟨r.value,n.work+d.work+r.work+8+a.num.natAbs.size+b.num.natAbs.size+n.value.size,
    n.cells+d.cells+r.cells⟩

def ratAdd (a b : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℚ :=
  let x := mulBits a.num.natAbs b.den
  let y := mulBits b.num.natAbs a.den
  let d := natMul a.den b.den
  let n := signedAdd (decide (a.num < 0)) (decide (b.num < 0)) x.value y.value
  let r := signed n.value d.value
  ⟨r.value,x.work+y.work+d.work+n.work+r.work+8+a.num.natAbs.size+b.num.natAbs.size,
    x.cells+y.cells+d.cells+n.cells+r.cells⟩

def ratSub (a b : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℚ :=
  let r := ratAdd a (-b)
  ⟨r.value,r.work+3+b.num.natAbs.size,r.cells⟩

def floor (q : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ :=
  if q.num < 0 then ⟨0,3+q.num.natAbs.size,0⟩ else
    let d := encode q.den
    let n := encode q.num.natAbs
    let r := divmod d.value n.value
    let v := decode r.value.1
    ⟨v.value,d.work+n.work+r.work+v.work+5+q.num.natAbs.size,d.cells+n.cells+r.cells+v.cells⟩

def ceil (q : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool) :=
  if q.num ≤ 0 then ⟨[],3+q.num.natAbs.size,0⟩ else
    let d := encode q.den
    let n := encode q.num.natAbs
    let r := divmod d.value n.value
    let a := any r.value.2
    let l := length r.value.1
    let c := add (max l.value 1) r.value.1 [a.value] false
    ⟨c.value,d.work+n.work+r.work+a.work+l.work+c.work+maxWork l.value 1+7+q.num.natAbs.size,
      d.cells+n.cells+r.cells+a.cells+l.cells+c.cells+1⟩

def grid (q : ℚ) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run ℕ :=
  let c := ceil q
  let l := length c.value
  let a := add (max l.value 1) c.value [true] false
  let d := decode a.value
  ⟨d.value,c.work+l.work+a.work+d.work+maxWork l.value 1+3,c.cells+l.cells+a.cells+d.cells+1⟩

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
