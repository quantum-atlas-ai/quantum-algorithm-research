import QuantumAlgorithmResearch.RitzQuantumAccess.Q1AngleWordData
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmeticModel
set_option backward.isDefEq.respectTransparency false
/-! Binary Machin precomputation for the existing angle literals.
Every data product uses the actual shared shift/add kernel. The charge follows
its declared scan model, with explicit primitive, index, sign and copy scans;
it does not measure host runtime or instrumentation. Description emission,
power/scale literals and physical access keep separate obligations. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
set_option autoImplicit false

structure Q1PiBinaryAtanRun where
  value : GaussianAtanIntegerState
  charge : ℕ
structure Q1PiBinaryRun where
  value : GaussianLogFraction
  charge : ℕ
structure Q1AngleLiteralBinaryRun where
  numerator : ℤ
  denominator : ℕ
  charge : ℕ

/-- A primitive scans each listed operand/output at most sixteen times.
The lists explicitly include the index, loop control, sign, counters, casts
and copied state. Binary products retain their own actual kernel charge. -/
def q1PiBinaryPrimitiveCharge (xs : List ℤ) : ℕ :=
  16*((xs.map (fun z => z.natAbs.size+1)).sum)+16

def q1PiBinaryAtanStep (D j : ℕ) (r : Q1PiBinaryAtanRun) : Q1PiBinaryAtanRun :=
  let oddProduct := gaussianSignedMul 2 (j:ℤ)
  let odd := oddProduct.value.natAbs+1
  let square := gaussianSignedMul (D:ℤ) (D:ℤ)
  let scale := gaussianSignedMul (square.value.natAbs:ℤ) (odd:ℤ)
  let term := gaussianSignedMul (D:ℤ) (r.value.weight:ℤ)
  let weight := gaussianSignedMul (odd:ℤ) (r.value.weight:ℤ)
  let den := gaussianSignedMul (scale.value.natAbs:ℤ) (r.value.denominator:ℤ)
  let signedTerm := gaussianSignedMul r.value.sign (term.value.natAbs:ℤ)
  let scaledNum := gaussianSignedMul (scale.value.natAbs:ℤ) r.value.numerator
  let num := scaledNum.value+signedTerm.value
  let primitive := q1PiBinaryPrimitiveCharge
    [(D:ℤ),(j:ℤ),((j+1:ℕ):ℤ),2,1,7,oddProduct.value,(odd:ℤ),square.value,scale.value,
      (r.value.weight:ℤ),(r.value.denominator:ℤ),r.value.numerator,r.value.sign,
      term.value,weight.value,den.value,signedTerm.value,scaledNum.value,num,-r.value.sign,
      (r.value.multiplications:ℤ),(r.value.additions:ℤ),
      ((r.value.multiplications+7:ℕ):ℤ),((r.value.additions+1:ℕ):ℤ)]
  ⟨⟨weight.value.natAbs,den.value.natAbs,num,-r.value.sign,
      r.value.multiplications+7,r.value.additions+1⟩,
    r.charge+oddProduct.charge+square.charge+scale.charge+term.charge+weight.charge+
      den.charge+signedTerm.charge+scaledNum.charge+primitive⟩

def q1PiBinaryAtan : (D : ℕ) → ℕ → Q1PiBinaryAtanRun
  | D,0 => ⟨⟨1,1,0,1,0,0⟩,16*(D.size+1)+64⟩
  | D,j+1 => q1PiBinaryAtanStep D j (q1PiBinaryAtan D j)
def q1PiBinaryAtanChargeBound (D n : ℕ) : ℕ :=
  32768*(n+1)*(gaussianAtanBits D n+D.size+n.size+32)^2

def q1PiBinaryPrecompute (q : ℕ) : Q1PiBinaryRun :=
  let a := q1PiBinaryAtan 5 (q+3)
  let c := q1PiBinaryAtan 239 (q+3)
  let a16 := gaussianSignedMul 16 a.value.numerator
  let left := gaussianSignedMul a16.value (c.value.denominator:ℤ)
  let c4 := gaussianSignedMul 4 c.value.numerator
  let right := gaussianSignedMul c4.value (a.value.denominator:ℤ)
  let den := gaussianSignedMul (a.value.denominator:ℤ) (c.value.denominator:ℤ)
  let num := left.value-right.value
  let primitive := q1PiBinaryPrimitiveCharge
    [(q:ℤ),((q+3:ℕ):ℤ),3,5,239,16,4,a.value.numerator,c.value.numerator,
      (a.value.denominator:ℤ),(c.value.denominator:ℤ),a16.value,left.value,c4.value,right.value,
      den.value,num]
  ⟨⟨num,den.value.natAbs⟩,a.charge+c.charge+a16.charge+left.charge+c4.charge+right.charge+den.charge+primitive⟩
def q1PiBinaryChargeBound (q : ℕ) : ℕ := 1073741824*(q+8)^5

def q1AngleLiteralBinaryPrecompute (N q : ℕ) : Q1AngleLiteralBinaryRun :=
  let p := q1PiBinaryPrecompute q
  let den := gaussianSignedMul (p.value.denominator:ℤ) (N:ℤ)
  let primitive := q1PiBinaryPrimitiveCharge
    [(N:ℤ),(q:ℤ),p.value.numerator,(p.value.denominator:ℤ),den.value]
  ⟨p.value.numerator,den.value.natAbs,p.charge+den.charge+primitive⟩
def q1AngleLiteralBinaryChargeBound (N q : ℕ) : ℕ := 4294967296*(q+N.size+8)^5

end QuantumAlgorithmResearch.RitzQuantumAccess
