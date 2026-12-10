module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialErasedArithmetic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Erased
/-! # Entire value-only producer: no instrumentation is assembled at any level -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialErased

def source (τ : ℚ) : ℚ × ℕ :=
  let a := ratAdd 1 τ
  let b := ratMul 4 a
  let ε := ratDiv τ b
  let c := ratAdd 1 ε
  let d := ratMul 4 c
  (ε,grid (ratDiv d ε))

def precision (η : ℚ) : ℕ := grid (ratDiv 12 (ratMul η η))

def upper (c : ℚ × ℚ) (N : ℕ) : ℚ :=
  let s := ratAdd |c.1| |c.2|
  let x := ratMul c.1 c.1
  let y := ratMul c.2 c.2
  let sq := ratAdd x y
  let ss := ratMul s s
  let q := ratDiv sq ss
  let nn := ratMul (N : ℚ) (N : ℚ)
  let p := ratMul q nn
  let k := root (floor p)
  let lo := ratDiv (k : ℚ) (N : ℚ)
  let inv := ratDiv 1 (N : ℚ)
  ratMul s (ratAdd lo inv)

def parameters (d z : ℚ × ℚ) (D Z ε : ℚ) (N : ℕ) : BinomialParameterValues :=
  let e := ratAdd 1 ε
  let h := ratDiv |Z| 2
  let s := ratAdd |D| h
  let β := ratMul e s
  let a := ratDiv |D| β
  let q := ratSub 1 a
  let nn := ratMul (N : ℚ) (N : ℚ)
  let p := ratMul q nn
  let t := ratDiv (root (floor p) : ℚ) (N : ℚ)
  let tt := ratMul t t
  let b := ratMul 2 β
  let v := ratMul b tt
  let d1 := ratDiv d.1 β
  let d2 := ratDiv d.2 β
  let u1 := ratDiv z.1 v
  let u2 := ratDiv z.2 v
  let defect := ratSub 1 tt
  let c1 := ratDiv d1 defect
  let c2 := ratDiv d2 defect
  ⟨β,t,(d1,d2),(u1,u2),(c1,c2)⟩

def assembly (A B D N k : ℤ) : BinomialScalarPacket :=
  let s := intAdd N k
  let v := intMul s D
  let nn := intMul N N
  let aa := intMul A A
  let bb := intMul B B
  let sq := intAdd aa bb
  let w := intMul sq nn
  let vv := intMul v v
  let two := intMul 2 s
  let ax := intMul two A
  let an := intMul ax N
  let x := intMul an D
  let bx := intMul two B
  let bn := intMul bx N
  let y := intMul bn D
  ⟨x,y,intSub vv w,intAdd vv w⟩

def scalar (c : ℚ × ℚ) (N : ℕ) : BinomialScalarPacket :=
  let a := intMul c.1.num (c.2.den : ℤ)
  let b := intMul c.2.num (c.1.den : ℤ)
  let d := intMul (c.1.den : ℤ) (c.2.den : ℤ)
  let xx := ratMul c.1 c.1
  let yy := ratMul c.2 c.2
  let sq := ratAdd xx yy
  let defect := ratSub 1 sq
  let nn := ratMul (N : ℚ) (N : ℚ)
  let p := ratMul defect nn
  assembly a b d (N : ℤ) (root (floor p) : ℤ)

def grades (t : ℚ) (u : ℚ × ℚ) : Bool × Bool :=
  let a := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.any t.num.natAbs.bits
  let b := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.any u.1.num.natAbs.bits
  let c := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.any u.2.num.natAbs.bits
  (a,Bool.and a (Bool.or b c))

def program (p : BinomialParameterValues) (M : ℕ) : BinomialProgramPacket :=
  let U := scalar p.internal M
  let A := scalar p.coupling M
  let T := scalar (p.amplitude,0) M
  let g := grades p.amplitude p.internal
  ⟨M,U,A,T,g.1,g.2⟩

/-- No call to the counted target followed by projection: every layer is value-only. -/
def target (d z : ℚ × ℚ) (τ η : ℚ) : BinomialTargetPacket :=
  let C := source τ
  let M := precision η
  let D := upper d C.2
  let Z := upper z C.2
  let V := parameters d z D Z C.1 C.2
  ⟨V.beta,program V M⟩

end QuantumAlgorithmResearch.MultivarNorm.BinomialErased
