import QuantumAlgorithmResearch.LCHSCommutatorScaling.ParameterModel
import QuantumAlgorithmResearch.LCHSCommutatorScaling.LocalLabelModel
import Mathlib.Data.Nat.Size
/-! A shared integer arithmetic kernel for frequency and PREPARE bisection.
Each operation is evaluated once and its result explicitly shared. The ghost
trace records integer payload calls; it does not charge representation,
control or trace-list operations and is not a primitive bit-time claim. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

inductive IntegerDyadicOp where
  | add | sub | mul | testLe
  deriving DecidableEq, Repr

structure IntegerDyadicCall where
  op : IntegerDyadicOp
  left : ℤ
  right : ℤ
  deriving Repr

def IntegerDyadicCall.value (c : IntegerDyadicCall) : ℤ :=
  match c.op with
  | .add => c.left + c.right
  | .sub => c.left - c.right
  | .mul => c.left * c.right
  | .testLe => if c.left ≤ c.right then 1 else 0

def IntegerDyadicCall.width (c : IntegerDyadicCall) : ℕ :=
  max c.left.natAbs.size (max c.right.natAbs.size c.value.natAbs.size)

structure IntegerBisectionRecord where
  low : ℤ
  high : ℤ
  scale : ℤ
  calls : List IntegerDyadicCall
  deriving Repr

def integerDyadicBisection (N : ℤ) (D : ℕ) : ℕ → IntegerBisectionRecord
  | 0 => ⟨0, 1, 1, []⟩
  | k + 1 =>
    let z := integerDyadicBisection N D k
    let twice : IntegerDyadicCall := ⟨.add, z.low, z.low⟩
    let twiceV := twice.value
    let middle : IntegerDyadicCall := ⟨.add, twiceV, 1⟩
    let middleV := middle.value
    let high : IntegerDyadicCall := ⟨.add, middleV, 1⟩
    let highV := high.value
    let scale : IntegerDyadicCall := ⟨.add, z.scale, z.scale⟩
    let scaleV := scale.value
    let square : IntegerDyadicCall := ⟨.mul, middleV, middleV⟩
    let squareV := square.value
    let left : IntegerDyadicCall := ⟨.mul, squareV, (D : ℤ)⟩
    let leftV := left.value
    let scaleSquare : IntegerDyadicCall := ⟨.mul, scaleV, scaleV⟩
    let scaleSquareV := scaleSquare.value
    let right : IntegerDyadicCall := ⟨.mul, N, scaleSquareV⟩
    let rightV := right.value
    let test : IntegerDyadicCall := ⟨.testLe, leftV, rightV⟩
    let testV := test.value
    ⟨if testV = 1 then middleV else twiceV,
     if testV = 1 then highV else middleV, scaleV,
     z.calls ++ [twice, middle, high, scale, square, left, scaleSquare, right, test]⟩

structure IntegerPayoffRecord where
  cosine : ℤ
  sine : ℤ
  den : ℤ
  calls : List IntegerDyadicCall
  deriving Repr

def integerDyadicPayoff (N : ℤ) (D k : ℕ) : IntegerPayoffRecord :=
  let complement : IntegerDyadicCall := ⟨.sub, (D : ℤ), N⟩
  let complementV := complement.value
  let z := integerDyadicBisection N D k
  let z' := integerDyadicBisection complementV D k
  let r : IntegerDyadicCall := ⟨.add, z.scale, z'.low⟩
  let rV := r.value
  let mm : IntegerDyadicCall := ⟨.mul, z.low, z.low⟩
  let mmV := mm.value
  let rr : IntegerDyadicCall := ⟨.mul, rV, rV⟩
  let rrV := rr.value
  let c : IntegerDyadicCall := ⟨.sub, rrV, mmV⟩
  let cV := c.value
  let twice : IntegerDyadicCall := ⟨.add, z.low, z.low⟩
  let twiceV := twice.value
  let s : IntegerDyadicCall := ⟨.mul, twiceV, rV⟩
  let sV := s.value
  let den : IntegerDyadicCall := ⟨.add, rrV, mmV⟩
  let denV := den.value
  ⟨cV, sV, denV, (complement :: z.calls) ++ z'.calls ++ [r, mm, rr, c, twice, s, den]⟩

def integerDyadicPayoffValue (z : IntegerPayoffRecord) : ℚ × ℚ :=
  ((z.cosine : ℚ) / z.den, (z.sine : ℚ) / z.den)

def integerDyadicWorkBound (N : ℤ) (D k : ℕ) : ℕ :=
  (N.natAbs + D + 2) * 4 ^ (k + 2)

end QuantumAlgorithmResearch.LCHSCommutatorScaling
