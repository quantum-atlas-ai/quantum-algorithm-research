import QuantumAlgorithmResearch.LCHSCommutatorScaling.IntegerBisectionModel
import Mathlib.Data.Num.ZNum
/-! An unnormalized fraction front end for the actual generated schedules.
Arithmetic is shared through a single writer. Its receipt records integer
payload calls only. Parsing/representation, loop indices, termination fuel and
trace manipulation remain separate obligations for a primitive bit-time model.
No rational arithmetic, rational numerator extraction, integer division or GCD
occurs in the payload. Rational operations appear only in semantic decoders. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

structure BinaryRationalInput where
  numerator : ZNum
  denominator : PosNum
  deriving Repr

def BinaryRationalInput.value (x : BinaryRationalInput) : ℚ :=
  (x.numerator : ℚ) / (x.denominator : ℚ)

def BinaryRationalInput.bits (x : BinaryRationalInput) : ℕ :=
  1 + x.numerator.abs.natSize + x.denominator.natSize

structure RawScheduleFraction where
  num : ℤ
  den : ℤ
  deriving Repr

def RawScheduleFraction.value (x : RawScheduleFraction) : ℚ :=
  (x.num : ℚ) / (x.den : ℚ)

def RawScheduleFraction.Valid (x : RawScheduleFraction) : Prop := 0 < x.den

def RawScheduleFraction.width (x : RawScheduleFraction) : ℕ :=
  max x.num.natAbs.size x.den.natAbs.size

def binaryInputFraction (x : BinaryRationalInput) : RawScheduleFraction :=
  ⟨(x.numerator : ℤ), (x.denominator : ℤ)⟩

def rawScheduleInteger (n : ℤ) : RawScheduleFraction := ⟨n, 1⟩

structure RawScheduleTrace (α : Type) where
  value : α
  calls : List IntegerDyadicCall
  deriving Repr

def RawScheduleTrace.pure {α : Type} (x : α) : RawScheduleTrace α := ⟨x, []⟩

def RawScheduleTrace.bind {α β : Type} (x : RawScheduleTrace α)
    (f : α → RawScheduleTrace β) : RawScheduleTrace β :=
  let y := f x.value
  ⟨y.value, x.calls ++ y.calls⟩

instance : Monad RawScheduleTrace where
  pure := RawScheduleTrace.pure
  bind := RawScheduleTrace.bind

def rawScheduleCall (op : IntegerDyadicOp) (a b : ℤ) : RawScheduleTrace ℤ :=
  let call : IntegerDyadicCall := ⟨op, a, b⟩
  let v := call.value
  ⟨v, [call]⟩

def rawScheduleAdd (x y : RawScheduleFraction) : RawScheduleTrace RawScheduleFraction := do
  let left ← rawScheduleCall .mul x.num y.den
  let right ← rawScheduleCall .mul y.num x.den
  let num ← rawScheduleCall .add left right
  let den ← rawScheduleCall .mul x.den y.den
  pure ⟨num, den⟩

def rawScheduleSub (x y : RawScheduleFraction) : RawScheduleTrace RawScheduleFraction := do
  let left ← rawScheduleCall .mul x.num y.den
  let right ← rawScheduleCall .mul y.num x.den
  let num ← rawScheduleCall .sub left right
  let den ← rawScheduleCall .mul x.den y.den
  pure ⟨num, den⟩

def rawScheduleMul (x y : RawScheduleFraction) : RawScheduleTrace RawScheduleFraction := do
  let num ← rawScheduleCall .mul x.num y.num
  let den ← rawScheduleCall .mul x.den y.den
  pure ⟨num, den⟩

/-- The two tests and two negations are executed once on every branch.
The zero branch agrees with totalized rational inversion. -/
def rawScheduleInv (x : RawScheduleFraction) : RawScheduleTrace RawScheduleFraction := do
  let nonpositive ← rawScheduleCall .testLe x.num 0
  let nonnegative ← rawScheduleCall .testLe 0 x.num
  let negNum ← rawScheduleCall .sub 0 x.num
  let negDen ← rawScheduleCall .sub 0 x.den
  if nonpositive = 1 then
    if nonnegative = 1 then pure (rawScheduleInteger 0) else pure ⟨negDen, negNum⟩
  else pure ⟨x.den, x.num⟩

def rawScheduleDiv (x y : RawScheduleFraction) : RawScheduleTrace RawScheduleFraction := do
  let iy ← rawScheduleInv y
  rawScheduleMul x iy

def rawScheduleAbs (x : RawScheduleFraction) : RawScheduleTrace RawScheduleFraction := do
  let nonpositive ← rawScheduleCall .testLe x.num 0
  let negNum ← rawScheduleCall .sub 0 x.num
  pure ⟨if nonpositive = 1 then negNum else x.num, x.den⟩

/-- A real doubling search. The bit length is a termination-fuel bound, and
the natural result counts its successful doubling iterations. Its computation
and natural counter updates are excluded from the integer-payload ledger.
Under `0 < bound` and `N ≤ bound*2^fuel`, exhaustion is already a true test. -/
def rawSchedulePrecisionAux (N bound : ℤ) : ℕ → RawScheduleTrace (ℕ × ℤ)
  | 0 => do
    let _ ← rawScheduleCall .testLe N bound
    pure (0, bound)
  | fuel + 1 => do
    let test ← rawScheduleCall .testLe N bound
    if test = 1 then pure (0, bound)
    else
      let twice ← rawScheduleCall .add bound bound
      let z ← rawSchedulePrecisionAux N twice fuel
      pure (z.1 + 1, z.2)

def rawSchedulePrecision (x : RawScheduleFraction) : RawScheduleTrace ℕ := do
  let z ← rawSchedulePrecisionAux x.num x.den x.num.natAbs.size
  pure z.1

/-- Passing a positive raw denominator through `natAbs` preserves its bits;
the representation interface is not assigned primitive machine cost here. -/
def rawScheduleBracket (q : RawScheduleFraction) (k : ℕ) :
    RawScheduleTrace IntegerBisectionRecord :=
  let z := integerDyadicBisection q.num q.den.natAbs k
  ⟨z, z.calls⟩

structure RawGeneratedSchedule where
  ratio : RawScheduleFraction
  lower : RawScheduleFraction
  roughRadius : RawScheduleFraction
  sensitivity : RawScheduleFraction
  frequencyBits : ℕ
  frequency : RawScheduleFraction
  phaseArgument : RawScheduleFraction
  phaseScale : ℕ
  phasePrecision : ℕ
  prepareBits : ℕ
  tightLower : RawScheduleFraction
  tightRadius : RawScheduleFraction
  windowBits : ℕ
  retryFuel : ℕ
  deriving Repr

def RawGeneratedSchedule.fractions (r : RawGeneratedSchedule) : List RawScheduleFraction :=
  [r.ratio, r.lower, r.roughRadius, r.sensitivity, r.frequency,
    r.phaseArgument, r.tightLower, r.tightRadius]

def RawGeneratedSchedule.integers (r : RawGeneratedSchedule) : List ℤ :=
  r.fractions.flatMap (fun x => [x.num, x.den]) ++
    [(r.frequencyBits : ℤ), (r.phaseScale : ℤ), (r.phasePrecision : ℤ),
      (r.prepareBits : ℤ), (r.windowBits : ℤ), (r.retryFuel : ℤ)]

def computedRawSchedule (A Ω T E Z : BinaryRationalInput) :
    RawScheduleTrace RawGeneratedSchedule := do
  let a := binaryInputFraction A
  let omega := binaryInputFraction Ω
  let t := binaryInputFraction T
  let eps := binaryInputFraction E
  let zeta := binaryInputFraction Z
  let one := rawScheduleInteger 1
  let aAbs ← rawScheduleAbs a
  let omegaAbs ← rawScheduleAbs omega
  let tAbs ← rawScheduleAbs t
  let sumAbs ← rawScheduleAdd omegaAbs aAbs
  let omegaSquare ← rawScheduleMul omega omega
  let aSquare ← rawScheduleMul a a
  let gap ← rawScheduleSub omegaSquare aSquare
  let lower ← rawScheduleDiv gap omega
  let roughRatio ← rawScheduleDiv sumAbs lower
  let roughRadius ← rawScheduleAdd one roughRatio
  let timeRatio ← rawScheduleDiv tAbs lower
  let lowerSquare ← rawScheduleMul lower lower
  let inverseLowerSquare ← rawScheduleInv lowerSquare
  let sensitivityInner ← rawScheduleAdd timeRatio inverseLowerSquare
  let sensitivityProduct ← rawScheduleMul sumAbs sensitivityInner
  let sensitivity ← rawScheduleAdd tAbs sensitivityProduct
  let aOverOmega ← rawScheduleDiv a omega
  let ratioSquare ← rawScheduleMul aOverOmega aOverOmega
  let ratio ← rawScheduleSub one ratioSquare
  let f0 ← rawScheduleMul (rawScheduleInteger 16) omega
  let f1 ← rawScheduleMul f0 roughRadius
  let f2 ← rawScheduleMul f1 sensitivity
  let frequencyPrecisionArgument ← rawScheduleDiv f2 eps
  let frequencyBits ← rawSchedulePrecision frequencyPrecisionArgument
  let bracket ← rawScheduleBracket ratio frequencyBits
  let frequency ← rawScheduleMul omega ⟨bracket.high, bracket.scale⟩
  let phaseArgument ← rawScheduleMul frequency t
  let phaseAbs ← rawScheduleAbs phaseArgument
  let phaseScaleArgument ← rawScheduleMul (rawScheduleInteger 2) phaseAbs
  let phaseScale ← rawSchedulePrecision phaseScaleArgument
  let roughSquare ← rawScheduleMul roughRadius roughRadius
  let h0 ← rawScheduleMul (rawScheduleInteger 16) roughSquare
  let phaseRemainderArgument ← rawScheduleDiv h0 eps
  let phaseRemainder ← rawSchedulePrecision phaseRemainderArgument
  let twicePhaseScale ← rawScheduleCall .add (phaseScale : ℤ) phaseScale
  let phaseBase ← rawScheduleCall .add twicePhaseScale 2
  let phasePrecisionInt ← rawScheduleCall .add phaseBase phaseRemainder
  let roughPlusOne ← rawScheduleAdd roughRadius one
  let b0 ← rawScheduleMul (rawScheduleInteger 1024) roughRadius
  let b1 ← rawScheduleMul b0 roughPlusOne
  let prepareArgument ← rawScheduleDiv b1 eps
  let prepareBits ← rawSchedulePrecision prepareArgument
  let tightLower ← rawScheduleMul omega ⟨bracket.low, bracket.scale⟩
  let omegaPlusA ← rawScheduleAdd omega a
  let tightRatio ← rawScheduleDiv omegaPlusA tightLower
  let tightRadius ← rawScheduleAdd one tightRatio
  let tightSquare ← rawScheduleMul tightRadius tightRadius
  let windowArgument ← rawScheduleMul (rawScheduleInteger 4) tightSquare
  let windowBits ← rawSchedulePrecision windowArgument
  let retryArgument ← rawScheduleInv zeta
  let retryBits ← rawSchedulePrecision retryArgument
  let retryFuelInt ← rawScheduleCall .mul 8 retryBits
  pure ⟨ratio, lower, roughRadius, sensitivity, frequencyBits, frequency,
    phaseArgument, phaseScale, phasePrecisionInt.toNat, prepareBits,
    tightLower, tightRadius, windowBits, retryFuelInt.toNat⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
