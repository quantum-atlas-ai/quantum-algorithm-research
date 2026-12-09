module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralFloorModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.HalfSpectrumModel
public import Qatlib.Concepts.NativeNumerics.PhaseSynthesis.GaussianResponseData
public import Qatlib.Concepts.LocalMachine.LocalTransport.NumericalDyadicPhase
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Floor
public import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

@[expose] public section

open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

/-! Gaussian dyadic input/output specifications and an executable integer
radix-two FFT backend. The original real rounding and logarithmic selector
remain mathematical specifications. The FFT, natural-arithmetic precision
selector and squared-defect numerator execute only integer operations. The
range-reduced logarithm uses finite rational arithmetic and integer rounding,
and is consumed by the four-FFT pipeline. Exact integer half projection and
range-reduced rational complex exp complete the discrete coefficient producer.
The generated drivers additionally choose integer-only uniform grids,
construct twiddle tables through the existing rational pi/Cayley backend,
and re-encode supplied finite dyadic input. No exact-real oracle executes.
Both conservative and square-root-tolerance grids have whole-circle
correctness theorems. The shared path uses array tables and one denominator
per FFT. Proof-only audits cover FFT/defect data words and retained table
payload. Fraction-free integer log and complex exp loops additionally
preserve exact old outputs, with audited intermediate words and core ledgers.
Precision-difference integer input conversion avoids rational normalization.
The earlier phase tables retain rational arithmetic. The direct-phase path
instead uses shared integer Machin pi and constant-amplitude integer exp,
with its own table accuracy, audited data words and counted table execution.
Generic numerical-resource composition, full bit-machine costs, peak space
and physical output remain separate.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Finite input data with the common denominator `2^precision`. -/
structure GaussianDyadicInput (d : ℕ) where
  precision : ℕ
  realNumerator : Fin (d + 1) → ℤ
  imagNumerator : Fin (d + 1) → ℤ

/-- The literal complex coefficient vector represented by the finite data. -/
noncomputable def gaussianDyadicDecode {d : ℕ} (a : GaussianDyadicInput d) : Fin (d + 1) → ℂ :=
  fun i => ⟨(a.realNumerator i : ℝ) / (2 : ℝ) ^ a.precision,
    (a.imagNumerator i : ℝ) / (2 : ℝ) ^ a.precision⟩

/-- A specified downward rounding, used to show that compatible encodings
exist. This is not an oracle for acquiring the true input. -/
noncomputable def gaussianDyadicRound {d : ℕ} (p : Fin (d + 1) → ℂ) (b : ℕ) : GaussianDyadicInput d :=
  ⟨b, fun i => Int.floor ((2 : ℝ) ^ b * (p i).re),
    fun i => Int.floor ((2 : ℝ) ^ b * (p i).im)⟩

/-- A common denominator exponent sufficient for the G42 input budget.
The cost of evaluating the selector is not asserted by its definition. -/
noncomputable def gaussianDyadicPrecision (d : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (128 * ((d + 1 : ℕ) : ℝ) / ε) / Real.log 2)

/-- Finite integer representation of the same four-FFT output, with half
of the final tolerance reserved for the exact-analytic run. The floor is
`ε/8`, as in G42 run at tolerance `ε/2`. This is a mathematical rounding
specification, not an implementation of finite-bit FFT or exact-real access. -/
noncomputable def generalFloorDyadicOutput {d : ℕ} (q : Fin (d + 1) → ℂ) (ε : ℝ) (k : ℕ) :
    GaussianDyadicInput d :=
  gaussianDyadicRound
    (fun i : Fin (d + 1) => (generalFloorOutput q (ε / 8) k).coeff i.val)
    (gaussianDyadicPrecision d ε)

/-- A pair of integer numerators at an externally fixed common precision.
Unlike the specification-only real rounding, the operations below execute. -/
abbrev GaussianDyadicScalar := ℤ × ℤ

noncomputable def gaussianScalarDecode (b : ℕ) (x : GaussianDyadicScalar) : ℂ :=
  ⟨(x.1 : ℝ) / (2 : ℝ) ^ b, (x.2 : ℝ) / (2 : ℝ) ^ b⟩

def gaussianScalarAdd (x y : GaussianDyadicScalar) : GaussianDyadicScalar :=
  (x.1 + y.1, x.2 + y.2)

def gaussianScalarSub (x y : GaussianDyadicScalar) : GaussianDyadicScalar :=
  (x.1 - y.1, x.2 - y.2)

def gaussianScalarConj (x : GaussianDyadicScalar) : GaussianDyadicScalar := (x.1, -x.2)

/-- Euclidean division by the positive dyadic denominator rounds downward,
including negative numerators. Four integer products and two divisions. -/
def gaussianScalarMul (b : ℕ) (x y : GaussianDyadicScalar) : GaussianDyadicScalar :=
  ((x.1 * y.1 - x.2 * y.2) / (2 : ℤ) ^ b,
    (x.1 * y.2 + x.2 * y.1) / (2 : ℤ) ^ b)

/-- A finite table of negative-sign twiddles, one vector per recursion level.
Table production and lookup costs are not hidden in the butterfly counters. -/
abbrev GaussianTwiddleTable (k : ℕ) :=
  (level : Fin k) → Fin (2 ^ level.val) → GaussianDyadicScalar

structure GaussianDyadicFFTRun (k : ℕ) where
  values : Vector GaussianDyadicScalar (2 ^ k)
  products : ℕ
  additions : ℕ

/-- Executable integer radix-two FFT. Child outputs and the shared twiddle
products are materialized vectors, not repeatedly evaluated output functions.
The counters count rounded complex products and complex butterfly add/subs. -/
def gaussianDyadicFFT (b : ℕ) : (k : ℕ) → GaussianTwiddleTable k →
    (Fin (2 ^ k) → GaussianDyadicScalar) → GaussianDyadicFFTRun k
  | 0, _, f => ⟨Vector.ofFn f, 0, 0⟩
  | k + 1, t, f =>
    let lower : GaussianTwiddleTable k := fun l => t l.castSucc
    let e := gaussianDyadicFFT b k lower
      (fun j => f ⟨2 * j.val, by rw [pow_succ]; have := j.isLt; omega⟩)
    let o := gaussianDyadicFFT b k lower
      (fun j => f ⟨2 * j.val + 1, by rw [pow_succ]; have := j.isLt; omega⟩)
    let products := Vector.ofFn (fun j : Fin (2 ^ k) =>
      gaussianScalarMul b (t (Fin.last k) j) o.values[j.val])
    ⟨Vector.ofFn (fun j =>
      let j' : Fin (2 ^ k) := ⟨j.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
      if j.val < 2 ^ k then gaussianScalarAdd e.values[j'.val] products[j'.val]
        else gaussianScalarSub e.values[j'.val] products[j'.val]),
      e.products + o.products + 2 ^ k, e.additions + o.additions + 2 ^ (k + 1)⟩

/-- Positive-sign transform uses exact integer conjugation around the same FFT. -/
def gaussianDyadicPositiveFFT (b k : ℕ) (t : GaussianTwiddleTable k)
    (f : Fin (2 ^ k) → GaussianDyadicScalar) : GaussianDyadicFFTRun k :=
  let r := gaussianDyadicFFT b k t (fun j => gaussianScalarConj (f j))
  ⟨r.values.map gaussianScalarConj, r.products, r.additions⟩

/-- The exact twiddle benchmark is an analysis object, never read by the
integer FFT. Only the supplied finite table is read by the execution. -/
noncomputable def gaussianExactTwiddle (level : ℕ) (j : Fin (2 ^ level)) : ℂ :=
  (Complex.exp ((-2 * Real.pi / (2 ^ (level + 1) : ℕ) : ℝ) * Complex.I)) ^ j.val

/-- A single scalar's specified rounding; separate from executable integer operations. -/
noncomputable def gaussianScalarRound (b : ℕ) (z : ℂ) : GaussianDyadicScalar :=
  (Int.floor ((2 : ℝ) ^ b * z.re), Int.floor ((2 : ℝ) ^ b * z.im))

/-- Existence specification for a finite compatible twiddle table, not a
certified transcendental evaluator or its cost. -/
noncomputable def gaussianRoundedTwiddles (b k : ℕ) : GaussianTwiddleTable k :=
  fun level j => gaussianScalarRound b (gaussianExactTwiddle level.val j)

/-- An executable precision selector for absolute FFT error at most 2^-s.
Only natural arithmetic and binary lengths occur, not real logs or ceilings.
B is an integer bound on the benchmark input magnitude. -/
def gaussianFFTPrecision (k B s : ℕ) : ℕ :=
  2 * k + s + (k + 1).size + (B + 1).size + 2

/-- The actual input-polynomial sampling stage, now with integer butterflies. -/
def generalFloorIntegerSamples (d k b : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : GaussianDyadicFFTRun k :=
  gaussianDyadicPositiveFFT b k t
    (fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))

/-- Exact integer numerator of 1+2^-s-|u|^2 at denominator 2^(2b+s),
when u is decoded at precision b. No real norm, division or log is executed. -/
def gaussianIntegerDefect (b s : ℕ) (u : GaussianDyadicScalar) : ℤ :=
  (2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b) -
    (2 : ℤ) ^ s * (u.1 * u.1 + u.2 * u.2)

/-- Shared-power rational Taylor loop. The returned pair contains x^n and
sum_{i<n} x^(i+1)/(i+1). Each step executes one rational mul/div/add. -/
def gaussianLogSeriesRun (x : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 =>
    let r := gaussianLogSeriesRun x n
    let p := r.1 * x
    (p, r.2 + p / (n + 1 : ℕ))

/-- Integer-only stopping rule for log(v/2^e). Positivity of v belongs to
the accuracy theorem; the implementation is total, with no search oracle. -/
def gaussianLogTerms (e v s : ℕ) : ℕ := s + (v.size + e + 1).size + 2

/-- Range-reduced rational logarithm. Normalise v to [1/2,1), then use
log(v/2^e)=log(v/2^size(v))+(size(v)-e)log(2).
No real logarithm, real rounding, or transcendental oracle is executed. -/
def gaussianLogApprox (e v s : ℕ) : ℚ :=
  let n := gaussianLogTerms e v s
  let a := (gaussianLogSeriesRun (1 - (v : ℚ) / 2 ^ v.size) n).2
  let c := (gaussianLogSeriesRun (1 / 2) n).2;
  -a + ((v.size : ℚ) - (e : ℚ)) * c

/-- Executable downward rational-to-dyadic conversion, including negatives. -/
def gaussianRationalRound (b : ℕ) (q : ℚ) : ℤ :=
  ((2 : ℤ) ^ b * q.num) / (q.den : ℤ)

/-- Finite integer log output at denominator 2^b. -/
def gaussianDyadicLog (e v b : ℕ) : GaussianDyadicScalar :=
  (gaussianRationalRound b (gaussianLogApprox e v (b + 2)), 0)

/-- Original-input floored log samples: a mathematical benchmark only.
It is never read by the finite integer/rational producer. No scale M is used. -/
noncomputable def generalFloorLogReference {d : ℕ} (k s : ℕ)
    (p : Fin (d + 1) → ℂ) : Fin (2 ^ k) → ℂ := fun j =>
  ((Real.log (1 + 1 / (2 : ℝ) ^ s - ‖(generalFloorInput p).eval
    ((Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ j.val)‖ ^ 2) : ℝ) : ℂ)

/-- First integer FFT, exact integer defect, then finite rational log and
integer rounding. The table and input use precision gaussianFFTPrecision
k 1 (s+b+6); the output log vector uses b. The positive-domain guarantee is
proved from the original input, not assumed as an output certificate. -/
def generalFloorIntegerLogSamples (d k s b : ℕ) (t : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : Vector GaussianDyadicScalar (2 ^ k) :=
  let a := gaussianFFTPrecision k 1 (s + b + 6)
  let first := generalFloorIntegerSamples d k a t x
  first.values.map (fun v => gaussianDyadicLog (2 * a + s)
    (gaussianIntegerDefect a s v).toNat b)

/-- The second integer FFT reads this run's finite log vector. For the
normalised log Fourier coefficients, decode its output at precision b+k.
Twiddle tables have separate precisions for the first and second transforms. -/
def generalFloorIntegerLogFFT (d k s u : ℕ)
    (firstTable logTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : GaussianDyadicFFTRun k :=
  let b := gaussianFFTPrecision k (s + 1) u
  let logs := generalFloorIntegerLogSamples d k s b firstTable x
  gaussianDyadicFFT b k logTable (fun j => logs[j.val])

/-- Exact half-spectrum projection. Decode the result with one extra
fractional bit: DC is unchanged, retained bins are doubled, and high bins
are zero. The Nyquist bin has full weight; no rounded division occurs. -/
def gaussianHalfBins (k : ℕ) (v : Vector GaussianDyadicScalar (2 ^ k)) :
    Vector GaussianDyadicScalar (2 ^ k) :=
  Vector.ofFn (fun j => if j.val = 0 then v[j.val]
    else if j.val ≤ 2 ^ k / 2 then gaussianScalarAdd v[j.val] v[j.val] else (0, 0))

/-- Exact analysis counterpart of the integer half-spectrum bins. -/
noncomputable def gaussianHalfReference (k : ℕ) (f : Fin (2 ^ k) → ℂ) : Fin (2 ^ k) → ℂ :=
  fun j => if j.val = 0 then (2 : ℂ)⁻¹ * f j
    else if j.val ≤ 2 ^ k / 2 then f j else 0

/-- First three integer FFTs with exact half-spectrum projection. The second
FFT is requested at a stricter target r to budget the third transform.
The returned counters belong to the third FFT only, not the entire pipeline. -/
def generalFloorIntegerHalfRun (d k s u : ℕ)
    (firstTable logTable halfTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : GaussianDyadicFFTRun k :=
  let r := gaussianFFTPrecision k (s + 1) u
  let b := gaussianFFTPrecision k (s + 1) r
  let second := generalFloorIntegerLogFFT d k s r firstTable logTable x
  let bins := gaussianHalfBins k second.values
  gaussianDyadicPositiveFFT (b + k + 1) k halfTable (fun j => bins[j.val])



/-- Shared-term complex rational Taylor loop: returns z^n/n! and the
sum of terms of degree below n. Rational pair operations reuse the library. -/
def gaussianExpSeriesRun (z : GaussianRat) : ℕ → GaussianRat × GaussianRat
  | 0 => (gone, gzero)
  | n + 1 =>
    let r := gaussianExpSeriesRun z n
    (gmul (gmul r.1 z) ((1 : ℚ) / (n + 1 : ℕ), 0), gadd r.2 r.1)

/-- Number of dyadic range-reduction halvings. This uses only integer size. -/
def gaussianExpScale (B : ℕ) : ℕ := (B + 1).size + 1

/-- Conservative finite Taylor cutoff including the subsequent power error. -/
def gaussianExpTerms (B s : ℕ) : ℕ :=
  s + 2 * 2 ^ gaussianExpScale B + gaussianExpScale B + 3

/-- Finite rational exp of a dyadic complex input: divide by 2^h, approximate
on the half-unit ball, and use the existing actual h-step squareLoop.
B is a magnitude bound, not an output-accuracy certificate or real oracle. -/
def gaussianExpApprox (a : ℕ) (x : GaussianDyadicScalar) (B s : ℕ) : GaussianRat :=
  let h := gaussianExpScale B
  let z : GaussianRat := ((x.1 : ℚ) / 2 ^ (a + h), (x.2 : ℚ) / 2 ^ (a + h))
  (squareLoop (gaussianExpSeriesRun z (gaussianExpTerms B s)).2 h).1

/-- Actual integer rounding of both components of the finite rational exp. -/
def gaussianDyadicExp (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) : GaussianDyadicScalar :=
  let q := gaussianExpApprox a x B (b + 2)
  (gaussianRationalRound b q.1, gaussianRationalRound b q.2)

/-- First three integer FFTs followed by finite rational exp and integer
rounding. The conservative magnitude H is derived from the original log
budget and the grid length; the caller supplies no unknown exponent samples. -/
def generalFloorIntegerExpSamples (d k s b : ℕ)
    (firstTable logTable halfTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : Vector GaussianDyadicScalar (2 ^ k) :=
  let H := 2 ^ k * (s + 1)
  let u := b + 2 * H + 4
  let r := gaussianFFTPrecision k (s + 1) u
  let q := gaussianFFTPrecision k (s + 1) r
  let third := generalFloorIntegerHalfRun d k s u firstTable logTable halfTable x
  third.values.map (fun z => gaussianDyadicExp (q + k + 1) z (H + 1) b)

/-- The actual fourth integer FFT reads this pipeline's finite exp vector.
Decode at b+k, where b is the displayed input-derived precision. Returned
counters belong to the fourth FFT only; no aggregate bit-time claim is made. -/
def generalFloorIntegerFourierRun (d k s v : ℕ)
    (firstTable logTable halfTable lastTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : GaussianDyadicFFTRun k :=
  let H := 2 ^ k * (s + 1)
  let b := gaussianFFTPrecision k (2 ^ (2 * H)) v
  let samples := generalFloorIntegerExpSamples d k s b firstTable logTable halfTable x
  gaussianDyadicFFT b k lastTable (fun j => samples[j.val])

/-- Store the first d+1 coefficients of the actual fourth FFT. No rounding
oracle is used; its integer numerators are retained and its normalisation is
an exact denominator shift. Accuracy assumes that the grid fits the degree. -/
def generalFloorIntegerOutput (d k s v : ℕ)
    (firstTable logTable halfTable lastTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : GaussianDyadicInput d :=
  let H := 2 ^ k * (s + 1)
  let b := gaussianFFTPrecision k (2 ^ (2 * H)) v
  let run := generalFloorIntegerFourierRun d k s v firstTable logTable halfTable lastTable x
  ⟨b + k, fun i => (run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
    fun i => (run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩

/-- Only local input and four twiddle-table accuracy promises at the actual
program precisions. No intermediate or final output certificate occurs here.
This predicate is a specification, never read by the integer execution. -/
def GaussianFourierDataAccurate (d k s v : ℕ)
    (firstTable logTable halfTable lastTable : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (p : Fin (d + 1) → ℂ) : Prop :=
  let H := 2 ^ k * (s + 1)
  let b := gaussianFFTPrecision k (2 ^ (2 * H)) v
  let u := b + 2 * H + 4
  let r := gaussianFFTPrecision k (s + 1) u
  let q := gaussianFFTPrecision k (s + 1) r
  let a := gaussianFFTPrecision k 1 (s + q + 6)
  let c := q + k + 1
  (∀ i, ‖gaussianScalarDecode a (x i) - p i‖ ≤ 2 / (2 : ℝ) ^ a) ∧
  (∀ (l : Fin k) (j : Fin (2 ^ l.val)),
    ‖gaussianScalarDecode a (firstTable l j) - gaussianExactTwiddle l.val j‖ ≤ 2 / (2 : ℝ) ^ a) ∧
  (∀ (l : Fin k) (j : Fin (2 ^ l.val)),
    ‖gaussianScalarDecode q (logTable l j) - gaussianExactTwiddle l.val j‖ ≤ 2 / (2 : ℝ) ^ q) ∧
  (∀ (l : Fin k) (j : Fin (2 ^ l.val)),
    ‖gaussianScalarDecode c (halfTable l j) - gaussianExactTwiddle l.val j‖ ≤ 2 / (2 : ℝ) ^ c) ∧
  (∀ (l : Fin k) (j : Fin (2 ^ l.val)),
    ‖gaussianScalarDecode b (lastTable l j) - gaussianExactTwiddle l.val j‖ ≤ 2 / (2 : ℝ) ^ b)

/-- Conservative uniform grid: only degree and a dyadic tolerance exponent
are read. This trades the sharper existential square-root budget for a
larger explicit polynomial sample bound; no real ceiling is executed. -/
def gaussianUniformGrid (d s : ℕ) : ℕ := 24 + 6 * (d + 1).size + 2 * s

/-- Materialised consecutive powers of a rational unit root. Each new entry
uses the previous stored power once; no real or complex primitive executes. -/
def gaussianTwiddlePowers (z : GaussianRat) : (n : ℕ) → Vector GaussianRat (n + 1)
  | 0 => #v[gone]
  | n + 1 =>
    let previous := gaussianTwiddlePowers z n
    previous.push (gmul previous[n] z)

/-- One level of a generated table. Machin pi and the existing Cayley phase
supply a rational unit root; only the final pair is rounded to integers. -/
def gaussianComputedTwiddleLevel (b level : ℕ) : Vector GaussianDyadicScalar (2 ^ level) :=
  let root := numericalDyadicPhase (level + 1) true (b + level + 2)
  let powers := gaussianTwiddlePowers root (2 ^ level)
  Vector.ofFn (fun j =>
    (gaussianRationalRound b powers[j.val].1, gaussianRationalRound b powers[j.val].2))

/-- All levels are materialised before the FFT reads them. The total list
lookup has a default, but correctness proves that no legal index uses it. -/
def gaussianComputedTwiddles (b k : ℕ) : GaussianTwiddleTable k :=
  let levels := Vector.ofFn (fun level : Fin k => (gaussianComputedTwiddleLevel b level.val).toList)
  fun level j => (levels[level.val]).getD j.val (0, 0)

/-- The four working precisions of the existing numerical pipeline. -/
structure GaussianFourierPrecisions where
  first : ℕ
  log : ℕ
  half : ℕ
  last : ℕ

def gaussianFourierPrecisions (k s v : ℕ) : GaussianFourierPrecisions :=
  let H := 2 ^ k * (s + 1)
  let b := gaussianFFTPrecision k (2 ^ (2 * H)) v
  let u := b + 2 * H + 4
  let r := gaussianFFTPrecision k (s + 1) u
  let q := gaussianFFTPrecision k (s + 1) r
  ⟨gaussianFFTPrecision k 1 (s + q + 6), q, q + k + 1, b⟩

/-- Input precision is computed from degree and tolerance, before any true p. -/
def gaussianGeneratedInputPrecision (d s : ℕ) : ℕ :=
  (gaussianFourierPrecisions (gaussianUniformGrid d s) s (s + (d + 1).size + 2)).first

/-- End-to-end finite producer: generate the uniform grid and all four
integer tables, then execute the unchanged numerical four-FFT/log/exp chain.
Its only coefficient input is the finite integer array. -/
def generalFloorGeneratedOutput (d s : ℕ) (x : Fin (d + 1) → GaussianDyadicScalar) :
    GaussianDyadicInput d :=
  let k := gaussianUniformGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianFourierPrecisions k s v
  generalFloorIntegerOutput d k s v (gaussianComputedTwiddles P.first k)
    (gaussianComputedTwiddles P.log k) (gaussianComputedTwiddles P.half k)
    (gaussianComputedTwiddles P.last k) x

/-- Convert supplied finite dyadic data to the requested working precision.
Both raising and lowering precision use only rational/integer arithmetic;
negative values follow downward Euclidean rounding. -/
def gaussianReencode {d : ℕ} (input : GaussianDyadicInput d) (b : ℕ) :
    Fin (d + 1) → GaussianDyadicScalar := fun i =>
  (gaussianRationalRound b ((input.realNumerator i : ℚ) / 2 ^ input.precision),
    gaussianRationalRound b ((input.imagNumerator i : ℚ) / 2 ^ input.precision))

/-- Finite-data API with target 2^-t. The supplied dyadic coefficients define
the input polynomial itself; no separate coefficient-accuracy oracle is
needed. A proof that this polynomial is bounded is a validity condition,
not a run-time query. Grid and all four twiddle tables are generated. -/
def generalFloorFiniteOutput (d t : ℕ) (input : GaussianDyadicInput d) : GaussianDyadicInput d :=
  let s := t + 5
  generalFloorGeneratedOutput d s (gaussianReencode input (gaussianGeneratedInputPrecision d s))

/-- A sharper integer-only grid retains the square-root tolerance scale.
The half-exponent is a natural ceiling and the logarithmic factor is covered
by binary size; no numerical sqrt/log or true coefficient is read. -/
def gaussianSqrtGrid (d s : ℕ) : ℕ :=
  18 + 2 * (d + 1).size + (s + 1) / 2 + (3 * (d + 1).size + s + 4).size

/-- Finite-data producer on the sharper grid. As in the conservative API,
all four tables and the working coefficients are generated internally. -/
def generalFloorSqrtGridOutput (d t : ℕ) (input : GaussianDyadicInput d) : GaussianDyadicInput d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianFourierPrecisions k s v
  generalFloorIntegerOutput d k s v (gaussianComputedTwiddles P.first k)
    (gaussianComputedTwiddles P.log k) (gaussianComputedTwiddles P.half k)
    (gaussianComputedTwiddles P.last k) (gaussianReencode input P.first)

/-- Compute the same working precisions without constructing the enormous
integer 2^(2H) just to take its binary length. H is positive for every k,s. -/
def gaussianCompactPrecisions (k s v : ℕ) : GaussianFourierPrecisions :=
  let H := 2 ^ k * (s + 1)
  let b := 2 * k + v + (k + 1).size + (2 * H + 1) + 2
  let u := b + 2 * H + 4
  let r := gaussianFFTPrecision k (s + 1) u
  let q := gaussianFFTPrecision k (s + 1) r
  ⟨gaussianFFTPrecision k 1 (s + q + 6), q, q + k + 1, b⟩

/-- Same sharp-grid output, bypassing the huge intermediate precision-bound
integer in the old wrapper. The rational numerical kernels remain unchanged;
this is a parameter-generation improvement, not a total bit-time theorem. -/
def generalFloorCompactOutput (d t : ℕ) (input : GaussianDyadicInput d) : GaussianDyadicInput d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianCompactPrecisions k s v
  let x := gaussianReencode input P.first
  let samples := generalFloorIntegerExpSamples d k s P.last
    (gaussianComputedTwiddles P.first k) (gaussianComputedTwiddles P.log k)
    (gaussianComputedTwiddles P.half k) x
  let run := gaussianDyadicFFT P.last k (gaussianComputedTwiddles P.last k) (fun j => samples[j.val])
  ⟨P.last + k, fun i => (run.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
    fun i => (run.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩

/-- Integer multiplication with an already constructed positive denominator.
The shared FFT builds this denominator once, rather than at every butterfly. -/
def gaussianScalarMulShared (D : ℤ) (x y : GaussianDyadicScalar) : GaussianDyadicScalar :=
  let ac := x.1 * y.1
  let bd := x.2 * y.2
  let ad := x.1 * y.2
  let bc := x.2 * y.1
  ((ac - bd) / D, (ad + bc) / D)

/-- Denominator-sharing version of the same materialised radix-two FFT.
The argument D is passed unchanged to both children and all multiplications. -/
def gaussianSharedFFT (D : ℤ) : (k : ℕ) → GaussianTwiddleTable k →
    (Fin (2 ^ k) → GaussianDyadicScalar) → GaussianDyadicFFTRun k
  | 0, _, f => ⟨Vector.ofFn f, 0, 0⟩
  | k + 1, t, f =>
    let lower : GaussianTwiddleTable k := fun l => t l.castSucc
    let e := gaussianSharedFFT D k lower
      (fun j => f ⟨2 * j.val, by rw [pow_succ]; have := j.isLt; omega⟩)
    let o := gaussianSharedFFT D k lower
      (fun j => f ⟨2 * j.val + 1, by rw [pow_succ]; have := j.isLt; omega⟩)
    let products := Vector.ofFn (fun j : Fin (2 ^ k) =>
      gaussianScalarMulShared D (t (Fin.last k) j) o.values[j.val])
    ⟨Vector.ofFn (fun j =>
      let j' : Fin (2 ^ k) := ⟨j.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
      if j.val < 2 ^ k then gaussianScalarAdd e.values[j'.val] products[j'.val]
        else gaussianScalarSub e.values[j'.val] products[j'.val]),
      e.products + o.products + 2 ^ k, e.additions + o.additions + 2 ^ (k + 1)⟩

/-- Exact conjugation also shares the single denominator. -/
def gaussianSharedPositiveFFT (D : ℤ) (k : ℕ) (t : GaussianTwiddleTable k)
    (f : Fin (2 ^ k) → GaussianDyadicScalar) : GaussianDyadicFFTRun k :=
  let r := gaussianSharedFFT D k t (fun j => gaussianScalarConj (f j))
  ⟨r.values.map gaussianScalarConj, r.products, r.additions⟩

/-- Componentwise stored-integer magnitude, independent of decoding. -/
def GaussianScalarBound (x : GaussianDyadicScalar) (L : ℕ) : Prop :=
  x.1.natAbs ≤ L ∧ x.2.natAbs ≤ L

/-- Specification of the integer operands and results in one shared complex
multiply: inputs, denominator, four products, two numerators, two quotients.
The algorithm does not allocate this audit list. -/
def gaussianMulWork (D : ℤ) (x y : GaussianDyadicScalar) : List ℤ :=
  [D, x.1, x.2, y.1, y.2, x.1 * y.1, x.2 * y.2, x.1 * y.2, x.2 * y.1,
    x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1,
    (gaussianScalarMulShared D x y).1, (gaussianScalarMulShared D x y).2]

/-- Every actual recursive FFT node, not merely the final returned vector.
This proof-only predicate audits inputs/outputs at each node and all multiply
operands. Structural indices and allocation/GC metadata are not included. -/
def GaussianFFTIntegerBounded (D : ℤ) : (k : ℕ) → GaussianTwiddleTable k →
    (Fin (2 ^ k) → GaussianDyadicScalar) → ℕ → Prop
  | 0, _, f, L => D.natAbs ≤ L ∧ ∀ j, GaussianScalarBound (f j) L
  | k + 1, t, f, L =>
    let lower : GaussianTwiddleTable k := fun l => t l.castSucc
    let ev : Fin (2 ^ k) → GaussianDyadicScalar :=
      fun j => f ⟨2 * j.val, by rw [pow_succ]; have := j.isLt; omega⟩
    let od : Fin (2 ^ k) → GaussianDyadicScalar :=
      fun j => f ⟨2 * j.val + 1, by rw [pow_succ]; have := j.isLt; omega⟩
    let o := gaussianSharedFFT D k lower od
    GaussianFFTIntegerBounded D k lower ev L ∧
    GaussianFFTIntegerBounded D k lower od L ∧
    (∀ j : Fin (2 ^ k), ∀ n ∈ gaussianMulWork D (t (Fin.last k) j) o.values[j.val], n.natAbs ≤ L) ∧
    (∀ j : Fin (2 ^ (k + 1)), GaussianScalarBound (gaussianSharedFFT D (k + 1) t f).values[j.val] L)

/-- Materialised array-backed table storage: one array for each FFT level.
No linked-list traversal is needed when a butterfly reads a table entry. -/
def gaussianTwiddleArrays (b k : ℕ) : Vector (Array GaussianDyadicScalar) k :=
  Vector.ofFn (fun l : Fin k => (gaussianComputedTwiddleLevel b l.val).toArray)

/-- Two array accesses select a table entry. Legal-index proofs establish
that the total optional lookup never returns its default on an FFT read. -/
def gaussianArrayTwiddles (b k : ℕ) : GaussianTwiddleTable k :=
  let levels := gaussianTwiddleArrays b k
  fun l j => (levels[l.val][j.val]?).getD (0, 0)

/-- Scalar-integer arithmetic ledger restricted to the four FFT kernels.
Pointwise defect/log/exp, table generation, indexing and memory are separate. -/
structure GaussianFFTArithmetic where
  multiplications : ℕ
  additions : ℕ
  divisions : ℕ

/-- A complex multiply uses four integer products, two numerator add/subs
and two divisions. A complex butterfly add/sub uses two integer add/subs. -/
def gaussianFFTArithmetic (k : ℕ) (run : GaussianDyadicFFTRun k) : GaussianFFTArithmetic :=
  ⟨4 * run.products, 2 * run.products + 2 * run.additions, 2 * run.products⟩

def gaussianAddArithmetic (a b : GaussianFFTArithmetic) : GaussianFFTArithmetic :=
  ⟨a.multiplications + b.multiplications, a.additions + b.additions, a.divisions + b.divisions⟩

structure GaussianSharedPipelineRun (d : ℕ) where
  output : GaussianDyadicInput d
  fftArithmetic : GaussianFFTArithmetic

/-- Four explicit shared-denominator transforms, with each intermediate
vector computed once and the FFT arithmetic ledger aggregated from the same
four runs. Exactly one dyadic denominator is constructed per FFT call. The
rational pointwise routines are unchanged and not included in this ledger. -/
def generalFloorSharedPipeline (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : GaussianSharedPipelineRun d :=
  let P := gaussianCompactPrecisions k s v
  let D1 := (2 : ℤ) ^ P.first
  let first := gaussianSharedPositiveFFT D1 k t1
    (fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
  let logs := first.values.map (fun z => gaussianDyadicLog (2 * P.first + s)
    (gaussianIntegerDefect P.first s z).toNat P.log)
  let D2 := (2 : ℤ) ^ P.log
  let second := gaussianSharedFFT D2 k t2 (fun j => logs[j.val])
  let bins := gaussianHalfBins k second.values
  let D3 := (2 : ℤ) ^ P.half
  let third := gaussianSharedPositiveFFT D3 k t3 (fun j => bins[j.val])
  let samples := third.values.map (fun z => gaussianDyadicExp P.half z (2 ^ k * (s + 1) + 1) P.last)
  let D4 := (2 : ℤ) ^ P.last
  let fourth := gaussianSharedFFT D4 k t4 (fun j => samples[j.val])
  let output : GaussianDyadicInput d :=
    ⟨P.last + k, fun i => (fourth.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  ⟨output, gaussianAddArithmetic
    (gaussianAddArithmetic (gaussianFFTArithmetic k first) (gaussianFFTArithmetic k second))
    (gaussianAddArithmetic (gaussianFFTArithmetic k third) (gaussianFFTArithmetic k fourth))⟩

/-- Raw finite-input driver with array tables and shared FFT denominators.
It keeps the sharp grid and compact precision formula of G73. -/
def generalFloorSharedOutput (d t : ℕ) (input : GaussianDyadicInput d) : GaussianDyadicInput d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianCompactPrecisions k s v
  (generalFloorSharedPipeline d k s v (gaussianArrayTwiddles P.first k)
    (gaussianArrayTwiddles P.log k) (gaussianArrayTwiddles P.half k)
    (gaussianArrayTwiddles P.last k) (gaussianReencode input P.first)).output

/-- Proof-only audit of the four exact stage inputs used by the shared
pipeline. The pointwise rational computations supply these vectors, but
this predicate bounds FFT data integers only, not their rational internals. -/
def GaussianFourFFTIntegerBounded (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) (L : ℕ) : Prop :=
  let P := gaussianCompactPrecisions k s v
  let f : Fin (2 ^ k) → GaussianDyadicScalar :=
    fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0)
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k t1 f
  let logs := first.values.map (fun z => gaussianDyadicLog (2 * P.first + s)
    (gaussianIntegerDefect P.first s z).toNat P.log)
  let second := gaussianSharedFFT ((2 : ℤ) ^ P.log) k t2 (fun j => logs[j.val])
  let bins := gaussianHalfBins k second.values
  let third := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.half) k t3 (fun j => bins[j.val])
  let samples := third.values.map (fun z => gaussianDyadicExp P.half z (2 ^ k * (s + 1) + 1) P.last)
  GaussianFFTIntegerBounded ((2 : ℤ) ^ P.first) k t1 (fun j => gaussianScalarConj (f j)) L ∧
  GaussianFFTIntegerBounded ((2 : ℤ) ^ P.log) k t2 (fun j => logs[j.val]) L ∧
  GaussianFFTIntegerBounded ((2 : ℤ) ^ P.half) k t3 (fun j => gaussianScalarConj bins[j.val]) L ∧
  GaussianFFTIntegerBounded ((2 : ℤ) ^ P.last) k t4 (fun j => samples[j.val]) L

/-- A uniform magnitude-bit budget for all four FFT data paths. This is
computed from public parameters, not by measuring the computed output. -/
def gaussianSharedWorkBits (k s v : ℕ) : ℕ :=
  let P := gaussianCompactPrecisions k s v
  2 * (P.first + P.log + P.half + P.last) + 2 * k + (s + 3).size +
    2 * (2 ^ k * (s + 1)) + 5

open scoped BigOperators

/-- Retained table integer payload, counting one sign bit per component.
Array headers, addresses, temporary rationals and allocation metadata are
not included; this is not a total or peak-memory measurement. -/
def gaussianTwiddlePayloadBits (b k : ℕ) : ℕ :=
  let t := gaussianArrayTwiddles b k
  ∑ l : Fin k, ∑ j : Fin (2 ^ l.val),
    ((t l j).1.natAbs.size + 1 + (t l j).2.natAbs.size + 1)

/-- Audit specification for the exact integer defect calculation, including
squares, sum, scale multiplication and the signed subtraction. It does not
allocate a trace at run time or include the subsequent rational log internals. -/
def gaussianDefectWork (b s : ℕ) (x : GaussianDyadicScalar) : List ℤ :=
  [x.1, x.2, (2 : ℤ) ^ s, (2 : ℤ) ^ (2 * b), (2 : ℤ) ^ (2 * b + s),
    x.1 * x.1, x.2 * x.2, x.1 * x.1 + x.2 * x.2,
    (2 : ℤ) ^ s * (x.1 * x.1 + x.2 * x.2),
    (2 : ℤ) ^ (2 * b + s) + (2 : ℤ) ^ (2 * b), gaussianIntegerDefect b s x]

/-- Fraction-free Taylor state. The unreduced denominator is D^n*n!;
all four data fields are natural numbers. Counts exclude loop control. -/
structure GaussianLogIntegerState where
  power : ℕ
  factorial : ℕ
  denominator : ℕ
  numerator : ℕ
  multiplications : ℕ
  additions : ℕ

/-- Shared integer recurrence for sum_{i=1}^n (A/D)^i/i. Six natural
products and one sum per step, with no rational normalization or division. -/
def gaussianLogIntegerRun (A D : ℕ) : ℕ → GaussianLogIntegerState
  | 0 => ⟨1, 1, 1, 0, 0, 0⟩
  | n + 1 =>
    let r := gaussianLogIntegerRun A D n
    let power := r.power * A
    let factorial := (n + 1) * r.factorial
    let scale := (n + 1) * D
    let denominator := scale * r.denominator
    let term := r.factorial * power
    let scaled := scale * r.numerator
    ⟨power, factorial, denominator, scaled + term,
      r.multiplications + 6, r.additions + 1⟩

/-- An unreduced signed integer fraction. No hidden Rat normalization. -/
structure GaussianLogFraction where
  numerator : ℤ
  denominator : ℕ

/-- Range-reduced logarithm using two fraction-free Taylor loops.
The common denominator and signed combination are computed explicitly. -/
def gaussianIntegerLogFraction (e v s : ℕ) : GaussianLogFraction :=
  let m := v.size
  let D := 2 ^ m
  let n := gaussianLogTerms e v s
  let a := gaussianLogIntegerRun (D - v) D n
  let c := gaussianLogIntegerRun 1 2 n
  let w := (m : ℤ) - (e : ℤ)
  ⟨-((a.numerator : ℤ) * c.denominator) + w * c.numerator * a.denominator,
    a.denominator * c.denominator⟩

/-- The log output is now one signed integer division of an unreduced
fraction, after its finite integer-only Taylor computation. -/
def gaussianIntegerDyadicLog (e v b : ℕ) : GaussianDyadicScalar :=
  let r := gaussianIntegerLogFraction e v (b + 2)
  (((2 : ℤ) ^ b * r.numerator) / (r.denominator : ℤ), 0)

/-- Proof-only list of data operands and results at a Taylor step. It
includes unreduced products; the executing loop never allocates this list. -/
def gaussianLogIntegerWork (A D : ℕ) : ℕ → List ℕ
  | 0 => [A, D, 1, 0]
  | n + 1 =>
    let r := gaussianLogIntegerRun A D n
    let power := r.power * A
    let scale := (n + 1) * D
    [A, D, n + 1, r.power, r.factorial, r.denominator, r.numerator,
      power, (n + 1) * r.factorial, scale, scale * r.denominator,
      r.factorial * power, scale * r.numerator, scale * r.numerator + r.factorial * power]

/-- Polynomial word budget in loop length and input denominator bit length. -/
def gaussianLogLoopBits (D n : ℕ) : ℕ := (n + 2) * (D.size + (n + 2).size + 2)

/-- All signed data in the final log combination and downward conversion.
The two loop work lists are audited separately. No runtime trace is built. -/
def gaussianIntegerLogWork (e v b : ℕ) : List ℤ :=
  let m := v.size
  let n := gaussianLogTerms e v (b + 2)
  let a := gaussianLogIntegerRun (2 ^ m - v) (2 ^ m) n
  let c := gaussianLogIntegerRun 1 2 n
  let w := (m : ℤ) - e
  let ac := (a.numerator : ℤ) * c.denominator
  let wc := w * c.numerator
  let wca := wc * a.denominator
  let numerator := -ac + wca
  let denominator : ℤ := a.denominator * c.denominator
  [(m : ℤ), (e : ℤ), (v : ℤ), w, a.numerator, a.denominator, c.numerator, c.denominator,
    ac, wc, wca, -ac, numerator, denominator, (2 : ℤ) ^ b,
    (2 : ℤ) ^ b * numerator, ((2 : ℤ) ^ b * numerator) / denominator]

/-- Compact public word budget for the full integer log at precision b.
It uses v.size, not v, and never builds powers merely to measure their size. -/
def gaussianIntegerLogBits (e v b : ℕ) : ℕ :=
  let n := gaussianLogTerms e v (b + 2)
  (n + 2) * (v.size + (n + 2).size + 3) +
    (n + 2) * ((n + 2).size + 4) + b + (v.size + e + 1).size + v.size + 4

/-- Value, Taylor cutoff and core arithmetic from one integer-log execution.
Power/size generation, unary signs, loop control and bit implementation are separate. -/
structure GaussianCountedLogResult where
  value : GaussianDyadicScalar
  terms : ℕ
  arithmetic : GaussianFFTArithmetic

/-- Two shared integer loops and one final division. The counters are
read from those same two executions; no rational/GCD primitive is called. -/
def gaussianCountedIntegerLog (e v b : ℕ) : GaussianCountedLogResult :=
  let m := v.size
  let D := 2 ^ m
  let n := gaussianLogTerms e v (b + 2)
  let a := gaussianLogIntegerRun (D - v) D n
  let c := gaussianLogIntegerRun 1 2 n
  let w := (m : ℤ) - e
  let numerator := -((a.numerator : ℤ) * c.denominator) + w * c.numerator * a.denominator
  let denominator : ℤ := a.denominator * c.denominator
  ⟨(((2 : ℤ) ^ b * numerator) / denominator, 0), n,
    ⟨a.multiplications + c.multiplications + 5, a.additions + c.additions + 2, 1⟩⟩

structure GaussianLogIntegerPipelineRun (d : ℕ) where
  output : GaussianDyadicInput d
  fftArithmetic : GaussianFFTArithmetic
  logArithmetic : GaussianFFTArithmetic
  logTerms : ℕ

/-- Shared pipeline with the fraction-free log kernel. The exp and generated
phase backends remain rational. Only the log backend and its ledger change. -/
def generalFloorLogIntegerPipeline (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : GaussianLogIntegerPipelineRun d :=
  let P := gaussianCompactPrecisions k s v
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k t1
    (fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
  let logs := first.values.map (fun z => gaussianCountedIntegerLog (2 * P.first + s)
    (gaussianIntegerDefect P.first s z).toNat P.log)
  let second := gaussianSharedFFT ((2 : ℤ) ^ P.log) k t2 (fun j => logs[j.val].value)
  let bins := gaussianHalfBins k second.values
  let third := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.half) k t3 (fun j => bins[j.val])
  let samples := third.values.map (fun z => gaussianDyadicExp P.half z (2 ^ k * (s + 1) + 1) P.last)
  let fourth := gaussianSharedFFT ((2 : ℤ) ^ P.last) k t4 (fun j => samples[j.val])
  let output : GaussianDyadicInput d :=
    ⟨P.last + k, fun i => (fourth.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  ⟨output, gaussianAddArithmetic
    (gaussianAddArithmetic (gaussianFFTArithmetic k first) (gaussianFFTArithmetic k second))
    (gaussianAddArithmetic (gaussianFFTArithmetic k third) (gaussianFFTArithmetic k fourth)),
    ⟨∑ j : Fin (2 ^ k), logs[j.val].arithmetic.multiplications,
      ∑ j : Fin (2 ^ k), logs[j.val].arithmetic.additions,
      ∑ j : Fin (2 ^ k), logs[j.val].arithmetic.divisions⟩,
    ∑ j : Fin (2 ^ k), logs[j.val].terms⟩

/-- Finite input driver with shared FFTs, array tables and integer-only log. -/
def generalFloorLogIntegerOutput (d t : ℕ) (input : GaussianDyadicInput d) : GaussianDyadicInput d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianCompactPrecisions k s v
  (generalFloorLogIntegerPipeline d k s v (gaussianArrayTwiddles P.first k)
    (gaussianArrayTwiddles P.log k) (gaussianArrayTwiddles P.half k)
    (gaussianArrayTwiddles P.last k) (gaussianReencode input P.first)).output

/-- Public bound on the binary length of a computed defect numerator. -/
def gaussianLogStageInputBits (k s v : ℕ) : ℕ :=
  2 * (gaussianCompactPrecisions k s v).first + s + 4 * k + 3

/-- Common upper bound on every sample's Taylor cutoff. No sample is read. -/
def gaussianLogStageTerms (k s v : ℕ) : ℕ :=
  let P := gaussianCompactPrecisions k s v
  P.log + 4 + (gaussianLogStageInputBits k s v + 2 * P.first + s + 1).size

/-- Uniform integer-log word budget derived from public pipeline parameters. -/
def gaussianLogStageBits (k s v : ℕ) : ℕ :=
  let P := gaussianCompactPrecisions k s v
  let M := gaussianLogStageInputBits k s v
  let n := gaussianLogStageTerms k s v
  (n + 2) * (M + (n + 2).size + 3) + (n + 2) * ((n + 2).size + 4) +
    P.log + (M + 2 * P.first + s + 1).size + M + 4

/-- Same first-stage defect data as the shared pipeline, exposed for proofs
of cutoff and work bounds. Execution does not allocate an audit trace. -/
def gaussianLogStageInputs (d k s v : ℕ) (input : GaussianDyadicInput d) : Vector ℕ (2 ^ k) :=
  let P := gaussianCompactPrecisions k s v
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k (gaussianArrayTwiddles P.first k)
    (fun j => if h : j.val < d + 1 then gaussianReencode input P.first ⟨j.val, h⟩ else (0, 0))
  first.values.map (fun z => (gaussianIntegerDefect P.first s z).toNat)

/-- Exact integer complex multiplication: no denominator and no division. -/
def gaussianIntegerMul (x y : GaussianDyadicScalar) : GaussianDyadicScalar :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Multiply both signed components by the same natural scale. -/
def gaussianIntegerScale (D : ℕ) (x : GaussianDyadicScalar) : GaussianDyadicScalar :=
  ((D : ℤ) * x.1, (D : ℤ) * x.2)

/-- Rational interpretation of an unreduced common-denominator pair.
Only correctness proofs use this interpretation; the integer kernels do not. -/
def gaussianFractionValue (x : GaussianDyadicScalar) (D : ℕ) : GaussianRat :=
  ((x.1 : ℚ) / D, (x.2 : ℚ) / D)

structure GaussianExpIntegerState where
  power : GaussianDyadicScalar
  numerator : GaussianDyadicScalar
  denominator : ℕ
  multiplications : ℕ
  additions : ℕ

/-- Fraction-free complex Taylor recurrence. Both the current Taylor term
and the partial sum have denominator D^n*n!. Each step performs eight integer
products and four signed additions; no division or GCD occurs in the loop. -/
def gaussianExpIntegerRun (x : GaussianDyadicScalar) (D : ℕ) : ℕ → GaussianExpIntegerState
  | 0 => ⟨(1, 0), (0, 0), 1, 0, 0⟩
  | n + 1 =>
    let r := gaussianExpIntegerRun x D n
    let scale := (n + 1) * D
    ⟨gaussianIntegerMul r.power x,
      gaussianIntegerScale scale (gaussianScalarAdd r.numerator r.power),
      scale * r.denominator, r.multiplications + 8, r.additions + 4⟩

structure GaussianIntegerFraction where
  numerator : GaussianDyadicScalar
  denominator : ℕ

structure GaussianIntegerSquareResult where
  value : GaussianIntegerFraction
  multiplications : ℕ
  additions : ℕ

/-- Exact shared-denominator squaring. The denominator is squared once;
all arithmetic stays in integers, without rational reduction. -/
def gaussianIntegerSquareRun (x : GaussianIntegerFraction) : ℕ → GaussianIntegerSquareResult
  | 0 => ⟨x, 0, 0⟩
  | h + 1 =>
    let r := gaussianIntegerSquareRun x h
    ⟨⟨gaussianIntegerMul r.value.numerator r.value.numerator,
      r.value.denominator * r.value.denominator⟩,
      r.multiplications + 5, r.additions + 2⟩

/-- Exact integer version of the old range-reduced rational exp algorithm.
The cutoff and number of squarings are unchanged. -/
def gaussianIntegerExpFraction (a : ℕ) (x : GaussianDyadicScalar) (B s : ℕ) : GaussianIntegerFraction :=
  let h := gaussianExpScale B
  let r := gaussianExpIntegerRun x (2 ^ (a + h)) (gaussianExpTerms B s)
  (gaussianIntegerSquareRun ⟨r.numerator, r.denominator⟩ h).value

/-- Two final signed divisions produce the same downward-rounded output.
No rational arithmetic executes in this exp backend. -/
def gaussianIntegerDyadicExp (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) : GaussianDyadicScalar :=
  let r := gaussianIntegerExpFraction a x B (b + 2)
  (((2 : ℤ) ^ b * r.numerator.1) / (r.denominator : ℤ),
    ((2 : ℤ) ^ b * r.numerator.2) / (r.denominator : ℤ))

structure GaussianCountedExpResult where
  value : GaussianDyadicScalar
  terms : ℕ
  squarings : ℕ
  arithmetic : GaussianFFTArithmetic

/-- Same actual two integer loops and final divisions, with a core ledger.
Parameter powers, indices, allocation and the implementation of arithmetic
are excluded; no GCD normalization is needed by these loops. -/
def gaussianCountedIntegerExp (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) : GaussianCountedExpResult :=
  let h := gaussianExpScale B
  let n := gaussianExpTerms B (b + 2)
  let r := gaussianExpIntegerRun x (2 ^ (a + h)) n
  let q := gaussianIntegerSquareRun ⟨r.numerator, r.denominator⟩ h
  let D : ℤ := q.value.denominator
  let scale := (2 : ℤ) ^ b
  ⟨((scale * q.value.numerator.1) / D, (scale * q.value.numerator.2) / D), n, h,
    ⟨r.multiplications + q.multiplications + 2, r.additions + q.additions, 2⟩⟩

/-- Magnitude-bit bounds for signed components, not floating-point exponents. -/
def GaussianScalarBits (x : GaussianDyadicScalar) (L : ℕ) : Prop :=
  x.1.natAbs.size ≤ L ∧ x.2.natAbs.size ≤ L

/-- Retained integer Taylor data; counters are outside this data predicate. -/
def GaussianExpStateBits (r : GaussianExpIntegerState) (L : ℕ) : Prop :=
  GaussianScalarBits r.power L ∧ GaussianScalarBits r.numerator L ∧ r.denominator.size ≤ L

/-- Data integers of the step from n to n+1, including all raw products.
This list is an audit specification and is never allocated by execution. -/
def gaussianExpIntegerWork (x : GaussianDyadicScalar) (D n : ℕ) : List ℤ :=
  let r := gaussianExpIntegerRun x D n
  let scale := (n + 1) * D
  [x.1, x.2, D, (n + 1 : ℕ), r.power.1, r.power.2, r.numerator.1, r.numerator.2, r.denominator,
    r.power.1 * x.1, r.power.2 * x.2, r.power.1 * x.2, r.power.2 * x.1,
    (gaussianIntegerMul r.power x).1, (gaussianIntegerMul r.power x).2,
    (gaussianScalarAdd r.numerator r.power).1, (gaussianScalarAdd r.numerator r.power).2,
    scale, (scale * r.denominator : ℕ),
    (gaussianIntegerScale scale (gaussianScalarAdd r.numerator r.power)).1,
    (gaussianIntegerScale scale (gaussianScalarAdd r.numerator r.power)).2]

/-- Polynomial word budget for the integer Taylor recurrence. -/
def gaussianExpLoopBits (x : GaussianDyadicScalar) (D n : ℕ) : ℕ :=
  (n + 1) * (x.1.natAbs.size + x.2.natAbs.size + D.size + (n + 1).size + 2)

/-- Retained numerator and denominator bits of an unreduced fraction. -/
def GaussianFractionBits (x : GaussianIntegerFraction) (L : ℕ) : Prop :=
  GaussianScalarBits x.numerator L ∧ x.denominator.size ≤ L

/-- Squaring step operands and results, excluding structural indices. -/
def gaussianIntegerSquareWork (x : GaussianIntegerFraction) (h : ℕ) : List ℤ :=
  let r := (gaussianIntegerSquareRun x h).value
  [r.numerator.1, r.numerator.2, r.denominator,
    r.numerator.1 * r.numerator.1, r.numerator.2 * r.numerator.2,
    r.numerator.1 * r.numerator.2, r.numerator.2 * r.numerator.1,
    (gaussianIntegerMul r.numerator r.numerator).1, (gaussianIntegerMul r.numerator r.numerator).2,
    (r.denominator * r.denominator : ℕ)]

/-- Full exp word budget, including range-restoration squaring and final
scaled numerators. The integer bit length of input x is read, not an oracle. -/
def gaussianIntegerExpBits (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) : ℕ :=
  let h := gaussianExpScale B
  let n := gaussianExpTerms B (b + 2)
  let T := (n + 1) * (x.1.natAbs.size + x.2.natAbs.size + (a + h + 1) + (n + 1).size + 2)
  2 ^ h * (T + 1) + b + 2

/-- Final integer exp division operands and outputs. -/
def gaussianIntegerExpWork (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) : List ℤ :=
  let r := gaussianIntegerExpFraction a x B (b + 2)
  let D : ℤ := r.denominator
  let scale := (2 : ℤ) ^ b
  [r.numerator.1, r.numerator.2, D, scale, scale * r.numerator.1, scale * r.numerator.2,
    (scale * r.numerator.1) / D, (scale * r.numerator.2) / D]

structure GaussianIntegerKernelsRun (d : ℕ) where
  output : GaussianDyadicInput d
  fftArithmetic : GaussianFFTArithmetic
  logArithmetic : GaussianFFTArithmetic
  expArithmetic : GaussianFFTArithmetic
  logTerms : ℕ
  expTerms : ℕ
  expSquarings : ℕ

/-- Shared FFT, fraction-free log and exp in one execution. Generated
phase tables and source re-encoding remain separate; the ledgers count
only the named core numerical kernels, not total bit-machine operations. -/
def generalFloorIntegerKernelsPipeline (d k s v : ℕ) (t1 t2 t3 t4 : GaussianTwiddleTable k)
    (x : Fin (d + 1) → GaussianDyadicScalar) : GaussianIntegerKernelsRun d :=
  let P := gaussianCompactPrecisions k s v
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k t1
    (fun j => if h : j.val < d + 1 then x ⟨j.val, h⟩ else (0, 0))
  let logs := first.values.map (fun z => gaussianCountedIntegerLog (2 * P.first + s)
    (gaussianIntegerDefect P.first s z).toNat P.log)
  let second := gaussianSharedFFT ((2 : ℤ) ^ P.log) k t2 (fun j => logs[j.val].value)
  let bins := gaussianHalfBins k second.values
  let third := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.half) k t3 (fun j => bins[j.val])
  let samples := third.values.map (fun z => gaussianCountedIntegerExp P.half z (2 ^ k * (s + 1) + 1) P.last)
  let fourth := gaussianSharedFFT ((2 : ℤ) ^ P.last) k t4 (fun j => samples[j.val].value)
  let output : GaussianDyadicInput d :=
    ⟨P.last + k, fun i => (fourth.values[(Fin.ofNat (2 ^ k) i.val).val]).1,
      fun i => (fourth.values[(Fin.ofNat (2 ^ k) i.val).val]).2⟩
  ⟨output, gaussianAddArithmetic
    (gaussianAddArithmetic (gaussianFFTArithmetic k first) (gaussianFFTArithmetic k second))
    (gaussianAddArithmetic (gaussianFFTArithmetic k third) (gaussianFFTArithmetic k fourth)),
    ⟨∑ j : Fin (2 ^ k), logs[j.val].arithmetic.multiplications,
      ∑ j : Fin (2 ^ k), logs[j.val].arithmetic.additions,
      ∑ j : Fin (2 ^ k), logs[j.val].arithmetic.divisions⟩,
    ⟨∑ j : Fin (2 ^ k), samples[j.val].arithmetic.multiplications,
      ∑ j : Fin (2 ^ k), samples[j.val].arithmetic.additions,
      ∑ j : Fin (2 ^ k), samples[j.val].arithmetic.divisions⟩,
    ∑ j : Fin (2 ^ k), logs[j.val].terms,
    ∑ j : Fin (2 ^ k), samples[j.val].terms,
    ∑ j : Fin (2 ^ k), samples[j.val].squarings⟩

/-- Raw finite input with integer FFT/log/exp kernels. Rational table
generation is reused, not relabelled as an integer-only phase backend. -/
def generalFloorIntegerKernelsOutput (d t : ℕ) (input : GaussianDyadicInput d) : GaussianDyadicInput d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianCompactPrecisions k s v
  (generalFloorIntegerKernelsPipeline d k s v (gaussianArrayTwiddles P.first k)
    (gaussianArrayTwiddles P.log k) (gaussianArrayTwiddles P.half k)
    (gaussianArrayTwiddles P.last k) (gaussianReencode input P.first)).output

/-- The same third-FFT values that feed exp, exposed for audits. The
driver does not evaluate this separate representation a second time. -/
def gaussianExpStageInputs (d k s v : ℕ) (input : GaussianDyadicInput d) : Vector GaussianDyadicScalar (2 ^ k) :=
  let P := gaussianCompactPrecisions k s v
  let first := gaussianSharedPositiveFFT ((2 : ℤ) ^ P.first) k (gaussianArrayTwiddles P.first k)
    (fun j => if h : j.val < d + 1 then gaussianReencode input P.first ⟨j.val, h⟩ else (0, 0))
  let logs := first.values.map (fun z => gaussianCountedIntegerLog (2 * P.first + s)
    (gaussianIntegerDefect P.first s z).toNat P.log)
  let second := gaussianSharedFFT ((2 : ℤ) ^ P.log) k (gaussianArrayTwiddles P.log k) (fun j => logs[j.val].value)
  let bins := gaussianHalfBins k second.values
  (gaussianSharedPositiveFFT ((2 : ℤ) ^ P.half) k (gaussianArrayTwiddles P.half k) (fun j => bins[j.val])).values

/-- Public component word budget for each actual exp input. -/
def gaussianExpStageInputBits (k s v : ℕ) : ℕ :=
  (gaussianCompactPrecisions k s v).half + (2 ^ k * (s + 1) + 1).size + 1

/-- Full exp word budget from public parameters, not a measured output. -/
def gaussianExpStageBits (k s v : ℕ) : ℕ :=
  let P := gaussianCompactPrecisions k s v
  let B := 2 ^ k * (s + 1) + 1
  let h := gaussianExpScale B
  let n := gaussianExpTerms B (P.last + 2)
  let T := (n + 1) * (2 * gaussianExpStageInputBits k s v + (P.half + h + 1) + (n + 1).size + 2)
  2 ^ h * (T + 1) + P.last + 2

/-- Re-encode one signed dyadic numerator using only the precision difference.
No rational constructor or GCD executes; decreasing precision rounds downward. -/
def gaussianShiftScalar (e b : ℕ) (n : ℤ) : ℤ :=
  if e ≤ b then n * (2 : ℤ) ^ (b - e) else n / (2 : ℤ) ^ (e - b)

/-- Integer-only conversion of the original finite coefficient array. -/
def gaussianShiftReencode {d : ℕ} (input : GaussianDyadicInput d) (b : ℕ) :
    Fin (d + 1) → GaussianDyadicScalar := fun i =>
  (gaussianShiftScalar input.precision b (input.realNumerator i),
    gaussianShiftScalar input.precision b (input.imagNumerator i))

/-- Data operands of the executed shift/multiply or shift/divide operation.
Power construction internals and structural arithmetic are not traced. -/
def gaussianShiftWork (e b : ℕ) (n : ℤ) : List ℤ :=
  let delta := if e ≤ b then b - e else e - b
  [n, (2 : ℤ) ^ delta, gaussianShiftScalar e b n]

/-- Raw finite-input driver with integer coefficient conversion and integer
FFT/log/exp kernels. The independently generated phase tables remain rational. -/
def generalFloorShiftIntegerOutput (d t : ℕ) (input : GaussianDyadicInput d) : GaussianDyadicInput d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianCompactPrecisions k s v
  (generalFloorIntegerKernelsPipeline d k s v (gaussianArrayTwiddles P.first k)
    (gaussianArrayTwiddles P.log k) (gaussianArrayTwiddles P.half k)
    (gaussianArrayTwiddles P.last k) (gaussianShiftReencode input P.first)).output

/-- Public size parameter for polynomial numerical-kernel word bounds.
It is not the full bit length of an arbitrary source encoding or a machine cost. -/
def gaussianKernelSize (k s v : ℕ) : ℕ := 2 ^ k * (s + 1) + k + s + v + 16

/-- Shared integer Cayley seed for the rational angle a/D. The two squares
and a*D are stored once; no division, Rat construction or GCD is executed.
A positive D is required only by the semantic theorem. -/
def gaussianIntegerCayleySeed (a : ℤ) (D : ℕ) : GaussianIntegerFraction :=
  let aa := a.natAbs * a.natAbs
  let dd := D * D
  let ad := a * (D : ℤ)
  ⟨((dd : ℤ) - (aa : ℤ), 2 * ad), dd + aa⟩

/-- Proof-only data audit of the seed, including raw squares and products.
Absolute-value conversion, allocation and machine arithmetic are not counted. -/
def gaussianCayleySeedWork (a : ℤ) (D : ℕ) : List ℤ :=
  let aa := a.natAbs * a.natAbs
  let dd := D * D
  let ad := a * (D : ℤ)
  [a, (D : ℤ), (a.natAbs : ℤ), 2, (aa : ℤ), (dd : ℤ), ad,
    2 * ad, (dd : ℤ) - (aa : ℤ), ((dd + aa : ℕ) : ℤ)]

/-- Data-word bound for integer Cayley initialization, including zero data. -/
def gaussianCayleySeedBits (a : ℤ) (D : ℕ) : ℕ :=
  2 * (a.natAbs.size + D.size) + 3

/-- Integer counterpart of countedCayleyPhase(a/D,k): scale the denominator
before the seed, then reuse the exact integer square loop. No pi generator
is supplied here; this does not replace the complete generated twiddle driver.
The returned counters are those of the square loop, not initialization. -/
def gaussianIntegerCayleyPhase (a : ℤ) (D k : ℕ) : GaussianIntegerSquareResult :=
  gaussianIntegerSquareRun (gaussianIntegerCayleySeed a (D * 2 ^ (k + 1))) k


/-- Fraction-free reciprocal-arctan state. The common denominator is
D^(2n) times the product of the first n positive odd integers. -/
structure GaussianAtanIntegerState where
  weight : ℕ
  denominator : ℕ
  numerator : ℤ
  sign : ℤ
  multiplications : ℕ
  additions : ℕ

/-- Actual integer Machin-series recurrence. Each step uses seven integer
products and one signed sum; index construction and negation are separate. -/
def gaussianAtanIntegerRun (D : ℕ) : ℕ → GaussianAtanIntegerState
  | 0 => ⟨1, 1, 0, 1, 0, 0⟩
  | n + 1 =>
    let r := gaussianAtanIntegerRun D n
    let odd := 2 * n + 1
    let square := D * D
    let scale := square * odd
    let term := D * r.weight
    ⟨odd * r.weight, scale * r.denominator,
      (scale : ℤ) * r.numerator + r.sign * term, -r.sign,
      r.multiplications + 7, r.additions + 1⟩

/-- The same Machin approximation as piRatApprox, with no Rat/GCD execution. -/
def gaussianIntegerPi (k : ℕ) : GaussianLogFraction :=
  let a := gaussianAtanIntegerRun 5 (k + 3)
  let c := gaussianAtanIntegerRun 239 (k + 3)
  ⟨16 * a.numerator * c.denominator - 4 * c.numerator * a.denominator,
    a.denominator * c.denominator⟩


/-- Dyadic rounding of -2*pi*j/2^(level+1), using a supplied shared integer
Machin fraction. The angle remains on the negative half-circle. -/
def gaussianIntegerPhaseAngle (r : GaussianLogFraction) (p level j : ℕ) : ℤ :=
  ((2 : ℤ) ^ p * (-2 * r.numerator * j)) / (r.denominator * 2 ^ (level + 1) : ℕ)

/-- Clip one numerator to the closed unit interval at precision b. -/
def gaussianClampScalar (b : ℕ) (n : ℤ) : ℤ :=
  max (-(2 : ℤ) ^ b) (min ((2 : ℤ) ^ b) n)

def gaussianClampPair (b : ℕ) (x : GaussianDyadicScalar) : GaussianDyadicScalar :=
  (gaussianClampScalar b x.1, gaussianClampScalar b x.2)

/-- A direct finite exponential replaces precision-many exact Cayley squares.
The exp amplitude bound is the constant 8, independent of table length. -/
def gaussianDirectTwiddle (r : GaussianLogFraction) (b level j : ℕ) : GaussianDyadicScalar :=
  let p := b + 4
  let y := gaussianIntegerPhaseAngle r p level j
  let e := gaussianIntegerDyadicExp p (0, y) 8 p
  gaussianClampPair b (gaussianShiftScalar p b e.1, gaussianShiftScalar p b e.2)

/-- One integer Machin fraction is shared by all entries of a generated table.
Entries are computed independently and stored in arrays. No Rat/GCD executes. -/
def gaussianDirectTwiddles (b k : ℕ) : GaussianTwiddleTable k :=
  let pi := gaussianIntegerPi (b + 4)
  let levels := Vector.ofFn (fun l : Fin k =>
    (Vector.ofFn (fun j : Fin (2 ^ l.val) => gaussianDirectTwiddle pi b l.val j.val)).toArray)
  fun l j => (levels[l.val][j.val]?).getD (0, 0)

/-- Whole finite-data driver with integer pi, table exponentials, input
conversion and FFT/log/exp kernels. This is not a total bit-time theorem. -/
def generalFloorDirectPhaseOutput (d t : ℕ) (input : GaussianDyadicInput d) : GaussianDyadicInput d :=
  let s := t + 5
  let k := gaussianSqrtGrid d s
  let v := s + (d + 1).size + 2
  let P := gaussianCompactPrecisions k s v
  (generalFloorIntegerKernelsPipeline d k s v (gaussianDirectTwiddles P.first k)
    (gaussianDirectTwiddles P.log k) (gaussianDirectTwiddles P.half k)
    (gaussianDirectTwiddles P.last k) (gaussianShiftReencode input P.first)).output


/-- The sign has its fixed one-bit magnitude; all other state fields use U. -/
def GaussianAtanStateBits (r : GaussianAtanIntegerState) (U : ℕ) : Prop :=
  r.weight.size ≤ U ∧ r.denominator.size ≤ U ∧ r.numerator.natAbs.size ≤ U ∧ r.sign.natAbs.size ≤ 1

/-- Actual arctan step data, including all pre-addition products. Proof only. -/
def gaussianAtanIntegerWork (D n : ℕ) : List ℤ :=
  let r := gaussianAtanIntegerRun D n
  let odd := 2 * n + 1
  let square := D * D
  let scale := square * odd
  let term := D * r.weight
  [(D : ℤ), (odd : ℤ), (square : ℤ), (scale : ℤ), (r.weight : ℤ), (r.denominator : ℤ),
    r.numerator, r.sign, (term : ℤ), r.sign * term, (scale : ℤ) * r.numerator,
    (scale : ℤ) * r.numerator + r.sign * term, ((odd * r.weight : ℕ) : ℤ),
    ((scale * r.denominator : ℕ) : ℤ)]

def gaussianAtanBits (D n : ℕ) : ℕ := (n + 1) * (2 * D.size + (2 * n + 1).size + 4)

/-- Signed data of the final Machin combination; the two loops are separate. -/
def gaussianPiWork (k : ℕ) : List ℤ :=
  let a := gaussianAtanIntegerRun 5 (k + 3)
  let c := gaussianAtanIntegerRun 239 (k + 3)
  [a.numerator, a.denominator, c.numerator, c.denominator, 16, 4,
    16 * a.numerator, 16 * a.numerator * c.denominator, 4 * c.numerator,
    4 * c.numerator * a.denominator, (gaussianIntegerPi k).numerator,
    ((gaussianIntegerPi k).denominator : ℤ)]

def gaussianPiBits (k : ℕ) : ℕ := gaussianAtanBits 5 (k + 3) + gaussianAtanBits 239 (k + 3) + 8

/-- Data operands of phase-angle formation, including the numerator before
integer division. Power-construction internals and array indices are separate. -/
def gaussianPhaseAngleWork (r : GaussianLogFraction) (p level j : ℕ) : List ℤ :=
  let num := -2 * r.numerator * j
  let den := r.denominator * 2 ^ (level + 1)
  [r.numerator, r.denominator, (j : ℤ), -2, (2 : ℤ) ^ p, (2 : ℤ) ^ (level + 1),
    -2 * r.numerator, num, (den : ℤ), (2 : ℤ) ^ p * num,
    gaussianIntegerPhaseAngle r p level j]

/-- Polynomial word envelope of one direct phase entry, including shared pi. -/
def gaussianDirectPhaseBits (b level : ℕ) : ℕ := 512 * (b + level + 80) ^ 2

/-- Proof-only audit of both pi loops, its combination, angle conversion,
exp Taylor/squaring/final division and both precision conversions. This
predicate inspects exactly the finite data used by the direct entry. -/
def GaussianDirectPhaseWorkBounded (b level j W : ℕ) : Prop :=
  let p := b + 4
  let pi := gaussianIntegerPi p
  let y := gaussianIntegerPhaseAngle pi p level j
  let h := gaussianExpScale 8
  let n := gaussianExpTerms 8 (p + 2)
  let r := gaussianExpIntegerRun (0, y) (2 ^ (p + h)) n
  let e := gaussianIntegerDyadicExp p (0, y) 8 p
  (∀ i : ℕ, i < p + 3 → ∀ z ∈ gaussianAtanIntegerWork 5 i, z.natAbs.size ≤ W) ∧
  (∀ i : ℕ, i < p + 3 → ∀ z ∈ gaussianAtanIntegerWork 239 i, z.natAbs.size ≤ W) ∧
  (∀ z ∈ gaussianPiWork p, z.natAbs.size ≤ W) ∧
  (∀ z ∈ gaussianPhaseAngleWork pi p level j, z.natAbs.size ≤ W) ∧
  (∀ i : ℕ, i < n → ∀ z ∈ gaussianExpIntegerWork (0, y) (2 ^ (p + h)) i, z.natAbs.size ≤ W) ∧
  (∀ i : ℕ, i < h → ∀ z ∈ gaussianIntegerSquareWork ⟨r.numerator, r.denominator⟩ i, z.natAbs.size ≤ W) ∧
  (∀ z ∈ gaussianIntegerExpWork p (0, y) 8 p, z.natAbs.size ≤ W) ∧
  (∀ z ∈ gaussianShiftWork p b e.1, z.natAbs.size ≤ W) ∧
  (∀ z ∈ gaussianShiftWork p b e.2, z.natAbs.size ≤ W)


structure GaussianCountedPi where
  value : GaussianLogFraction
  arithmetic : GaussianFFTArithmetic

/-- Counted Machin computation shares the two actual integer-series runs.
Index arithmetic, signs, power generation and counter maintenance are separate. -/
def gaussianCountedPi (k : ℕ) : GaussianCountedPi :=
  let a := gaussianAtanIntegerRun 5 (k + 3)
  let c := gaussianAtanIntegerRun 239 (k + 3)
  ⟨⟨16 * a.numerator * c.denominator - 4 * c.numerator * a.denominator,
    a.denominator * c.denominator⟩,
    ⟨a.multiplications + c.multiplications + 5, a.additions + c.additions + 1, 0⟩⟩

structure GaussianCountedPhaseEntry where
  value : GaussianDyadicScalar
  arithmetic : GaussianFFTArithmetic

/-- Same direct entry with counters from its actual exp run. The four angle
products and one angle quotient are included, as are two precision-drop divisions.
Power generation, clamp comparisons and structural operations are separate. -/
def gaussianCountedPhaseEntry (r : GaussianLogFraction) (b level j : ℕ) : GaussianCountedPhaseEntry :=
  let p := b + 4
  let y := gaussianIntegerPhaseAngle r p level j
  let e := gaussianCountedIntegerExp p (0, y) 8 p
  ⟨gaussianClampPair b (gaussianShiftScalar p b e.value.1, gaussianShiftScalar p b e.value.2),
    ⟨e.arithmetic.multiplications + 4, e.arithmetic.additions, e.arithmetic.divisions + 3⟩⟩

structure GaussianCountedDirectTable (k : ℕ) where
  table : GaussianTwiddleTable k
  arithmetic : GaussianFFTArithmetic

/-- One actual shared pi and stored per-entry executions supply both the table
and the aggregate core ledger. Even k=0 includes the pi computation. -/
def gaussianCountedDirectTable (b k : ℕ) : GaussianCountedDirectTable k :=
  let pi := gaussianCountedPi (b + 4)
  let rows := Vector.ofFn (fun l : Fin k =>
    (Vector.ofFn (fun j : Fin (2 ^ l.val) => gaussianCountedPhaseEntry pi.value b l.val j.val)).toArray)
  let entry := fun (l : Fin k) (j : Fin (2 ^ l.val)) =>
    (rows[l.val][j.val]?).getD (⟨(0, 0), ⟨0, 0, 0⟩⟩ : GaussianCountedPhaseEntry)
  ⟨fun l j => (entry l j).value,
    ⟨pi.arithmetic.multiplications + ∑ l : Fin k, ∑ j : Fin (2 ^ l.val), (entry l j).arithmetic.multiplications,
      pi.arithmetic.additions + ∑ l : Fin k, ∑ j : Fin (2 ^ l.val), (entry l j).arithmetic.additions,
      pi.arithmetic.divisions + ∑ l : Fin k, ∑ j : Fin (2 ^ l.val), (entry l j).arithmetic.divisions⟩⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
