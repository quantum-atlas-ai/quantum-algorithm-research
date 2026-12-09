module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ConvexModel

/-! # Actual rational autocorrelation and double-suffix profile program

Counters arise from executed rational add/multiply primitives and compose with
the same returned value. Indexing, comparisons, integer bit/GCD work and storage
are not included in this arithmetic ledger.
-/

@[expose] public section

set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Execution value and rational arithmetic primitive counters. -/
structure RatRun (α : Type) where
  value : α
  multiplications : ℕ
  additions : ℕ

def ratReturn {α : Type} (a : α) : RatRun α := ⟨a, 0, 0⟩

def ratBind {α β : Type} (x : RatRun α) (f : α → RatRun β) : RatRun β :=
  let y := f x.value
  ⟨y.value, x.multiplications + y.multiplications, x.additions + y.additions⟩

def ratAdd (a b : ℚ) : RatRun ℚ := ⟨a + b, 0, 1⟩

def ratMul (a b : ℚ) : RatRun ℚ := ⟨a * b, 1, 0⟩

def ratSum : List (RatRun ℚ) → RatRun ℚ
  | [] => ratReturn 0
  | x :: xs => ratBind x fun a => ratBind (ratSum xs) fun b => ratAdd a b

def ratTraverse {α β : Type} (f : α → RatRun β) : List α → RatRun (List β)
  | [] => ratReturn []
  | x :: xs => ratBind (f x) fun y => ratBind (ratTraverse f xs) fun ys => ratReturn (y :: ys)

/-- Positive-lag autocorrelations. The execution ranges guarantee that total
modulo indexing never actually wraps around on a visited index. -/
def convexAutocorrelationRun {n : ℕ} (p : Fin (n + 2) → ℚ) : RatRun (List ℚ) :=
  ratTraverse (fun k => ratSum ((List.range (n + 1 - k)).map fun i =>
    ratMul (p (Fin.ofNat (n + 2) i)) (p (Fin.ofNat (n + 2) (i + k + 1)))))
    (List.range (n + 1))

/-- Process the positive lags backwards. The two returned accumulators are the
first and second suffix sums; the output list is in coefficient order. -/
def convexSuffixRun : List ℚ → RatRun (List ℚ × ℚ × ℚ)
  | [] => ratReturn ([], 0, 0)
  | a :: as => ratBind (convexSuffixRun as) fun tail =>
    ratBind (ratAdd a tail.2.1) fun s =>
    ratBind (ratAdd s tail.2.2) fun h => ratReturn (h :: tail.1, s, h)

/-- This actual program shares every pair product before double suffix addition. -/
def convexCoefficientsRun {n : ℕ} (p : Fin (n + 2) → ℚ) : RatRun (List ℚ) :=
  ratBind (convexAutocorrelationRun p) fun cs =>
    ratBind (convexSuffixRun cs) fun result => ratReturn result.1

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
