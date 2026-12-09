import QuantumAlgorithmResearch.QuantumMaxCutConstructive.GaussianIterationSize
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidCanonicalIteration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec

set_option autoImplicit false
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
open RedundantCayley

example (z : Gaussian) (n : ℕ) : (square^[n]) z = loop z n :=
  GaussianIterationSize.iterate_eq_loop z n

example (z : Gaussian) (m n : ℕ) : loop (loop z m) n = loop z (m + n) :=
  GaussianIterationSize.loop_add z m n

example (q : ℕ) (j : ℤ) (d : ℕ) : phaseData q j d =
    loop (init (smallAngle q j d) d) (d + 3) :=
  GaussianIterationSize.phaseData_eq_loop q j d

example {b : ℕ} {z : Gaussian} (hz : PairBound b z) {j n : ℕ} (hjn : j ≤ n) :
    (GaussianCodec.encode ((square^[j]) z)).length ≤ 16 * (b + 1) * 8 ^ n + 24 :=
  GaussianIterationSize.trajectory_length_bound hz hjn

example {b : ℕ} {z : Gaussian} (hz : PairBound b z) (n : ℕ) :
    (natBits n ++ framed (GaussianCodec.encode z)).length ≤
      2 * n + 2 + 3 * (16 * (b + 1) * 8 ^ n + 24) :=
  GaussianIterationSize.input_length_bound hz n

example (H : ℕ) {b : ℕ} {z : Gaussian} (hz : PairBound b z) (n : ℕ) :
    Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.CanonicalIteration.budgetBase GaussianCodec.encode square
      (fun x => H * (1 + (GaussianCodec.encode x).length) ^ 6) n z ≤
      let W := 16 * (b + 1) * 8 ^ n + 24
      1 + (2 * n + 2 + 3 * W) + n + W + n * (H * (1 + W) ^ 6) + n * W :=
  GaussianIterationSize.budgetBase_bound H hz n

-- Zero iterations retain the exact eight natural fields.
example (z : Gaussian) : GaussianCodec.encode ((square^[0]) z) = GaussianCodec.encode z := rfl

example : GaussianIterationSize.width 0 0 = 40 := rfl

example (H b : ℕ) : GaussianIterationSize.sizeBase H b 0 = 3 + 4 * GaussianIterationSize.width b 0 := by
  simp [GaussianIterationSize.sizeBase]
  omega
