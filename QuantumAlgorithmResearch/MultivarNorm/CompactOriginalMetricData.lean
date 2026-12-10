module

public import QuantumAlgorithmResearch.MultivarNorm.CompactGradeProgramData

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Original selected columns and exact input prefixes

The selected indices use the actual metric-norm mask of the stored program.
Input prefixes retain the original coordinate columns. Selected complex columns
are semantic objects for inverse-Gram/minor bounds; the executed program remains
the existing rational Gram--Schmidt recurrence.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

abbrev CompactMetricActiveOriginal {r c : ℕ} (G : GaussianRationalTable r) (xs : Vector (CompactMetricVector r) c) :=
  {i : Fin c // (compactMetricMask G (compactMetricOrthogonalRun G xs c))[i]=true}

noncomputable def compactMetricSelectedColumns {r c : ℕ} (G : GaussianRationalTable r)
    (xs : Vector (CompactMetricVector r) c) : Matrix (Fin r) (CompactMetricActiveOriginal G xs) ℂ :=
  fun t i => gaussianRationalEmbed xs[i.val][t]

def compactMetricInputPrefix {r c : ℕ} (xs : Vector (CompactMetricVector r) c) (n : ℕ) (hn : n ≤ c) :
    Vector (CompactMetricVector r) n := Vector.ofFn (fun i : Fin n => xs[i.castLE hn])

end QuantumAlgorithmResearch.MultivarNorm
