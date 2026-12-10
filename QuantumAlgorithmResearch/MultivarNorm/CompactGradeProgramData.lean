module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailProgramData

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Stored original-metric grade-coordinate production

All input vectors, inner products, quotients, and output coordinates are
Gaussian-rational tables. Zero metric norms are permitted; the final mask
selects exactly the physically nonzero columns after the response map Q.
No square root, unknown oracle, or word enumeration is used by these programs.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

abbrev CompactMetricVector (r : ℕ) := Vector GaussianRational r

def compactMetricPair {r : ℕ} (G : GaussianRationalTable r) (u v : CompactMetricVector r) : GaussianRational :=
  star (fun i : Fin r => u[i]) ⬝ᵥ (gaussianRationalTableMatrix G *ᵥ fun i : Fin r => v[i])

def compactMetricRemove {r n : ℕ} (G : GaussianRationalTable r)
    (us : Vector (CompactMetricVector r) n) (v : CompactMetricVector r) : CompactMetricVector r :=
  let numer := Vector.ofFn (fun i : Fin n => compactMetricPair G us[i] v)
  let denom := Vector.ofFn (fun i : Fin n => compactMetricPair G us[i] us[i])
  let ratios := Vector.ofFn (fun i : Fin n => numer[i]/denom[i])
  Vector.ofFn (fun j : Fin r => v[j]-∑ i : Fin n, ratios[i]*us[i][j])

def compactMetricOrthogonalRun {r c : ℕ} (G : GaussianRationalTable r) (xs : Vector (CompactMetricVector r) c) :
    (n : ℕ) → Vector (CompactMetricVector r) n
  | 0 => #v[]
  | n+1 =>
    let us := compactMetricOrthogonalRun G xs n
    let v := xs.getD n (Vector.replicate r 0)
    us.push (compactMetricRemove G us v)

noncomputable def compactMetricImage {r : ℕ} {X : Type} [_unusedFintypeX : Fintype X]
    (Q : Matrix X (Fin r) ℂ) (v : CompactMetricVector r) : EuclideanSpace ℂ X :=
  Q.toEuclideanLin (compactTailVector v)

def compactMetricColumns {r : ℕ} (M : GaussianRationalTable r) : Vector (CompactMetricVector r) r :=
  Vector.ofFn (fun j : Fin r => Vector.ofFn (fun i : Fin r => M[i][j]))

def compactMetricGradeCoords {r : ℕ} (G X Y : GaussianRationalTable r) : Vector (CompactMetricVector r) r :=
  let next := compactMetricOrthogonalRun G (compactMetricColumns Y) r
  let cols := compactMetricColumns X
  let residuals := Vector.ofFn (fun i : Fin r => compactMetricRemove G next cols[i])
  compactMetricOrthogonalRun G residuals r

def compactGradeTables {k r : ℕ} (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (G : GaussianRationalTable r)
    (D : ℕ) : Vector (Vector (CompactMetricVector r) r) D :=
  let tails := compactTailTables v A D
  Vector.ofFn (fun s : Fin D => compactMetricGradeCoords G tails[s.castSucc] tails[s.succ])

def compactMetricMask {r c : ℕ} (G : GaussianRationalTable r) (us : Vector (CompactMetricVector r) c) : Vector Bool c :=
  let norms := Vector.ofFn (fun i : Fin c => compactMetricPair G us[i] us[i])
  Vector.ofFn (fun i : Fin c => decide (norms[i] ≠ 0))

/-- The original rational certificate supplies the metric by a block trace. -/
def compactSourceMetric {B : Type} [Fintype B] {r : ℕ}
    (T : Matrix (B × Fin r) (B × Fin r) GaussianRational) : GaussianRationalTable r :=
  gaussianRationalTable (fun s t => ∑ b, T (b,s) (b,t))

end QuantumAlgorithmResearch.MultivarNorm
