module

public import QuantumAlgorithmResearch.MultivarNorm.CompactGradeProgramData

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Stored grade-frame evaluation and its computed input precision

Selected columns are normalized using executable rational square-root upper
approximations. Inactive coordinate columns are set to zero. The plan retains
all rational coefficient tables and a common positive input tolerance for Q.
Evaluating the plan on one stored Q approximation produces every grade table.
The ideal unit frames specify the target; Q approximation and total arithmetic
cost are not supplied by these definitions.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

noncomputable def compactMetricUnitColumn {r : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r) (u : CompactMetricVector r) :
    EuclideanSpace ℂ X :=
  ((Real.sqrt ((compactMetricPair G u u).re : ℝ))⁻¹ : ℂ) • compactMetricImage Q u

noncomputable def compactMetricUnitFrame {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r) (us : Vector (CompactMetricVector r) c) :
    Matrix X {i : Fin c // (compactMetricMask G us)[i]=true} ℂ :=
  fun x i => compactMetricUnitColumn Q G us[i.val] x

def compactMetricApproxColumn {r : ℕ} (G : GaussianRationalTable r) (η : ℚ)
    (u : CompactMetricVector r) : CompactMetricVector r :=
  let δ := (compactMetricPair G u u).re
  let a := rationalSqrtUpper δ (rationalSqrtPrecision δ η)
  Vector.ofFn (fun j : Fin r => (a : GaussianRational)⁻¹*u[j])

noncomputable def compactMetricApproxScale {r : ℕ} (G : GaussianRationalTable r) (η : ℚ)
    (u : CompactMetricVector r) : ℝ :=
  Real.sqrt ((compactMetricPair G u u).re : ℝ)/
    rationalSqrtUpper (compactMetricPair G u u).re (rationalSqrtPrecision (compactMetricPair G u u).re η)

noncomputable def compactMetricApproxFrame {r c : ℕ} {X : Type} [Fintype X]
    (Q : Matrix X (Fin r) ℂ) (G : GaussianRationalTable r) (η : ℚ)
    (us : Vector (CompactMetricVector r) c) : Matrix X {i : Fin c // (compactMetricMask G us)[i]=true} ℂ :=
  fun x i => compactMetricImage Q (compactMetricApproxColumn G η us[i.val]) x

def compactMetricApproxColumns {r c : ℕ} (G : GaussianRationalTable r) (η : ℚ)
    (us : Vector (CompactMetricVector r) c) : Vector (CompactMetricVector r) c :=
  let mask := compactMetricMask G us
  Vector.ofFn (fun i : Fin c => if mask[i]=true then compactMetricApproxColumn G η us[i] else Vector.replicate r 0)

def compactMetricCoordinateGuard {r c : ℕ} (vs : Vector (CompactMetricVector r) c) : ℚ :=
  ∑ i : Fin c, ∑ t : Fin r, (|vs[i][t].re|+|vs[i][t].im|)

def compactMetricEvaluate {r c n : ℕ} (Qhat : Vector (CompactMetricVector r) n)
    (vs : Vector (CompactMetricVector r) c) : Vector (CompactMetricVector c) n :=
  Vector.ofFn (fun x : Fin n => Vector.ofFn (fun i : Fin c => ∑ t : Fin r, Qhat[x][t]*vs[i][t]))

noncomputable def compactMetricCoordinates {r c : ℕ} (mask : Vector Bool c)
    (vs : Vector (CompactMetricVector r) c) : Matrix (Fin r) {i : Fin c // mask[i]=true} ℂ :=
  fun t i => gaussianRationalEmbed vs[i.val][t]

noncomputable def compactMetricInputDecode {r n : ℕ} (Qhat : Vector (CompactMetricVector r) n) : Matrix (Fin n) (Fin r) ℂ :=
  fun x t => gaussianRationalEmbed Qhat[x][t]

noncomputable def compactMetricFrameDecode {c n : ℕ} (mask : Vector Bool c)
    (out : Vector (CompactMetricVector c) n) : Matrix (Fin n) {i : Fin c // mask[i]=true} ℂ :=
  fun x i => gaussianRationalEmbed out[x][i.val]

structure CompactGradeEvalPlan (r D : ℕ) where
  coefficients : Vector (Vector (CompactMetricVector r) r) D
  tolerance : ℚ

def compactGradeEvalPlan {k r : ℕ} (v : CompactMetricVector r)
    (A : Vector (GaussianRationalTable r) k) (G : GaussianRationalTable r) (D : ℕ) (ε : ℚ) :
    CompactGradeEvalPlan r D :=
  let grades := compactGradeTables v A G D
  let coeff := grades.map (compactMetricApproxColumns G (ε/2))
  let κ := ∑ s : Fin D, compactMetricCoordinateGuard coeff[s]
  ⟨coeff,ε/(2*(κ+1))⟩

def compactGradeEvaluate {n r D : ℕ} (P : CompactGradeEvalPlan r D) (Qhat : Vector (CompactMetricVector r) n) :
    Vector (Vector (CompactMetricVector r) n) D :=
  P.coefficients.map (compactMetricEvaluate Qhat)

end QuantumAlgorithmResearch.MultivarNorm
