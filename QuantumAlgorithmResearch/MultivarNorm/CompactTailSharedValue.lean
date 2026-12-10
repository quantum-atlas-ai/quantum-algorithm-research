module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailSharedData

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # The cached driver's values equal the original stored tail program -/
namespace QuantumAlgorithmResearch.MultivarNorm.CompactTailShared
open Matrix GaussianStructural

theorem conjugates_value {r : ℕ} (v : Vector GaussianRational r) (i : Fin r) :
    (conjugates v).value[i]=star v[i] := by
  simp [conjugates,tabulate]

@[simp] theorem adjoints_value {k r : ℕ} (A : Vector (GaussianRationalTable r) k) :
    (adjoints A).value=compactTailStepAdjTables A := by
  apply Vector.ext
  intro j hj
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro l hl
  simp [adjoints,table,tabulate,compactTailStepAdjTables,gaussianRationalTable,
    gaussianRationalTableMatrix,Matrix.conjTranspose_apply]

@[simp] theorem outer_value {r : ℕ} (v : Vector GaussianRational r) :
    (outer v (conjugates v).value).value=compactTailOuterTable v := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro l hl
  simp [outer,table,tabulate,conjugates,compactTailOuterTable,gaussianRationalTable]

@[simp] theorem lefts_value {k r : ℕ} (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) :
    (lefts A Y).value=compactTailStepLeftTables A Y := by
  apply Vector.ext
  intro j hj
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro l hl
  simp [lefts,table,tabulate,compactTailStepLeftTables,gaussianRationalTable,
    gaussianRationalTableMatrix,Matrix.mul_apply]

@[simp] theorem products_value {k r : ℕ} (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) :
    (products (compactTailStepLeftTables A Y) (compactTailStepAdjTables A)).value=
      compactTailStepTermTables A Y := by
  apply Vector.ext
  intro j hj
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro l hl
  simp [products,table,tabulate,compactTailStepTermTables,gaussianRationalTable,
    gaussianRationalTableMatrix,Matrix.mul_apply]

@[simp] theorem letters_value {k r : ℕ} (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) :
    (letters (compactTailStepTermTables A Y)).value=compactTailStepTable A Y := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro l hl
  change _=(compactTailStepTable A Y)[(⟨i,hi⟩ : Fin r)][(⟨l,hl⟩ : Fin r)]
  rw [compact_tail_step_trace_output]
  simp [letters,table,tabulate]

@[simp] theorem step_value {k r : ℕ} (A : Vector (GaussianRationalTable r) k)
    (Y : GaussianRationalTable r) :
    (step A (compactTailStepAdjTables A) Y).value=compactTailStepTable A Y := by
  simp only [step,lefts_value,products_value,letters_value]

@[simp] theorem tailAdd_value {r : ℕ} (X Y : GaussianRationalTable r) :
    (tailAdd X Y).value=compactTailAddTable X Y := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro l hl
  simp [tailAdd,table,tabulate,compactTailAddTable,gaussianRationalTable,
    gaussianRationalTableMatrix]

theorem run_value {k r : ℕ} (A : Vector (GaussianRationalTable r) k) (n : ℕ)
    (Y : GaussianRationalTable r) :
    (run A (compactTailStepAdjTables A) n Y).value=compactTailRun A n Y := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih => simp only [run,step_value,ih,tailAdd_value,compactTailRun]

/-- Unconditional value equivalence, including all zero dimensions and depths. -/
theorem driver_value {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D : ℕ) :
    (driver v A D).value=compactTailTables v A D := by
  simp only [driver,adjoints_value,outer_value,run_value,compactTailTables]

end QuantumAlgorithmResearch.MultivarNorm.CompactTailShared
