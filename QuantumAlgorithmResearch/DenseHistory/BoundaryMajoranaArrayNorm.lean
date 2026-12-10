import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaNormData
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailWord
import Mathlib.Data.Fin.SuccPred
set_option backward.isDefEq.respectTransparency false
/-! The same actual interleaved array supplies both the finite norm envelope
and the physical Majorana observable. Reindexing is proof-side and emits no
SWAP or routing word. The exact CAR norm identity removes any spin-dimension
factor. The empty array represents zero, not the original empty-tensor Y=I. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaArrayNorm

open Matrix BoundaryMajoranaAlgebra BoundaryMajoranaLinear
open scoped Classical BigOperators Matrix.Norms.L2Operator

def interleavedEquiv (n : ℕ) : MajoranaIndex n ≃ Fin (2*n) where
  toFun u := ⟨2*u.1.val+(if u.2 then 1 else 0),by
    have hj := u.1.isLt
    cases u.2 <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega⟩
  invFun j := (⟨j.val/2,by have hj := j.isLt;omega⟩,decide (j.val%2=1))
  left_inv := by
    rintro ⟨j,b⟩
    apply Prod.ext
    · apply Fin.ext
      cases b <;> dsimp <;> omega
    · cases b <;> simp [Nat.add_mod]
  right_inv := by
    intro j
    apply Fin.ext
    dsimp
    by_cases hm : j.val%2=1 <;> simp [hm] <;> omega

def arrayIndexEquiv {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) :
    MajoranaIndex n ≃ Fin x.v.size :=
  (interleavedEquiv n).trans (finCongr x.size_eq.symm)

theorem arrayIndexEquiv_val {n : ℕ} (x : BoundaryMajoranaTailWord.Input n)
    (u : MajoranaIndex n) :
    (arrayIndexEquiv x u).val=2*u.1.val+(if u.2 then 1 else 0) := rfl

def arrayCoefficients {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) :
    MajoranaIndex n → ℝ :=
  fun u => (BoundaryMajoranaTailData.coefficient x.v (arrayIndexEquiv x u).val:ℝ)

theorem squareMass_eq {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) :
    squareMass (arrayCoefficients x)=(BoundaryMajoranaNormData.mass x.v:ℝ) := by
  have he := (arrayIndexEquiv x).sum_comp
    (fun j => (BoundaryMajoranaTailData.coefficient x.v j.val:ℝ)^2)
  simpa only [squareMass,arrayCoefficients,BoundaryMajoranaNormData.mass_eq_sum,
    Rat.cast_sum,Rat.cast_pow] using he

theorem actual_observable_norm {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) :
    ‖observable (arrayCoefficients x)‖=Real.sqrt (BoundaryMajoranaNormData.mass x.v:ℝ) := by
  rw [observable_norm,squareMass_eq]

/-- The finite integer-root output bounds the actual full-spin matrix norm. -/
theorem produced_norm_envelope {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) :
    0 ≤ (BoundaryMajoranaNormData.produce x.v b).upper ∧
      ‖observable (arrayCoefficients x)‖ ≤ ((BoundaryMajoranaNormData.produce x.v b).upper:ℝ) ∧
        ((BoundaryMajoranaNormData.produce x.v b).upper:ℝ)-‖observable (arrayCoefficients x)‖ ≤
          1/(2:ℝ)^b := by
  rw [actual_observable_norm]
  exact BoundaryMajoranaNormData.produce_spec x.v b

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaArrayNorm
