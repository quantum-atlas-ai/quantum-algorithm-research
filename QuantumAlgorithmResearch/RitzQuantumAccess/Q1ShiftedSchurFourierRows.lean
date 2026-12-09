import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurFourierFactor
open Qatlib.Concepts.SpectralFilter.PhaseReadout

/-! exact entries of the ORIGINAL physical cell factor. The second
row uses the next physical node in the positive Fourier convention. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurFourierRows
open Matrix
open ShiftedSchurCellFactor ShiftedSchurFourierFactor
open scoped BigOperators
set_option autoImplicit false

theorem qft_next (N : ℕ) [NeZero N] (cell k : Fin N) :
    QFTMatrix N (q1Next cell) k =
      Complex.exp ((q1PeriodicAngle N k:ℂ)*Complex.I)*QFTMatrix N cell k := by
  have he : ZMod.stdAddChar (k.val:ZMod N)=
      Complex.exp ((q1PeriodicAngle N k:ℂ)*Complex.I) := by
    calc
      _ = Complex.exp (2*Real.pi*Complex.I*(k.val:ℂ)/(N:ℂ)) := by
        simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N:=N) (k.val:ℤ))
      _ = _ := by
        congr 1
        simp only [q1PeriodicAngle]
        push_cast
        ring
  simp only [q1_qft_character_entry,q1Next,ZMod.natCast_mod,Nat.cast_add,Nat.cast_one,
    add_mul,one_mul,AddChar.map_add_eq_mul]
  rw [he]
  ring

theorem evaluation_fourier (N : ℕ) [NeZero N] (cell : Fin N) (e : Fin 2) (k : Fin N) :
    (q1CellEvaluation cell*QFTMatrix N) e k =
      if e=0 then QFTMatrix N cell k else QFTMatrix N (q1Next cell) k := by
  by_cases he : e=0 <;> simp [q1CellEvaluation,he,Matrix.mul_apply,ite_mul]

theorem raw_rows (N : ℕ) [NeZero N] (s0 s1 : ℝ) (cell k : Fin N) (r : Fin 3) :
    raw N s0 s1 (cell,r) k =
      ![(Real.sqrt s0:ℂ),
        (Real.sqrt s0:ℂ)*Complex.exp ((q1PeriodicAngle N k:ℂ)*Complex.I),
        (Real.sqrt s1:ℂ)*(Complex.exp ((q1PeriodicAngle N k:ℂ)*Complex.I)-1)] r *
          QFTMatrix N cell k := by
  have hr : raw N s0 s1 (cell,r) k =
      (rows s0 s1*(q1CellEvaluation cell*QFTMatrix N)) r k := by
    change ((rows s0 s1*q1CellEvaluation cell)*QFTMatrix N) r k = _
    rw [Matrix.mul_assoc]
  rw [hr,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [evaluation_fourier,if_true,show (1:Fin 2)≠0 by decide,if_false,qft_next]
  fin_cases r <;> simp [rows] <;> ring

theorem normalized_rows (N : ℕ) [NeZero N] (s0 s1 : ℝ)
    (cell k : Fin N) (r : Fin 3) :
    normalized N s0 s1 (cell,r) k =
      ![(Real.sqrt s0:ℂ),
        (Real.sqrt s0:ℂ)*Complex.exp ((q1PeriodicAngle N k:ℂ)*Complex.I),
        (Real.sqrt s1:ℂ)*(Complex.exp ((q1PeriodicAngle N k:ℂ)*Complex.I)-1)] r *
          QFTMatrix N cell k/(Real.sqrt (symbol N s0 s1 k):ℂ) := by
  rw [normalized,normalizer,Matrix.mul_diagonal,raw_rows]
  rfl

/-- The full Fourier neighbour phase is the SQUARE of the actual half-angle
phase used in the physical native column, with no scalar phase dropped. -/
theorem dyadic_phase (n : ℕ) (k : Fin (2^n)) :
    Complex.exp ((q1PeriodicAngle (2^n) k:ℂ)*Complex.I) =
      (Complex.exp (((Real.pi/(2:ℝ)^n*(k.val:ℝ):ℝ):ℂ)*Complex.I))^2 := by
  rw [pow_two,← Complex.exp_add]
  congr 1
  simp only [q1PeriodicAngle]
  push_cast
  ring

theorem normalized_dyadic_rows (n : ℕ) (s0 s1 : ℝ)
    (cell k : Fin (2^n)) (r : Fin 3) :
    let w := Complex.exp (((Real.pi/(2:ℝ)^n*(k.val:ℝ):ℝ):ℂ)*Complex.I)
    let S := symbol (2^n) s0 s1 k
    normalized (2^n) s0 s1 (cell,r) k =
      ![(Real.sqrt s0:ℂ)/(Real.sqrt S:ℂ),
        ((Real.sqrt s0:ℂ)/(Real.sqrt S:ℂ))*w^2,
        (Real.sqrt s1:ℂ)*(w^2-1)/(Real.sqrt S:ℂ)] r * QFTMatrix (2^n) cell k := by
  dsimp only
  rw [normalized_rows,dyadic_phase]
  fin_cases r <;> simp [div_eq_mul_inv] <;> ring

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurFourierRows
