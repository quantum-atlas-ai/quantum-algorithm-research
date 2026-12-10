module

public import QuantumAlgorithmResearch.MultivarNorm.CompactTailHeightData
public import QuantumAlgorithmResearch.MultivarNorm.CompactCoordinateHeight
public import QuantumAlgorithmResearch.MultivarNorm.CompactTailProgram

@[expose] public section

open Qatlib.Concepts.SdpDuality.StrongDuality

/-! # Polynomial heights of actual saved original tail tables

One common denominator clears only the original vector and residual matrices.
The t-th integer Gram has scale d^(2t+2); every stored suffix uses the same
denominator d^(2D). Integral numerator bounds therefore give widths linear in
cutoff depth, including nonnilpotent, zero-dimensional and empty cases. This
is a saved-table value bound, not the charged arithmetic/gate compiler.
-/

namespace QuantumAlgorithmResearch.MultivarNorm
set_option backward.isDefEq.respectTransparency false
open Matrix

private theorem compact_tail_level_smul_height {k r : ℕ} (v : EuclideanSpace ℂ (Fin r))
    (A : Fin k → Matrix (Fin r) (Fin r) ℂ) (d : ℕ) (n : ℕ) :
    compactLevelGram ((d : ℂ) • v) (fun j => (d : ℂ) • A j) n =
      (d : ℂ)^(2*n+2) • compactLevelGram v A n := by
  induction n with
  | zero =>
    ext i j
    change ((d : ℂ) * v i) * star ((d : ℂ) * v j) =
      (d : ℂ) ^ (2*0+2) * (v i * star (v j))
    simp [star_mul,star_natCast,pow_two]
    ring
  | succ n ih =>
    simp only [compactLevelGram,ih,Matrix.conjTranspose_smul,star_natCast,
      smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [← Finset.smul_sum]
    congr 1
    rw [show 2*(n+1)+2=(2*n+2)+2 by omega,pow_add,pow_two]
    ring

private def compactTailIntegerLevelHeight {k r : ℕ} (v : Fin r → GaussianInt)
    (A : Fin k → Matrix (Fin r) (Fin r) GaussianInt) : ℕ → Matrix (Fin r) (Fin r) GaussianInt
  | 0 => fun i j => v i*star (v j)
  | n+1 => ∑ j : Fin k, A j*compactTailIntegerLevelHeight v A n*(A j)ᴴ

private theorem compact_tail_integer_level_map_height {k r : ℕ} (v : Fin r → GaussianInt)
    (A : Fin k → Matrix (Fin r) (Fin r) GaussianInt) (n : ℕ) :
    GaussianInt.toComplex.mapMatrix (compactTailIntegerLevelHeight v A n)=
      compactLevelGram (WithLp.toLp 2 (fun i => (v i : ℂ)))
        (fun j => GaussianInt.toComplex.mapMatrix (A j)) n := by
  have hs (M : Matrix (Fin r) (Fin r) GaussianInt) :
      GaussianInt.toComplex.mapMatrix Mᴴ=(GaussianInt.toComplex.mapMatrix M)ᴴ := by
    ext i j
    exact GaussianInt.toComplex_star _
  induction n with
  | zero =>
    ext i j
    change GaussianInt.toComplex (v i * star (v j)) =
      GaussianInt.toComplex (v i) * star (GaussianInt.toComplex (v j))
    rw [map_mul,GaussianInt.toComplex_star]
    rfl
  | succ n ih =>
    simp only [compactTailIntegerLevelHeight,compactLevelGram,map_sum,map_mul,
      hs,ih]

private theorem compact_tail_level_entry_bound_height {k r : ℕ} (v : EuclideanSpace ℂ (Fin r))
    (A : Fin k → Matrix (Fin r) (Fin r) ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ i : Fin r, ‖v i‖ ≤ M) (hA : ∀ j : Fin k, ∀ i l : Fin r, ‖A j i l‖ ≤ M)
    (n : ℕ) (i l : Fin r) :
    ‖compactLevelGram v A n i l‖ ≤ M^2*((k : ℝ)*r^2*M^2)^n := by
  induction n generalizing i l with
  | zero =>
    simpa [compactLevelGram,norm_mul,pow_two] using mul_le_mul (hv i) (hv l) (norm_nonneg _) hM
  | succ n ih =>
    let C : ℝ := (k : ℝ)*r^2*M^2
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have ht (j : Fin k) (a b : Fin r) :
        ‖A j i a*compactLevelGram v A n a b*star (A j l b)‖ ≤ M*(M^2*C^n)*M := by
      simp only [norm_mul,norm_star]
      exact mul_le_mul (mul_le_mul (hA j i a) (ih a b) (norm_nonneg _) hM)
        (hA j l b) (norm_nonneg _) (by positivity)
    have he : compactLevelGram v A (n+1) i l=
        ∑ j : Fin k, ∑ a : Fin r, ∑ b : Fin r,
          A j i a*compactLevelGram v A n a b*star (A j l b) := by
      simp only [compactLevelGram,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    rw [he]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : Fin k, ∑ _a : Fin r, ∑ _b : Fin r, M*(M^2*C^n)*M := by
        apply Finset.sum_le_sum
        intro j _
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro a _
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b _ => ht j a b))
      _ = M^2*((k : ℝ)*r^2*M^2)^(n+1) := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp [C]; rw [pow_succ]; ring

private theorem compact_tail_integer_level_scaled_height {k r : ℕ} (v : EuclideanSpace ℂ (Fin r))
    (A : Fin k → Matrix (Fin r) (Fin r) ℂ) (d : ℕ)
    (v0 : Fin r → GaussianInt) (A0 : Fin k → Matrix (Fin r) (Fin r) GaussianInt)
    (hv0 : ∀ i : Fin r, (v0 i : ℂ)=(d : ℂ)*v i)
    (hA0 : ∀ j : Fin k, ∀ i l : Fin r, (A0 j i l : ℂ)=(d : ℂ)*A j i l)
    (n : ℕ) (i l : Fin r) :
    (compactTailIntegerLevelHeight v0 A0 n i l : ℂ)=(d : ℂ)^(2*n+2)*compactLevelGram v A n i l := by
  have hv : WithLp.toLp 2 (fun i => (v0 i : ℂ))=(d : ℂ) • v := by
    ext i
    exact hv0 i
  have hA (j : Fin k) : GaussianInt.toComplex.mapMatrix (A0 j)=(d : ℂ) • A j := by
    ext i l
    exact hA0 j i l
  have hh := compact_tail_integer_level_map_height v0 A0 n
  rw [hv] at hh
  simp_rw [hA] at hh
  rw [compact_tail_level_smul_height] at hh
  exact congrArg (fun M => M i l) hh

private def compactTailIntegerNumeratorHeight {k r : ℕ} (v0 : Fin r → GaussianInt)
    (A0 : Fin k → Matrix (Fin r) (Fin r) GaussianInt) (d D s : ℕ) : Matrix (Fin r) (Fin r) GaussianInt :=
  fun i l => ∑ t ∈ Finset.Ico s D, (d : GaussianInt)^(2*D-(2*t+2))*compactTailIntegerLevelHeight v0 A0 t i l

private theorem compact_tail_integer_numerator_scaled_height {k r : ℕ} (v : EuclideanSpace ℂ (Fin r))
    (A : Fin k → Matrix (Fin r) (Fin r) ℂ) (d : ℕ)
    (v0 : Fin r → GaussianInt) (A0 : Fin k → Matrix (Fin r) (Fin r) GaussianInt)
    (hv0 : ∀ i : Fin r, (v0 i : ℂ)=(d : ℂ)*v i)
    (hA0 : ∀ j : Fin k, ∀ i l : Fin r, (A0 j i l : ℂ)=(d : ℂ)*A j i l)
    (D s : ℕ) (i l : Fin r) :
    (compactTailIntegerNumeratorHeight v0 A0 d D s i l : ℂ)=
      (d : ℂ)^(2*D)*compactTailGram v A D s i l := by
  simp only [compactTailIntegerNumeratorHeight,map_sum,map_mul,map_pow,map_natCast,compactTailGram,
    Matrix.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [compact_tail_integer_level_scaled_height v A d v0 A0 hv0 hA0,← mul_assoc,← pow_add]
  rw [Nat.sub_add_cancel (by have hh := Finset.mem_Ico.mp ht; omega)]

private theorem compact_tail_integer_numerator_bound_height {k r : ℕ} (v0 : Fin r → GaussianInt)
    (A0 : Fin k → Matrix (Fin r) (Fin r) GaussianInt) (d M H D s : ℕ)
    (hH : 2 ≤ H) (hdH : d^2 ≤ H) (hMH : M^2 ≤ H) (hCH : k*r^2*M^2 ≤ H)
    (hv0 : ∀ i : Fin r, ‖(v0 i : ℂ)‖ ≤ (M : ℝ))
    (hA0 : ∀ j : Fin k, ∀ i l : Fin r, ‖(A0 j i l : ℂ)‖ ≤ (M : ℝ)) (i l : Fin r) :
    ‖(compactTailIntegerNumeratorHeight v0 A0 d D s i l : ℂ)‖ ≤ ((H^(2*D) : ℕ) : ℝ) := by
  have hl (t : ℕ) : ‖(compactTailIntegerLevelHeight v0 A0 t i l : ℂ)‖ ≤ (H : ℝ)^(t+1) := by
    have hh := compact_tail_level_entry_bound_height (WithLp.toLp 2 (fun i => (v0 i : ℂ)))
      (fun j => GaussianInt.toComplex.mapMatrix (A0 j)) (M : ℝ) (by positivity) hv0 hA0 t i l
    have he := congrArg (fun N => N i l) (compact_tail_integer_level_map_height v0 A0 t)
    dsimp only at he
    rw [← he] at hh
    apply hh.trans
    calc
      (M : ℝ)^2*((k : ℝ)*r^2*M^2)^t ≤ (H : ℝ)*(H : ℝ)^t :=
        mul_le_mul (by exact_mod_cast hMH) (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hCH) t)
          (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have ht (t : ℕ) (ht : t ∈ Finset.Ico s D) :
      ‖(((d : GaussianInt)^(2*D-(2*t+2))*compactTailIntegerLevelHeight v0 A0 t i l : GaussianInt) : ℂ)‖ ≤ (H : ℝ)^D := by
    have htD : t+1 ≤ D := by have hh := Finset.mem_Ico.mp ht; omega
    simp only [map_mul,map_pow,map_natCast,norm_mul,norm_pow,Complex.norm_natCast]
    rw [show 2*D-(2*t+2)=2*(D-(t+1)) by omega,pow_mul]
    calc
      _ ≤ (H : ℝ)^(D-(t+1))*(H : ℝ)^(t+1) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdH) _) (hl t) (norm_nonneg _) (by positivity)
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel htD]
  simp only [compactTailIntegerNumeratorHeight,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _t ∈ Finset.Ico s D, (H : ℝ)^D := Finset.sum_le_sum ht
    _ = ((D-s : ℕ) : ℝ)*(H : ℝ)^D := by simp
    _ ≤ (D : ℝ)*(H : ℝ)^D := by gcongr; exact Nat.sub_le D s
    _ ≤ (H : ℝ)^D*(H : ℝ)^D := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast ((Nat.lt_two_pow_self (n := D)).le.trans (Nat.pow_le_pow_left hH D))
    _ = _ := by push_cast; rw [← pow_add]; congr 1; omega

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

private abbrev CompactTailHeightSourceIndex (k r : ℕ) := Fin r ⊕ (Fin k × Fin r × Fin r)

private def compactTailHeightSourceEntry {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) : CompactTailHeightSourceIndex k r → GaussianRational
  | .inl i => v[i]
  | .inr (j,i,l) => A[j][i][l]

private theorem compact_tail_height_base_bound (k r B d : ℕ) (hB : 2 ≤ B)
    (hd : d ≤ B^(2*(r+k*r^2))) :
    let N := r+k*r^2
    let M := B^(2*N+2)
    2+d^2+k*r^2*M^2+M^2 ≤ B^(4*N+k+2*r+6) := by
  dsimp only
  let N := r+k*r^2
  let M := B^(2*N+2)
  let e := 4*N+k+2*r+4
  have hk : k ≤ B^k := (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left hB k)
  have hr : r ≤ B^r := (Nat.lt_two_pow_self (n := r)).le.trans (Nat.pow_le_pow_left hB r)
  have hC : k*r^2*M^2 ≤ B^e := by
    calc
      _ ≤ B^k*(B^r)^2*(B^(2*N+2))^2 := by dsimp only [M]; gcongr
      _ = _ := by simp only [← pow_mul,← pow_add,e]; congr 1; ring
  have hd2 : d^2 ≤ B^e := by
    apply (Nat.pow_le_pow_left hd 2).trans
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    dsimp only [N,e]
    omega
  have hM : M^2 ≤ B^e := by
    dsimp only [M]
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    dsimp only [e]
    omega
  have htwo : 2 ≤ B^e := hB.trans (compact_gaussian_base_le_pow B e hB (by dsimp only [e]; omega))
  have hsum : 2+d^2+k*r^2*M^2+M^2 ≤ 4*B^e := by omega
  apply hsum.trans
  calc
    4*B^e ≤ B^2*B^e := by gcongr; nlinarith
    _ = _ := by rw [← pow_add]; congr 1; dsimp only [e,N]; omega

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

theorem compact_tail_entry_height {k r : ℕ} (v : Vector GaussianRational r)
    (A : Vector (GaussianRationalTable r) k) (D B : ℕ) (hB : 2 ≤ B)
    (hv : ∀ i : Fin r, compactGaussianHeight v[i] ≤ B)
    (hA : ∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B)
    (s : Fin (D+1)) (i l : Fin r) :
    compactGaussianHeight (compactTailTables v A D)[s][i][l] ≤
      B^(3*D*(4*(r+k*r^2)+k+2*r+6)) := by
  let z := compactTailHeightSourceEntry v A
  have hz (x : CompactTailHeightSourceIndex k r) : compactGaussianHeight (z x) ≤ B := by
    cases x with
    | inl i => exact hv i
    | inr j => exact hA j.1 j.2.1 j.2.2
  obtain ⟨d,w,hd0,hd,hw⟩ := compact_gaussian_common_integer_scale z B hB hz
  have hcard : Fintype.card (CompactTailHeightSourceIndex k r)=r+k*r^2 := by
    simp only [CompactTailHeightSourceIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  rw [hcard] at hd hw
  let N := r+k*r^2
  let M := B^(2*N+2)
  let H := 2+d^2+k*r^2*M^2+M^2
  let v0 : Fin r → GaussianInt := fun i => w (.inl i)
  let A0 : Fin k → Matrix (Fin r) (Fin r) GaussianInt := fun j i l => w (.inr (j,i,l))
  have hv0 (i : Fin r) : (v0 i : ℂ)=(d : ℂ)*compactTailVector v i := by
    exact (hw (.inl i)).1
  have hA0 (j : Fin k) (i l : Fin r) : (A0 j i l : ℂ)=(d : ℂ)*compactTailDecode A[j] i l := by
    exact (hw (.inr (j,i,l))).1
  let num := compactTailIntegerNumeratorHeight v0 A0 d D s i l
  let den : GaussianInt := (d^(2*D) : ℕ)
  have hden : den ≠ 0 := by
    dsimp only [den]
    exact_mod_cast (pow_ne_zero (2*D) hd0.ne')
  have he := congrArg (fun X => X i l) (compact_tail_tables_decode v A D s)
  change gaussianRationalEmbed (compactTailTables v A D)[s][i][l]=_ at he
  dsimp only at he
  have hnum : (num : ℂ)=(d : ℂ)^(2*D)*compactTailGram (compactTailVector v) (fun j : Fin k => compactTailDecode A[j]) D s i l :=
    compact_tail_integer_numerator_scaled_height _ _ d v0 A0 hv0 hA0 D s i l
  have hq : gaussianRationalEmbed (compactTailTables v A D)[s][i][l]=(num : ℂ)/(den : ℂ) := by
    simp only [den,map_natCast,map_pow,Nat.cast_pow]
    rw [he]
    apply (eq_div_iff (pow_ne_zero _ (by exact_mod_cast hd0.ne' : (d : ℂ) ≠ 0))).mpr
    rw [hnum]
    ring
  have hH : 2 ≤ H := by dsimp [H]; omega
  have hdH : d^2 ≤ H := by dsimp [H]; omega
  have hMH : M^2 ≤ H := by dsimp [H]; omega
  have hCH : k*r^2*M^2 ≤ H := by dsimp [H]; omega
  have hn : ‖(num : ℂ)‖ ≤ ((H^(2*D) : ℕ) : ℝ) :=
    compact_tail_integer_numerator_bound_height v0 A0 d M H D s hH hdH hMH hCH
      (fun i => (hw (.inl i)).2) (fun j i l => (hw (.inr (j,i,l))).2) i l
  have hdenH : d^(2*D) ≤ H^D := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hdH D
  have hdn : ‖(den : ℂ)‖ ≤ ((H^D : ℕ) : ℝ) := by
    simp only [den,map_natCast,Complex.norm_natCast]
    exact_mod_cast hdenH
  have hh := compact_gaussian_integer_ratio_height _ num den hden hq (H^(2*D)) (H^D) hn hdn
  have hhH : compactGaussianHeight (compactTailTables v A D)[s][i][l] ≤ H^(3*D) := by
    apply hh.trans
    apply max_le
    · rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
  apply hhH.trans
  have hb : H ≤ B^(4*N+k+2*r+6) := compact_tail_height_base_bound k r B d hB hd
  apply (Nat.pow_le_pow_left hb (3*D)).trans
  rw [← pow_mul]
  apply le_of_eq
  congr 1
  dsimp only [N]
  ring

end QuantumAlgorithmResearch.MultivarNorm

namespace QuantumAlgorithmResearch.MultivarNorm


/-- Original ordinary rational input widths bound every actual saved tail entry, linearly in depth. -/
theorem compact_tail_height : ∀ (k r D : ℕ) (v : Vector GaussianRational r) (A : Vector (GaussianRationalTable r) k) (B : ℕ),
  2 ≤ B → (∀ i : Fin r, compactGaussianHeight v[i] ≤ B) →
  (∀ j : Fin k, ∀ i l : Fin r, compactGaussianHeight A[j][i][l] ≤ B) →
  ∀ s : Fin (D+1), ∀ i l : Fin r,
    compactGaussianHeight (compactTailTables v A D)[s][i][l] ≤ compactTailHeightCap k r D B ∧
    (compactGaussianHeight (compactTailTables v A D)[s][i][l]).size ≤ compactTailBitCap k r D B := by
  intro k r D v A B hB hv hA s i l
  have hh := compact_tail_entry_height v A D B hB hv hA s i l
  exact ⟨hh,compact_gaussian_height_width _ B _ hh⟩

end QuantumAlgorithmResearch.MultivarNorm
