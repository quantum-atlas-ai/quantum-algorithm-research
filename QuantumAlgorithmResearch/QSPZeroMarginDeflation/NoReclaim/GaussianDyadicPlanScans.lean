module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPlanScanModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

theorem gaussian_scan_nat_half_value (x : ℕ) :
    (gaussianScanNatHalf x).value = x / 2 := by
  simp only [gaussianScanNatHalf, Nat.shiftRight_eq_div_pow, pow_one]

theorem gaussian_scan_nat_half_charge (x : ℕ) :
    (gaussianScanNatHalf x).charge = x.size + 1 := rfl

/-- A reusable binary addition bound; it does not assume operand magnitudes. -/
theorem gaussian_plan_size_add (x y : ℕ) : (x + y).size ≤ max x.size y.size + 1 := by
  apply Nat.size_le.mpr
  have hx := Nat.lt_size_self x
  have hy := Nat.lt_size_self y
  have hx' := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left x.size y.size)
  have hy' := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right x.size y.size)
  rw [pow_succ]
  omega

theorem gaussian_plan_size_self (x : ℕ) : x.size ≤ x :=
  Nat.size_le.mpr Nat.lt_two_pow_self

theorem gaussian_scan_plan_fft_value (a b c u : ℕ) :
    (gaussianScanPlanFFT a b c u).value = a + u + b + c + 2 := rfl

/-- G270: exact erasure of the complete actual four-field result. -/
theorem gaussian_scan_optimized_precisions_value (k s v : ℕ) :
    (gaussianScanOptimizedPrecisions k s v).value = gaussianOptimizedPrecisions k s v := by
  simp only [gaussianScanOptimizedPrecisions, gaussianScanPlanFFT, gaussianScanNatAdd,
    gaussianScanNatSize, gaussianOptimizedPrecisions, gaussianFFTPrecision,
    show (1 + 1 : ℕ).size = 2 from rfl]
  congr 1 <;> congr 1 <;> omega

theorem gaussian_plan_size_add_sum (x y : ℕ) : (x + y).size ≤ x.size + y.size + 1 := by
  have h := gaussian_plan_size_add x y
  omega

/-- G271: the fee is the sum of the executed operand-sensitive scans. -/
theorem gaussian_scan_optimized_precisions_charge (k s v : ℕ) :
    (gaussianScanOptimizedPrecisions k s v).charge ≤
      65536 * (k.size + s.size + v.size + 16) := by
  dsimp only [gaussianScanOptimizedPrecisions, gaussianScanPlanFFT,
    gaussianScanNatAdd, gaussianScanNatSize]
  let kk : ℕ := k + k
  have h_kk := gaussian_plan_size_add_sum (k) (k)
  let k1 : ℕ := k + 1
  have h_k1 := gaussian_plan_size_add_sum (k) (1)
  let ks : ℕ := k1.size
  have h_ks := gaussian_plan_size_self (ks)
  let s1 : ℕ := s + 1
  have h_s1 := gaussian_plan_size_add_sum (s) (1)
  let ss : ℕ := s1 + s1
  have h_ss := gaussian_plan_size_add_sum (s1) (s1)
  let s2 : ℕ := s1 + 1
  have h_s2 := gaussian_plan_size_add_sum (s1) (1)
  let sz : ℕ := s2.size
  have h_sz := gaussian_plan_size_self (sz)
  let a : ℕ := kk + v
  have h_a := gaussian_plan_size_add_sum (kk) (v)
  let c : ℕ := a + ks
  have h_c := gaussian_plan_size_add_sum (a) (ks)
  let e : ℕ := c + ss
  have h_e := gaussian_plan_size_add_sum (c) (ss)
  let b : ℕ := e + 4
  have h_b := gaussian_plan_size_add_sum (e) (4)
  let u0 : ℕ := b + ss
  have h_u0 := gaussian_plan_size_add_sum (b) (ss)
  let u : ℕ := u0 + 3
  have h_u := gaussian_plan_size_add_sum (u0) (3)
  let ra : ℕ := kk + u
  have h_ra := gaussian_plan_size_add_sum (kk) (u)
  let rb : ℕ := ra + ks
  have h_rb := gaussian_plan_size_add_sum (ra) (ks)
  let rc : ℕ := rb + sz
  have h_rc := gaussian_plan_size_add_sum (rb) (sz)
  let r : ℕ := rc + 2
  have h_r := gaussian_plan_size_add_sum (rc) (2)
  let qa : ℕ := kk + r
  have h_qa := gaussian_plan_size_add_sum (kk) (r)
  let qb : ℕ := qa + ks
  have h_qb := gaussian_plan_size_add_sum (qa) (ks)
  let qc : ℕ := qb + sz
  have h_qc := gaussian_plan_size_add_sum (qb) (sz)
  let q : ℕ := qc + 2
  have h_q := gaussian_plan_size_add_sum (qc) (2)
  let f0 : ℕ := s + q
  have h_f0 := gaussian_plan_size_add_sum (s) (q)
  let f1 : ℕ := f0 + 6
  have h_f1 := gaussian_plan_size_add_sum (f0) (6)
  let firsta : ℕ := kk + f1
  have h_firsta := gaussian_plan_size_add_sum (kk) (f1)
  let firstb : ℕ := firsta + ks
  have h_firstb := gaussian_plan_size_add_sum (firsta) (ks)
  let firstc : ℕ := firstb + 2
  have h_firstc := gaussian_plan_size_add_sum (firstb) (2)
  let first : ℕ := firstc + 2
  have h_first := gaussian_plan_size_add_sum (firstc) (2)
  let h0 : ℕ := q + k
  have h_h0 := gaussian_plan_size_add_sum (q) (k)
  let half : ℕ := h0 + 1
  have h_half := gaussian_plan_size_add_sum (h0) (1)
  dsimp only [kk, k1, ks, s1, ss, s2, sz, a, c, e, b, u0, u, ra, rb, rc, r, qa, qb, qc, q, f0, f1, firsta, firstb, firstc, first, h0, half] at *
  simp only [show (1 : ℕ).size = 1 from rfl, show (2 : ℕ).size = 2 from rfl,
    show (3 : ℕ).size = 2 from rfl, show (4 : ℕ).size = 3 from rfl,
    show (6 : ℕ).size = 3 from rfl] at *
  omega

/-- The selected last precision has an unconditional operand-width bound. -/
theorem gaussian_scan_optimized_precisions_last_size (k s v : ℕ) :
    (gaussianScanOptimizedPrecisions k s v).value.last.size ≤
      8 * (k.size + s.size + v.size + 16) := by
  change (k + k + v + (k + 1).size + (s + 1 + (s + 1)) + 4).size ≤ _
  have h0 := gaussian_plan_size_add_sum k k
  have h1 := gaussian_plan_size_add_sum k 1
  have h2 := gaussian_plan_size_self (k + 1).size
  have h3 := gaussian_plan_size_add_sum s 1
  have h4 := gaussian_plan_size_add_sum (s + 1) (s + 1)
  have h5 := gaussian_plan_size_add_sum (k + k) v
  have h6 := gaussian_plan_size_add_sum (k + k + v) (k + 1).size
  have h7 := gaussian_plan_size_add_sum (k + k + v + (k + 1).size) (s + 1 + (s + 1))
  have h8 := gaussian_plan_size_add_sum
    (k + k + v + (k + 1).size + (s + 1 + (s + 1))) 4
  simp only [show (1 : ℕ).size = 1 from rfl, show (4 : ℕ).size = 3 from rfl] at *
  omega

/-- Multiplying a magnitude envelope by eight costs only three extra bits. -/
theorem gaussian_plan_size_le_eight (x y : ℕ) (h : x ≤ 8 * y) :
    x.size ≤ y.size + 3 := by
  have h1 := gaussian_plan_size_add y y
  have h2 := gaussian_plan_size_add (y + y) (y + y)
  have h3 := gaussian_plan_size_add (y + y + (y + y)) (y + y + (y + y))
  have heq : y + y + (y + y) + (y + y + (y + y)) = 8 * y := by omega
  rw [heq] at h3
  have hx := Nat.size_le_size h
  omega

/-- G272: the actual five public fields equal the old formulas everywhere. -/
theorem gaussian_scan_public_plan_value (d t : ℕ) :
    (gaussianScanPublicPlan d t).value =
      let s := t + 5
      let k := gaussianSqrtGrid d s
      let v := s + (d + 1).size + 2
      let p := gaussianOptimizedPrecisions k s v
      (⟨s, k, v, p, p.last + k⟩ : GaussianPublicPlan) := by
  simp only [gaussianScanPublicPlan, gaussianScanNatAdd, gaussianScanNatSize,
    gaussian_scan_nat_half_value, gaussian_scan_optimized_precisions_value, gaussianSqrtGrid,
    show ∀ n : ℕ, n + n = 2 * n by omega,
    show ∀ n : ℕ, 2 * n + n = 3 * n by omega]

/-- G273: public selection retains the binary size of the tolerance parameter. -/
theorem gaussian_scan_public_plan_charge (d t : ℕ) :
    (gaussianScanPublicPlan d t).charge ≤
      1048576 * ((d + 1).size + (t + (d + 1).size + 16).size + 16) := by
  let s : ℕ := t + 5
  let d1 : ℕ := d + 1
  let m : ℕ := d1.size
  let mm : ℕ := m + m
  let mmm : ℕ := mm + m
  let s1 : ℕ := s + 1
  let half : ℕ := s1 / 2
  let z0 : ℕ := mmm + s
  let z1 : ℕ := z0 + 4
  let z : ℕ := z1.size
  let k0 : ℕ := 18 + mm
  let k1 : ℕ := k0 + half
  let k : ℕ := k1 + z
  let v0 : ℕ := s + m
  let v : ℕ := v0 + 2
  let S : ℕ := t + m + 16
  have hhalf := Nat.div_le_self s1 2
  have hz := gaussian_plan_size_self z1
  have hd := Nat.size_le_size (show d ≤ d + 1 by omega)
  have ht : t.size ≤ S.size := Nat.size_le_size (by dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S]; omega)
  have hs : s.size ≤ S.size := Nat.size_le_size (by dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S]; omega)
  have hv : v.size ≤ S.size := Nat.size_le_size (by dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S]; omega)
  have h_m : m.size ≤ S.size + 3 := by
    apply gaussian_plan_size_le_eight
    dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S] at *
    omega
  have h_mm : mm.size ≤ S.size + 3 := by
    apply gaussian_plan_size_le_eight
    dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S] at *
    omega
  have h_mmm : mmm.size ≤ S.size + 3 := by
    apply gaussian_plan_size_le_eight
    dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S] at *
    omega
  have h_s1 : s1.size ≤ S.size + 3 := by
    apply gaussian_plan_size_le_eight
    dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S] at *
    omega
  have h_half : half.size ≤ S.size + 3 := by
    apply gaussian_plan_size_le_eight
    dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S] at *
    omega
  have h_z0 : z0.size ≤ S.size + 3 := by
    apply gaussian_plan_size_le_eight
    dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S] at *
    omega
  have h_z1 : z1.size ≤ S.size + 3 := by
    apply gaussian_plan_size_le_eight
    dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S] at *
    omega
  have h_z : z.size ≤ S.size + 3 := by
    apply gaussian_plan_size_le_eight
    dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S] at *
    omega
  have h_k0 : k0.size ≤ S.size + 3 := by
    apply gaussian_plan_size_le_eight
    dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S] at *
    omega
  have h_k1 : k1.size ≤ S.size + 3 := by
    apply gaussian_plan_size_le_eight
    dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S] at *
    omega
  have h_k : k.size ≤ S.size + 3 := by
    apply gaussian_plan_size_le_eight
    dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S] at *
    omega
  have h_v0 : v0.size ≤ S.size + 3 := by
    apply gaussian_plan_size_le_eight
    dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S] at *
    omega
  have hp := gaussian_scan_optimized_precisions_charge k s v
  have hb := gaussian_scan_optimized_precisions_last_size k s v
  simp only [gaussianScanPublicPlan, gaussianScanNatAdd, gaussianScanNatSize,
    gaussian_scan_nat_half_value, gaussian_scan_nat_half_charge]
  dsimp only [s, d1, m, mm, mmm, s1, half, z0, z1, z, k0, k1, k, v0, v, S] at *
  simp only [show (1 : ℕ).size = 1 from rfl, show (2 : ℕ).size = 2 from rfl,
    show (4 : ℕ).size = 3 from rfl, show (5 : ℕ).size = 3 from rfl,
    show (18 : ℕ).size = 5 from rfl] at *
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
