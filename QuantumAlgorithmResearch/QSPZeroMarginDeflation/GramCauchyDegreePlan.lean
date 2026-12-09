import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreePlanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyDegreeGrid
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicParameterScans
set_option backward.isDefEq.respectTransparency false
/-! The actual charged 43-call plan returns all eight new-grid parameter words.
Calls, trace control and copying all returned words remain in this fee. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem plan_three_mul (n : ℕ) : 3 * n = n + n + n := by
  omega

/-- The complete trace's eight returned words match the literal original
finite selector; no output field or exponent has been discarded. -/
private theorem plan_trace_value (d t : ℕ) :
    (gramCauchyDegreePlanTrace d t).value = gramCauchyDegreePlanValues d t := by
  simp only [gramCauchyDegreePlanTrace, gaussianScanNatAdd, gaussianScanNatSize,
    gaussian_scan_nat_half_value, gramCauchyDegreePlanValues, gramCauchyDegreeGrid,
    gaussianOptimizedPrecisions, gaussianFFTPrecision, Nat.two_mul,
    plan_three_mul, show (2 : ℕ).size = 2 by decide,
    Nat.add_assoc, Nat.reduceAdd]

/-- R74/G431: complete frozen trace/value contract. -/
theorem gram_cauchy_degree_plan_values :
    ∀ d t : ℕ,
  (gramCauchyDegreePlanTrace d t).value = gramCauchyDegreePlanValues d t ∧
  (gramCauchyDegreePlan d t).value = gramCauchyDegreePlanValues d t ∧
  (gramCauchyDegreePlanTrace d t).steps.length = 43 := by
  intro d t
  exact ⟨plan_trace_value d t, plan_trace_value d t, rfl⟩

private theorem plan_small_steps (d t : ℕ) :
    ∀ r ∈ (gramCauchyDegreePlanTrace d t).steps.drop 1,
      r.value ≤ (gramCauchyDegreePlanTrace d t).value.first := by
  letI : Inhabited (GaussianScanResult ℕ) := ⟨⟨0, 0⟩⟩
  let m := (d + 1).size
  let s := t + 5
  let mm := m + m
  let mmm := mm + m
  let c0 := mmm + s
  let c := c0 + 4
  let s1 := s + 1
  let h := Nat.shiftRight s1 1
  let k0 := 18 + m
  let k1 := k0 + h
  let k := k1 + c.size
  let v0 := s + m
  let v := v0 + 2
  let kk := k + k
  let kp1 := k + 1
  let ss := s1 + s1
  let b0 := kk + v
  let b1 := b0 + kp1.size
  let b2 := b1 + ss
  let b := b2 + 4
  let u0 := b + ss
  let u := u0 + 3
  let sp2 := s1 + 1
  let r0 := kk + u
  let r1 := r0 + kp1.size
  let r2 := r1 + sp2.size
  let r := r2 + 2
  let q0 := kk + r
  let q1 := q0 + kp1.size
  let q2 := q1 + sp2.size
  let q := q2 + 2
  let w0 := s + q
  let w := w0 + 6
  let a0 := kk + w
  let a1 := a0 + kp1.size
  let a := a1 + 4
  let h0 := q + k
  let hh := h0 + 1
  let e := b + k
  have hr : ∀ n ∈ [m, s, mm, mmm, c0, c, c.size, s1, h, k0, k1, k,
      v0, v, kk, kp1, kp1.size, ss, b0, b1, b2, b, u0, u, sp2, sp2.size,
      r0, r1, r2, r, q0, q1, q2, q, w0, w, a0, a1, a, h0, hh, e], n ≤ a := by
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, forall_const, and_true]
    dsimp only [m, s, mm, mmm, c0, c, s1, h, k0, k1, k, v0, v, kk, kp1,
      ss, b0, b1, b2, b, u0, u, sp2, r0, r1, r2, r, q0, q1, q2, q,
      w0, w, a0, a1, a, h0, hh, e]
    repeat' apply And.intro
    all_goals omega
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, forall_const, and_true] at hr
  simpa only [gramCauchyDegreePlanTrace, gaussianScanNatAdd, gaussianScanNatSize,
    gaussianScanNatHalf, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons,
    List.mem_nil_iff, false_implies, forall_const, and_true] using hr

private theorem plan_first_bound (d t : ℕ) :
    (gramCauchyDegreePlanTrace d t).value.first ≤
      256 * (t + (d + 1).size + 16) := by
  rw [plan_trace_value]
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + (d + 1).size + 2
  let S := t + (d + 1).size + 16
  change (gaussianOptimizedPrecisions k s v).first ≤ 256 * S
  have hp := (gaussian_optimized_precision_envelope k s v).1
  have hkold : k ≤ gaussianSqrtGrid d s := by
    have hh := (gram_cauchy_degree_grid_size d s).2.2.2.1
    dsimp only [k]
    omega
  have ht : k + s + v + 16 ≤ 8 * S :=
    (by omega : k + s + v + 16 ≤ gaussianSqrtGrid d s + s + v + 16).trans
      (gaussian_joined_parameter_bound d t)
  calc
    _ ≤ 32 * (k + s + v + 16) := hp
    _ ≤ 32 * (8 * S) := Nat.mul_le_mul_left 32 ht
    _ = 256 * S := by ring

private theorem plan_size_bound (n S : ℕ) (h : n ≤ 256 * S) :
    n.size ≤ 8 + S.size := by
  apply Nat.size_le.mpr
  calc
    n ≤ 256 * S := h
    _ < 256 * 2 ^ S.size := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self S) (by decide)
    _ = 2 ^ (8 + S.size) := by rw [pow_add]; norm_num

private theorem plan_small_sizes (d t : ℕ) :
    ∀ r ∈ (gramCauchyDegreePlanTrace d t).steps.drop 1,
      r.value.size ≤ 8 + (t + (d + 1).size + 16).size := by
  intro r hr
  exact plan_size_bound _ _
    ((plan_small_steps d t r hr).trans (plan_first_bound d t))

/-- The declared fee of the same 43-call execution, including control and
copying every returned word, depends on encoded d and small parameter words. -/
private theorem plan_charge_aux (d t : ℕ) :
    (gramCauchyDegreePlan d t).charge ≤
      4096 + 8 * (d + 1).size + 512 * (t + (d + 1).size + 16).size := by
  letI : Inhabited (GaussianScanResult ℕ) := ⟨⟨0, 0⟩⟩
  have hd : d.size ≤ (d + 1).size := Nat.size_le_size (Nat.le_succ d)
  have ht : t.size ≤ 8 + (t + (d + 1).size + 16).size := by
    have h := Nat.size_le_size (by omega : t ≤ t + (d + 1).size + 16)
    omega
  have hs := plan_small_sizes d t
  simp only [gramCauchyDegreePlanTrace, gaussianScanNatAdd, gaussianScanNatSize,
    gaussianScanNatHalf, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons,
    List.mem_nil_iff, false_implies, forall_const, and_true] at hs
  simp only [gramCauchyDegreePlan, gaussianParameterCopyCharge,
    gramCauchyDegreePlanTrace, gaussianScanNatAdd, gaussianScanNatSize, gaussianScanNatHalf,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    show (1 : ℕ).size = 1 by decide, show (2 : ℕ).size = 2 by decide,
    show (3 : ℕ).size = 2 by decide, show (4 : ℕ).size = 3 by decide,
    show (5 : ℕ).size = 3 by decide, show (6 : ℕ).size = 3 by decide,
    show (18 : ℕ).size = 5 by decide]
  omega

/-- R74/G432: same paid trace, both declared fee envelopes. -/
theorem gram_cauchy_degree_plan_charge :
    ∀ d t : ℕ,
  let m := (d + 1).size
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + m + 2
  let A := k + s + v + 16
  (gramCauchyDegreePlan d t).charge ≤ 4096 + 8 * m + 512 * (t + m + 16).size ∧
  (gramCauchyDegreePlan d t).charge ≤ (2 : ℕ) ^ 16 * A := by
  intro d t
  refine ⟨plan_charge_aux d t, ?_⟩
  let m := (d + 1).size
  let s := t + 5
  let k := gramCauchyDegreeGrid d s
  let v := s + m + 2
  let A := k + s + v + 16
  change (gramCauchyDegreePlan d t).charge ≤ 65536 * A
  have hb := plan_charge_aux d t
  have hs : (t + m + 16).size ≤ t + m + 16 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hm : m ≤ A := by dsimp only [A, v]; omega
  have ht : t + m + 16 ≤ A := by dsimp only [A, s, v]; omega
  have hA : 16 ≤ A := by dsimp only [A]; omega
  change (gramCauchyDegreePlan d t).charge ≤ 4096 + 8 * m + 512 * (t + m + 16).size at hb
  omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
