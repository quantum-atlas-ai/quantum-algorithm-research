import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingReality
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Phase rigidity on the actual full-register representation. The explicit
real structure is proved for every actual quadratic exponential word; it is
not inferred from special orthogonality. No Spin spectral theorem is assumed. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- The real structure conjugates, rather than preserves, complex scalars. -/
theorem chargeHom_scalar (n : ℕ) (c : ℂ) :
    chargeHom n (c • (1 : Register n)) = star c • (1 : Register n) := by
  change chargeMatrix n * (c • (1 : Register n)).map (starRingEnd ℂ) * chargeMatrix n = _
  have he : (c • (1 : Register n)).map (starRingEnd ℂ) = star c • (1 : Register n) := by
    ext x y
    by_cases h : x = y <;> simp [Matrix.map, Matrix.one_apply, h]
  rw [he, Matrix.mul_smul, mul_one, Matrix.smul_mul, chargeMatrix_square]

/-- Actual finite quadratic words have the proved real structure, for signed time. -/
theorem chargeHom_quadratic_word {n : ℕ} (ks : List (SingleParticle n)) (t : ℝ) :
    chargeHom n (ks.map (fun K => NormedSpace.exp (t • rho K))).prod =
      (ks.map (fun K => NormedSpace.exp (t • rho K))).prod := by
  induction ks with
  | nil => simp
  | cons K ks ih => simp only [List.map_cons, List.prod_cons, map_mul,
      chargeHom_quadratic_exp, ih]

theorem chargeHom_ising_ideal (n : ℕ) (t : ℝ) :
    chargeHom n (NormedSpace.exp (t • (isingGenerators n).sum)) =
      NormedSpace.exp (t • (isingGenerators n).sum) := by
  rw [← rho_ising_hamiltonian]
  exact chargeHom_quadratic_exp _ t

theorem chargeHom_ising_word (n k : ℕ) (t : ℝ) (r : ℕ) :
    chargeHom n (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod =
      (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod := by
  simp only [Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord, ising_generators_rho,
    ← rho_realSuzukiGenerators, List.map_map, Function.comp_def,
    List.prod_flatten, List.map_replicate, List.prod_replicate]
  rw [map_pow, chargeHom_quadratic_word]

theorem chargeHom_ising_relative (n k : ℕ) (t : ℝ) (r : ℕ) :
    chargeHom n (relativeSpinWord n k t r) = relativeSpinWord n k t r := by
  rw [relativeSpinWord, ising_ideal_adjoint, map_mul, chargeHom_ising_ideal,
    chargeHom_ising_word]

/-- Identity action plus the proved real structure leaves only two scalar signs. -/
theorem real_unitary_majorana_kernel {n : ℕ} (U : Register n)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ)
    (ha : MajoranaAction U 1) (hc : chargeHom n U = U) :
    U = 1 ∨ U = -1 := by
  obtain ⟨c, he, hu⟩ := unitary_majorana_kernel_scalar U hU ha
  rw [he, chargeHom_scalar] at hc
  have hs : star c = c := by
    have hd := congrArg (fun M : Register n => M (fun _ => 0) (fun _ => 0)) hc
    simpa using hd
  rw [hs] at hu
  have hf : (c-1)*(c+1) = 0 := by calc
    _ = c*c-1 := by ring
    _ = 0 := by rw [hu]; ring
  rcases mul_eq_zero.mp hf with hp | hm
  · left
    have h : c = 1 := sub_eq_zero.mp hp
    simpa [h] using he
  · right
    have h : c = -1 := eq_neg_of_add_eq_zero_left hm
    simpa [h] using he

/-- The actual relative error word cannot hide an arbitrary U(1) phase. -/
theorem ising_relative_kernel_sign (n k : ℕ) (t : ℝ) (r : ℕ)
    (h : relativeRealWord n k t r = 1) :
    relativeSpinWord n k t r = 1 ∨ relativeSpinWord n k t r = -1 := by
  apply real_unitary_majorana_kernel _ (ising_relative_unitary n k t r)
  · simpa only [h] using ising_relative_action n k t r
  · exact chargeHom_ising_relative n k t r

/-- Generic quadratic exponential words have the same phase rigidity. -/
theorem quadratic_word_kernel_sign {n : ℕ} (ks : List (SingleParticle n))
    (hks : ∀ K ∈ ks, IsSkew K) (t : ℝ)
    (ho : (ks.map (fun K => NormedSpace.exp (t • K))).prod = 1) :
    (ks.map (fun K => NormedSpace.exp (t • rho K))).prod = 1 ∨
      (ks.map (fun K => NormedSpace.exp (t • rho K))).prod = -1 := by
  apply real_unitary_majorana_kernel
  · clear ho
    induction ks with
    | nil => simp
    | cons K ks ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (Matrix.unitaryGroup (Fin n → Fin 2) ℂ).mul_mem
        (exp_rho_unitary K (hks K (by simp)) t)
        (ih (fun L hL => hks L (by simp [hL])))
  · simpa only [ho] using majorana_word_action ks hks t
  · exact chargeHom_quadratic_word ks t

/-- Taking the adjoint of a fixed unitary retains the same real structure. -/
theorem chargeHom_unitary_adjoint {n : ℕ} (U : Register n)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ)
    (hc : chargeHom n U = U) : chargeHom n Uᴴ = Uᴴ := by
  have hl : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hr : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hh := congrArg (chargeHom n) hr
  rw [map_mul, map_one, hc] at hh
  have hd := congrArg (fun V : Register n => Uᴴ * V) hh
  simpa only [← mul_assoc, hl, one_mul, mul_one] using hd

/-- Same column action gives identity action for the relative spin lift. -/
theorem same_action_relative_identity {n : ℕ} (U V : Register n) (O : SingleParticle n)
    (hV : V ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ)
    (hu : MajoranaAction U O) (hv : MajoranaAction V O) :
    MajoranaAction (Vᴴ * U) 1 := by
  have hl : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
  intro v
  rw [Matrix.one_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    _ = Vᴴ * (U * majoranaCombination v * Uᴴ) * V := by noncomm_ring
    _ = Vᴴ * (V * majoranaCombination v * Vᴴ) * V := by rw [hu v, hv v]
    _ = (Vᴴ * V) * majoranaCombination v * (Vᴴ * V) := by noncomm_ring
    _ = _ := by rw [hl, one_mul, mul_one]

/-- For actual real quadratic lifts, the same action determines the spin matrix
up to sign; in contrast, an arbitrary unitary lift is only fixed up to U(1). -/
theorem real_unitary_same_action_sign {n : ℕ} (U V : Register n) (O : SingleParticle n)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ)
    (hu : MajoranaAction U O) (hv : MajoranaAction V O)
    (hcU : chargeHom n U = U) (hcV : chargeHom n V = V) : U = V ∨ U = -V := by
  have hrel : Vᴴ * U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
    (Matrix.unitaryGroup (Fin n → Fin 2) ℂ).mul_mem (Unitary.star_mem hV) hU
  have hc : chargeHom n (Vᴴ * U) = Vᴴ * U := by
    rw [map_mul, chargeHom_unitary_adjoint V hV hcV, hcU]
  have hr : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  rcases real_unitary_majorana_kernel (Vᴴ*U) hrel
    (same_action_relative_identity U V O hV hu hv) hc with hp | hm
  · left
    have h := congrArg (fun W : Register n => V * W) hp
    simpa only [← mul_assoc, hr, one_mul, mul_one] using h
  · right
    have h := congrArg (fun W : Register n => V * W) hm
    simpa only [← mul_assoc, hr, one_mul, mul_neg, mul_one] using h

#print axioms chargeHom_scalar
#print axioms chargeHom_quadratic_word
#print axioms chargeHom_ising_ideal
#print axioms chargeHom_ising_word
#print axioms chargeHom_ising_relative
#print axioms real_unitary_majorana_kernel
#print axioms ising_relative_kernel_sign
#print axioms quadratic_word_kernel_sign
#print axioms chargeHom_unitary_adjoint
#print axioms same_action_relative_identity
#print axioms real_unitary_same_action_sign

/-- This is the precise consumer needed for a future canonical spectral lift:
once a real skew logarithm is constructed, the actual relative spin word is
one of its two signs. No such logarithm is assumed to exist by this theorem. -/
theorem ising_relative_vs_quadratic_lift (n k : ℕ) (t : ℝ) (r : ℕ)
    (L : SingleParticle n) (hL : IsSkew L)
    (he : relativeRealWord n k t r = NormedSpace.exp L) :
    relativeSpinWord n k t r = NormedSpace.exp (rho L) ∨
      relativeSpinWord n k t r = -NormedSpace.exp (rho L) := by
  apply real_unitary_same_action_sign _ _ (relativeRealWord n k t r)
    (ising_relative_unitary n k t r)
  · simpa only [one_smul] using exp_rho_unitary L hL 1
  · exact ising_relative_action n k t r
  · rw [he]
    simpa only [one_smul] using exp_rho_action L hL 1
  · exact chargeHom_ising_relative n k t r
  · simpa only [one_smul] using chargeHom_quadratic_exp L 1

/-- The concrete real structure also certifies real trace, without a basis of
all even Clifford monomials. -/
theorem chargeHom_trace {n : ℕ} (U : Register n) :
    Matrix.trace (chargeHom n U) = star (Matrix.trace U) := by
  change Matrix.trace (chargeMatrix n * U.map (starRingEnd ℂ) * chargeMatrix n) = _
  rw [Matrix.trace_mul_comm (chargeMatrix n * U.map (starRingEnd ℂ)) (chargeMatrix n)]
  rw [← mul_assoc, chargeMatrix_square, one_mul]
  simp [Matrix.trace, Matrix.diag, Matrix.map]

theorem chargeHom_fixed_trace_real {n : ℕ} (U : Register n)
    (hc : chargeHom n U = U) : (Matrix.trace U).im = 0 := by
  have he := chargeHom_trace U
  rw [hc] at he
  have hi := congrArg Complex.im he
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

theorem ising_relative_trace_real (n k : ℕ) (t : ℝ) (r : ℕ) :
    (Matrix.trace (relativeSpinWord n k t r)).im = 0 :=
  chargeHom_fixed_trace_real _ (chargeHom_ising_relative n k t r)

#print axioms ising_relative_vs_quadratic_lift
#print axioms chargeHom_trace
#print axioms chargeHom_fixed_trace_real
#print axioms ising_relative_trace_real

/-- Both directions for the actual relative word. This does not assert that
both signs occur for every chain size, time, or repetition count. -/
theorem ising_relative_kernel_iff (n k : ℕ) (t : ℝ) (r : ℕ) :
    relativeRealWord n k t r = 1 ↔
      relativeSpinWord n k t r = 1 ∨ relativeSpinWord n k t r = -1 := by
  refine ⟨ising_relative_kernel_sign n k t r, ?_⟩
  intro h
  have ha := ising_relative_action n k t r
  rcases h with hp | hm
  · rw [hp] at ha
    exact majorana_action_unique ha (majorana_action_one n)
  · rw [hm] at ha
    have hneg : MajoranaAction (-(1 : Register n)) 1 :=
      (majorana_action_neg_iff 1 1).mpr (majorana_action_one n)
    exact majorana_action_unique ha hneg

#print axioms ising_relative_kernel_iff
end TrotterConnectedIsingResearch
