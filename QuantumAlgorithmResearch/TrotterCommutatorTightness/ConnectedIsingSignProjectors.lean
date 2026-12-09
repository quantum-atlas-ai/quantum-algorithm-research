import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingFrame
open Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
/-! Ordered full-register sign products with exact nonzero trace.
All flip operators come from the actual orthogonal Majorana frame. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

def signValue (b : Bool) : ℝ := if b then -1 else 1

def signFactor {n : ℕ} (S : Register n) (b : Bool) : Register n :=
  (1/2 : ℝ) • (1 + signValue b • S)

def signProduct {n : ℕ} (Q : SingleParticle n) (e : Fin n → Bool)
    (xs : List (Fin n)) : Register n :=
  (xs.map (fun j => signFactor (frameSign Q j) (e j))).prod

@[simp] theorem signProduct_nil {n : ℕ} (Q : SingleParticle n) (e : Fin n → Bool) :
    signProduct Q e [] = 1 := rfl

@[simp] theorem signProduct_cons {n : ℕ} (Q : SingleParticle n) (e : Fin n → Bool)
    (j : Fin n) (xs : List (Fin n)) :
    signProduct Q e (j::xs) = signFactor (frameSign Q j) (e j) * signProduct Q e xs := rfl

theorem commute_signFactor {n : ℕ} (A S : Register n) (h : Commute A S) (b : Bool) :
    Commute A (signFactor S b) := by
  change A * signFactor S b = signFactor S b * A
  simp only [signFactor, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul,
    mul_one, one_mul, h.eq]

theorem commute_signProduct {n : ℕ} (Q : SingleParticle n) (e : Fin n → Bool)
    (xs : List (Fin n)) (A : Register n) (h : ∀ j ∈ xs, Commute A (frameSign Q j)) :
    Commute A (signProduct Q e xs) := by
  apply Commute.list_prod_right
  intro F hF
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hF
  exact commute_signFactor A _ (h j hj) _

/-- A missing pair supplies a genuine trace-cancelling flip on the full register. -/
theorem missing_sign_trace_zero {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (e : Fin n → Bool) (xs : List (Fin n)) (j : Fin n) (hj : j ∉ xs) :
    Matrix.trace (frameSign Q j * signProduct Q e xs) = 0 := by
  let A := frameMajorana Q (j,false)
  let S := frameSign Q j
  let P := signProduct Q e xs
  have ha : A*A = 1 := frameMajorana_square Q hQ _
  have hs : A*S = -(S*A) := frameSign_flip Q hQ j
  have hp : A*P = P*A := (commute_signProduct Q e xs A (by
    intro k hk
    exact frameMajorana_commute_sign Q hQ j k false (fun he => hj (he ▸ hk)))).eq
  have hf : A*(S*P)*A = -(S*P) := by
    calc
      _ = (A*S)*P*A := by noncomm_ring
      _ = -(S*(A*P)*A) := by rw [hs]; noncomm_ring
      _ = -(S*P*(A*A)) := by rw [hp]; noncomm_ring
      _ = _ := by rw [ha,mul_one]
  have ht : Matrix.trace (A*(S*P)*A) = Matrix.trace (S*P) := by
    rw [Matrix.trace_mul_comm (A*(S*P)) A, ← mul_assoc, ha, one_mul]
  have hz := congrArg Matrix.trace hf
  rw [ht, Matrix.trace_neg] at hz
  change Matrix.trace (S*P) = 0
  linear_combination (1/2 : ℂ) * hz

/-- Exact trace of any nonrepeating ordered subproduct, with arbitrary signs. -/
theorem signProduct_trace {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (e : Fin n → Bool) (xs : List (Fin n)) (hx : xs.Nodup) :
    Matrix.trace (signProduct Q e xs) =
      ((1/2 : ℝ)^xs.length) • Matrix.trace (1 : Register n) := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    obtain ⟨hj,hxs⟩ := List.nodup_cons.mp hx
    rw [signProduct_cons, signFactor, Matrix.smul_mul, add_mul, one_mul,
      Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
      missing_sign_trace_zero Q hQ e xs j hj, smul_zero, add_zero, ih hxs,
      List.length_cons, pow_succ, smul_smul]
    congr 1
    ring


theorem signFactor_eigen {n : ℕ} (S : Register n) (hS : S*S = 1) (b : Bool) :
    S * signFactor S b = signValue b • signFactor S b := by
  simp only [signFactor, Matrix.mul_smul, mul_add, mul_one, hS]
  cases b <;> simp only [signValue, Bool.false_eq_true, if_false, if_true]
  <;> module

theorem signFactor_square {n : ℕ} (S : Register n) (hS : S*S = 1) (b : Bool) :
    signFactor S b * signFactor S b = signFactor S b := by
  have he := signFactor_eigen S hS b
  change ((1/2 : ℝ) • (1+signValue b • S)) * signFactor S b = _
  rw [Matrix.smul_mul, add_mul, one_mul, Matrix.smul_mul, he]
  cases b <;> simp only [signValue, Bool.false_eq_true, if_false, if_true]
  <;> module

theorem signFactor_hermitian {n : ℕ} (S : Register n) (hS : Sᴴ = S) (b : Bool) :
    (signFactor S b)ᴴ = signFactor S b := by
  simp only [signFactor, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, star_trivial, hS]

theorem signFactor_commute {n : ℕ} (S T : Register n) (h : Commute S T) (b c : Bool) :
    Commute (signFactor S b) (signFactor T c) :=
  commute_signFactor _ _ (commute_signFactor T S h.symm b).symm c

/-- The ordered product really has each designated eigenvalue. -/
theorem signProduct_eigen {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (e : Fin n → Bool) (xs : List (Fin n)) (j : Fin n) (hj : j ∈ xs) :
    frameSign Q j * signProduct Q e xs = signValue (e j) • signProduct Q e xs := by
  induction xs with
  | nil => simp at hj
  | cons k xs ih =>
    rw [signProduct_cons]
    rcases List.mem_cons.mp hj with he | ht
    · subst k
      rw [← mul_assoc, signFactor_eigen _ (frameSign_square Q hQ j), Matrix.smul_mul]
    · have hc := commute_signFactor (frameSign Q j) (frameSign Q k)
        (frameSign_commute Q hQ j k) (e k)
      calc
        _ = signFactor (frameSign Q k) (e k) *
            (frameSign Q j * signProduct Q e xs) := by rw [← mul_assoc, hc.eq, mul_assoc]
        _ = _ := by rw [ih ht, Matrix.mul_smul]

/-- Every subset product remains a Hermitian projection in the actual register. -/
theorem signProduct_projection {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (e : Fin n → Bool) (xs : List (Fin n)) :
    (signProduct Q e xs)ᴴ = signProduct Q e xs ∧
      signProduct Q e xs * signProduct Q e xs = signProduct Q e xs := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    let F := signFactor (frameSign Q j) (e j)
    let P := signProduct Q e xs
    have hf : Fᴴ = F := signFactor_hermitian _ (frameSign_hermitian Q hQ j) _
    have hff : F*F = F := signFactor_square _ (frameSign_square Q hQ j) _
    have hc : F*P = P*F := (commute_signProduct Q e xs F (by
      intro k _
      exact (commute_signFactor (frameSign Q k) (frameSign Q j)
        (frameSign_commute Q hQ k j) (e j)).symm)).eq
    change (F*P)ᴴ = F*P ∧ (F*P)*(F*P) = F*P
    constructor
    · rw [Matrix.conjTranspose_mul, hf, ih.1]
      exact hc.symm
    · calc
        _ = F*(P*F)*P := by noncomm_ring
        _ = (F*F)*(P*P) := by rw [← hc]; noncomm_ring
        _ = _ := by rw [hff, ih.2]

def jointSignProjector {n : ℕ} (Q : SingleParticle n) (e : Fin n → Bool) : Register n :=
  signProduct Q e (List.ofFn id)

theorem jointSignProjector_trace {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (e : Fin n → Bool) : Matrix.trace (jointSignProjector Q e) = 1 := by
  rw [jointSignProjector, signProduct_trace Q hQ e _ (List.nodup_ofFn.mpr Function.injective_id)]
  simp only [List.length_ofFn, Matrix.trace_one, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, ← mul_pow]
  norm_num

theorem jointSignProjector_nonzero {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (e : Fin n → Bool) : jointSignProjector Q e ≠ 0 := by
  intro hz
  have ht := jointSignProjector_trace Q hQ e
  rw [hz, Matrix.trace_zero] at ht
  exact zero_ne_one ht

theorem jointSignProjector_eigen {n : ℕ} (Q : SingleParticle n) (hQ : Qᵀ * Q = 1)
    (e : Fin n → Bool) (j : Fin n) :
    frameSign Q j * jointSignProjector Q e = signValue (e j) • jointSignProjector Q e :=
  signProduct_eigen Q hQ e _ j (by simp)



/-- Distinct assignments have orthogonal ranges in the original register. -/
theorem jointSignProjector_orthogonal {n : ℕ} (Q : SingleParticle n)
    (hQ : Qᵀ * Q = 1) (e f : Fin n → Bool) (hef : e ≠ f) :
    jointSignProjector Q e * jointSignProjector Q f = 0 := by
  have hex : ∃ j, e j ≠ f j := by
    by_contra! h
    exact hef (funext h)
  obtain ⟨j,hj⟩ := hex
  have hs : signValue (e j) ≠ signValue (f j) := by
    cases he : e j <;> cases hf : f j <;> simp_all [signValue] <;> norm_num
  let P := jointSignProjector Q e
  let R := jointSignProjector Q f
  let S := frameSign Q j
  have hp : S*P = signValue (e j) • P := jointSignProjector_eigen Q hQ e j
  have hr : S*R = signValue (f j) • R := jointSignProjector_eigen Q hQ f j
  have hc : S*P = P*S := (commute_signProduct Q e _ S (by
    intro k _
    exact frameSign_commute Q hQ j k)).eq
  have heq : signValue (e j) • (P*R) = signValue (f j) • (P*R) := by
    calc
      _ = (S*P)*R := by rw [hp, Matrix.smul_mul]
      _ = P*(S*R) := by rw [hc, mul_assoc]
      _ = _ := by rw [hr, Matrix.mul_smul]
  have hz : (signValue (e j) - signValue (f j)) • (P*R) = 0 := by
    rw [sub_smul, heq, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs)

/-- Each sign assignment supplies a nonzero simultaneous eigenvector, without
assuming an eigenbasis or replacing the original full-register representation. -/
theorem jointSignProjector_has_eigenvector {n : ℕ} (Q : SingleParticle n)
    (hQ : Qᵀ * Q = 1) (e : Fin n → Bool) :
    ∃ v : (Fin n → Fin 2) → ℂ, v ≠ 0 ∧
      ∀ j : Fin n, (frameSign Q j).mulVec v = signValue (e j) • v := by
  have hn := jointSignProjector_nonzero Q hQ e
  have hex : ∃ x y, jointSignProjector Q e x y ≠ 0 := by
    by_contra! h
    apply hn
    ext x y
    exact h x y
  obtain ⟨x,y,hxy⟩ := hex
  refine ⟨fun z => jointSignProjector Q e z y, ?_, ?_⟩
  · intro hzero
    exact hxy (congrFun hzero x)
  · intro j
    have he := jointSignProjector_eigen Q hQ e j
    funext z
    exact congrArg (fun M : Register n => M z y) he

#print axioms commute_signFactor
#print axioms commute_signProduct
#print axioms missing_sign_trace_zero
#print axioms signProduct_trace
#print axioms signFactor_eigen
#print axioms signFactor_square
#print axioms signFactor_hermitian
#print axioms signFactor_commute
#print axioms signProduct_eigen
#print axioms signProduct_projection
#print axioms jointSignProjector_trace
#print axioms jointSignProjector_nonzero
#print axioms jointSignProjector_eigen
#print axioms jointSignProjector_orthogonal
#print axioms jointSignProjector_has_eigenvector
end TrotterConnectedIsingResearch
