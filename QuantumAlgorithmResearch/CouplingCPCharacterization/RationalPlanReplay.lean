import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalCompletionLoop
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
set_option backward.isDefEq.respectTransparency false
/-! Replay the SAME emitted rational directions, without reselecting branches.
The actual completion table is h replay from identity. The distinct exact
real product uses actual rational directions, not the ideal loop reference.
Successful replay has entry error at most (2D)^t / 2^h. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix
open scoped BigOperators

def replay {D : ℕ} (h : ℕ) : List (Vector ℚ D) → Vector (Vector ℚ D) D → Option (Vector (Vector ℚ D) D)
  | [],M => some M
  | v::vs,M => (reflectUpdate M v h).bind (fun z => replay h vs z.table)

theorem replay_append {D : ℕ} (h : ℕ) (vs ws : List (Vector ℚ D)) (M : Vector (Vector ℚ D) D) :
    replay h (vs++ws) M = (replay h vs M).bind (replay h ws) := by
  induction vs generalizing M with
  | nil => rfl
  | cons v vs ih =>
    cases hz : reflectUpdate M v h with
    | none => simp [replay,hz]
    | some z => simp [replay,hz,ih]

theorem applyDirection_replay {D : ℕ} (h : ℕ) (M : Vector (Vector ℚ D) D) (d : DirectionStep D)
    (out : DirectionUpdate D) (hout : applyDirection M d h = some out) :
    replay h ([d.first]++d.second.toList) M = some out.resultTable := by
  obtain ⟨hf,hs⟩ := applyDirection_data M d h out hout
  rcases hs with ⟨hd,hout⟩ | ⟨v,z,hd,hout,hz⟩
  · simp [hd,replay,hf,DirectionUpdate.resultTable,hout]
  · simp [hd,replay,hf,hz,DirectionUpdate.resultTable,hout]

theorem completionStep_replay {n : ℕ} (T : RoundedTargets n) (x a : Fin n)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits))
    (z out : CompletionAccum (2^T.registerBits))
    (hin : replay T.classicalBits z.directionsRev.reverse M = some z.table)
    (hout : completionStep T x a z = some out) :
    replay T.classicalBits out.directionsRev.reverse M = some out.table := by
  cases hc : (T.columns.get x).get a with
  | none => simp [completionStep,hc] at hout; subst out; exact hin
  | some v =>
    cases hp : sourcePlanStep T a x z.table with
    | none => simp [completionStep,hc,hp] at hout
    | some p =>
      simp only [completionStep,hc,hp,Option.map_some,Option.some.injEq] at hout
      subst out
      dsimp only
      rw [pushDirections_reverse,List.append_assoc,replay_append,hin,Option.bind_some]
      exact applyDirection_replay T.classicalBits z.table p.direction p.update (sourcePlanStep_data T a x z.table p hp).2.1

theorem completionLoop_replay {n : ℕ} (T : RoundedTargets n) (x : Fin n)
    (as : List (Fin n)) (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits))
    (z out : CompletionAccum (2^T.registerBits))
    (hin : replay T.classicalBits z.directionsRev.reverse M = some z.table)
    (hout : completionLoop T x as z = some out) :
    replay T.classicalBits out.directionsRev.reverse M = some out.table := by
  induction as generalizing z with
  | nil => simp [completionLoop] at hout; subst out; exact hin
  | cons a as ih =>
    cases hs : completionStep T x a z with
    | none => simp [completionLoop,hs] at hout
    | some q =>
      apply ih q (completionStep_replay T x a M z q hin hs)
      simpa [completionLoop,hs] using hout

theorem compileBlock_replay {n : ℕ} (T : RoundedTargets n) (x : Fin n)
    (out : CompletionBlock (2^T.registerBits)) (hout : compileBlock T x = some out) :
    replay T.classicalBits out.directions (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) = some out.table := by
  cases hz : completionLoop T x (List.finRange n) ⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1,[]⟩ with
  | none => simp [compileBlock,hz] at hout
  | some z =>
    simp only [compileBlock,hz,Option.map_some,Option.some.injEq] at hout
    subst out
    exact completionLoop_replay T x (List.finRange n) (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) ⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1,[]⟩ z rfl hz

theorem replay_exists {D : ℕ} (h : ℕ) (vs : List (Vector ℚ D)) (M : Vector (Vector ℚ D) D)
    (hsafe : ∀ v, v ∈ vs → (∑ j, (v.get j)^2) ≠ 0) :
    ∃ out, replay h vs M = some out := by
  induction vs generalizing M with
  | nil => exact ⟨M,rfl⟩
  | cons v vs ih =>
    obtain ⟨z,hz⟩ := reflectUpdate_exists M v h (hsafe v (by simp))
    obtain ⟨out,hout⟩ := ih z.table (fun w hw => hsafe w (by simp [hw]))
    exact ⟨out,by simp [replay,hz,hout]⟩



noncomputable def replayBudget (D h t : ℕ) : ℝ :=
  (((2*D)^t : ℕ) : ℝ)/((2^h : ℕ) : ℝ)

theorem replayBudget_nonneg (D h t : ℕ) : 0 ≤ replayBudget D h t := by
  unfold replayBudget
  positivity

theorem replayBudget_delta {D h : ℕ} (hD : 1 ≤ D) (t : ℕ) :
    1/((2^h : ℕ) : ℝ) ≤ replayBudget D h t := by
  unfold replayBudget
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Nat.one_le_pow t (2*D) (by omega : 1 ≤ 2*D))

theorem replayBudget_succ (D h t : ℕ) :
    replayBudget D h (t+1) = 2*(D : ℝ)*replayBudget D h t := by
  simp only [replayBudget,Nat.pow_succ,Nat.cast_mul]
  push_cast
  ring

noncomputable def emittedProduct {D : ℕ} : List (Vector ℚ D) → Matrix (Fin D) (Fin D) ℝ → Matrix (Fin D) (Fin D) ℝ
  | [],U => U
  | v::vs,U => emittedProduct vs (referenceHouseholder (fun j => (v.get j : ℝ))*U)

theorem emittedProduct_orthogonal {D : ℕ} (vs : List (Vector ℚ D))
    (U : Matrix (Fin D) (Fin D) ℝ) (hU : Uᵀ*U=1)
    (hsafe : ∀ v, v ∈ vs → (∑ j, (v.get j)^2) ≠ 0) :
    (emittedProduct vs U)ᵀ*emittedProduct vs U = 1 := by
  induction vs generalizing U with
  | nil => exact hU
  | cons v vs ih =>
    have hv : (∑ j, (v.get j : ℝ)^2) ≠ 0 := by exact_mod_cast hsafe v (by simp)
    exact ih _ (orthogonal_mul _ _ (referenceHouseholder_orthogonal _ hv) hU)
      (fun w hw => hsafe w (by simp [hw]))

theorem orthogonal_mul_entry_error {D : ℕ} (H A B : Matrix (Fin D) (Fin D) ℝ)
    (hH : Hᵀ*H=1) (E : ℝ) (hE : ∀ i j, |A i j-B i j| ≤ E) (i j : Fin D) :
    |(H*A) i j-(H*B) i j| ≤ (D : ℝ)*E := by
  calc
    _ = |∑ a, H i a*(A a j-B a j)| := by
      congr 1
      simp only [Matrix.mul_apply,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ ∑ a, |H i a*(A a j-B a j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin D, E := by
      apply Finset.sum_le_sum
      intro a _
      have hh : |H i a| ≤ 1 := unit_abs_le_one _ (orthogonal_column_unit H hH a) i
      rw [abs_mul]
      calc
        _ ≤ |A a j-B a j| := by simpa using mul_le_mul_of_nonneg_right hh (abs_nonneg (A a j-B a j))
        _ ≤ E := hE a j
    _ = _ := by simp

theorem reflectUpdate_replay_error {D : ℕ} (M : Vector (Vector ℚ D) D) (v : Vector ℚ D)
    (h : ℕ) (out : ReflectionUpdate D) (hout : reflectUpdate M v h = some out)
    (U : Matrix (Fin D) (Fin D) ℝ) (E : ℝ)
    (hE : ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j : ℝ)-U i j| ≤ E) (i j : Fin D) :
    |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j : ℝ)-(referenceHouseholder (fun a => (v.get a : ℝ))*U) i j| ≤
      (D : ℝ)*E+1/((2^h : ℕ) : ℝ) := by
  have hd := reflectUpdate_data M v h out hout
  have hv : (∑ a, (v.get a : ℝ)^2) ≠ 0 := by exact_mod_cast (hd.1 ▸ hd.2.1)
  have hH := referenceHouseholder_orthogonal (fun a => (v.get a : ℝ)) hv
  have hr := reflectUpdate_reference_error M v h out hout i j
  have he := orthogonal_mul_entry_error _ (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M)) U hH E hE i j
  have ht := abs_sub_le (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j : ℝ)
    ((referenceHouseholder (fun a => (v.get a : ℝ))*Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.realMatrix (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M)) i j)
    ((referenceHouseholder (fun a => (v.get a : ℝ))*U) i j)
  linarith

theorem replay_error {D : ℕ} (hD : 1 ≤ D) (h : ℕ) (vs : List (Vector ℚ D))
    (M out : Vector (Vector ℚ D) D) (hout : replay h vs M = some out)
    (U : Matrix (Fin D) (Fin D) ℝ) (t : ℕ)
    (hE : ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix M i j : ℝ)-U i j| ≤ replayBudget D h t) :
    ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out i j : ℝ)-emittedProduct vs U i j| ≤ replayBudget D h (t+vs.length) := by
  induction vs generalizing M U t with
  | nil => simp [replay] at hout; subst out; simpa [emittedProduct] using hE
  | cons v vs ih =>
    cases hz : reflectUpdate M v h with
    | none => simp [replay,hz] at hout
    | some z =>
      have hrest : replay h vs z.table = some out := by simpa [replay,hz] using hout
      have hnext : ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix z.table i j : ℝ)-
          (referenceHouseholder (fun a => (v.get a : ℝ))*U) i j| ≤ replayBudget D h (t+1) := by
        intro i j
        apply (reflectUpdate_replay_error M v h z hz U _ hE i j).trans
        rw [replayBudget_succ]
        have hδ := replayBudget_delta (h := h) hD t
        have hp := mul_le_mul_of_nonneg_right (by exact_mod_cast hD : (1 : ℝ) ≤ D) (replayBudget_nonneg D h t)
        nlinarith
      have hr := ih z.table hrest _ (t+1) hnext
      simpa [emittedProduct,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr

theorem replay_identity_error {D : ℕ} (hD : 1 ≤ D) (h : ℕ) (vs : List (Vector ℚ D))
    (out : Vector (Vector ℚ D) D) (hout : replay h vs (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) = some out) :
    ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out i j : ℝ)-emittedProduct vs 1 i j| ≤ replayBudget D h vs.length := by
  have hE : ∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData (1 : Matrix (Fin D) (Fin D) ℚ)) i j : ℝ)-(1 : Matrix (Fin D) (Fin D) ℝ) i j| ≤ replayBudget D h 0 := by
    intro i j
    have he : (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData (1 : Matrix (Fin D) (Fin D) ℚ)) i j : ℝ) =
        (1 : Matrix (Fin D) (Fin D) ℝ) i j := by
      by_cases hij : i=j <;> simp [Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix_materializeData,Matrix.one_apply,hij]
    rw [he,sub_self,abs_zero]
    exact replayBudget_nonneg _ _ _
  simpa only [Nat.zero_add] using replay_error hD h vs (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) out hout 1 0 hE



end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
