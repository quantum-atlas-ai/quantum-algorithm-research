import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalPlanReplay
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
set_option backward.isDefEq.respectTransparency false
/-! Actual independent 2h replay, stored-entry maximum and rational check.
The maximum uses original labels and max0, including empty/malformed data;
it is not a raw-law validator. Same-source consumers derive actual lengths,
guard budget and check success, without an input error/success certificate.
All matrices here are classical rational data or mathematical real products;
complex physical-channel assembly and bit complexity remain separate. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix
open scoped BigOperators

theorem replayBudget_le_completion (D h t : ℕ) : replayBudget D h t ≤ completionBudget D h t := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Nat.pow_le_pow_left (by omega : 2*D ≤ 20*D) t)

theorem replayBudget_double (D h t : ℕ) : replayBudget D (2*h) t ≤ replayBudget D h t := by
  have hd : ((2^h : ℕ) : ℝ) ≤ ((2^(2*h) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : h ≤ 2*h))
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hd

theorem targetGuardBits_certificate (n r k : ℕ) (hn : 0 < n) :
    6*((2^r : ℕ) : ℝ)*completionBudget (2^r) (targetGuardBits n r k) (2*n) <
      1/((2^(k+3) : ℕ) : ℝ) := by
  let D := 2^r
  have hD : 0 < D := by dsimp [D]; positivity
  have hl : 48*D ≤ 2^20*n^2*D^2 := by
    have hp : 1 ≤ n^2*D := by
      have hh : 0 < n^2*D := by positivity
      omega
    have hh := Nat.mul_le_mul_left (2^20*D) hp
    nlinarith
  have hs : 6*D*(20*D)^(2*n)*2^(k+3) < 2^(targetGuardBits n r k) := by
    calc
      _ = 2^k*(20*D)^(2*n)*(48*D) := by rw [Nat.pow_add]; norm_num; ring
      _ ≤ 2^k*(20*D)^(2*n)*(2^20*n^2*D^2) := Nat.mul_le_mul_left _ hl
      _ < _ := targetGuardBits_scaled n r k
  have hsR : (((6*D*(20*D)^(2*n)*2^(k+3) : ℕ) : ℝ)) < ((2^(targetGuardBits n r k) : ℕ) : ℝ) := by exact_mod_cast hs
  change 6*(D : ℝ)*(_/_) < _
  rw [← mul_div_assoc]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  push_cast at hsR ⊢
  dsimp [D] at hsR ⊢
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hsR ⊢
  nlinarith

theorem foldMax_cast_le (xs : List ℚ) (B : ℝ) :
    ((xs.foldr max 0 : ℚ) : ℝ) ≤ B ↔ 0 ≤ B ∧ ∀ q, q ∈ xs → (q : ℝ) ≤ B := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldr_cons,Rat.cast_max,max_le_iff,ih]
    constructor
    · rintro ⟨hq,h0,hs⟩
      refine ⟨h0,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hq
      · exact hs z hz
    · rintro ⟨h0,hs⟩
      exact ⟨hs q (by simp),h0,fun z hz => hs z (by simp [hz])⟩

def storedEntryError {n : ℕ} (T : RoundedTargets n) (x : Fin n)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits)) : ℚ :=
  (List.ofFn (fun a : Fin n => match (T.columns.get x).get a with
    | none => 0
    | some w => (List.ofFn (fun j : Fin (2^T.registerBits) =>
        |currentColumn M a.val j-w.getD j.val 0|)).foldr max 0)).foldr max 0

theorem storedEntryError_le {n : ℕ} (T : RoundedTargets n) (x : Fin n)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits)) (B : ℝ) :
    (storedEntryError T x M : ℝ) ≤ B ↔ 0 ≤ B ∧
      ∀ a w, (T.columns.get x).get a = some w → ∀ j : Fin (2^T.registerBits),
        |(currentColumn M a.val j : ℝ)-(w.getD j.val 0 : ℝ)| ≤ B := by
  rw [storedEntryError,foldMax_cast_le]
  constructor
  · rintro ⟨h0,hs⟩
    refine ⟨h0,?_⟩
    intro a w hw j
    have ha := hs _ (List.mem_ofFn.mpr ⟨a,rfl⟩)
    rw [hw] at ha
    have hj := ((foldMax_cast_le _ B).mp ha).2 _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
    simpa using hj
  · rintro ⟨h0,hs⟩
    refine ⟨h0,?_⟩
    intro q hq
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hq
    cases hw : (T.columns.get x).get a with
    | none => simpa [hw] using h0
    | some w =>
      apply (foldMax_cast_le _ B).mpr
      refine ⟨h0,?_⟩
      intro z hz
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
      simpa using hs a w hw j



def replayAllowance (D h t : ℕ) : ℚ := ((2*D)^t : ℕ)/((2^h : ℕ) : ℚ)

@[simp] theorem replayAllowance_cast (D h t : ℕ) :
    (replayAllowance D h t : ℝ) = replayBudget D h t := by simp [replayAllowance,replayBudget]

def completionCertificate {n : ℕ} (T : RoundedTargets n) (x : Fin n)
    (out : CompletionBlock (2^T.registerBits))
    (high : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits)) : ℚ :=
  (2^T.registerBits : ℕ)*(storedEntryError T x high+1/((2^T.classicalBits : ℕ) : ℚ)+
    replayAllowance (2^T.registerBits) (2*T.classicalBits) out.directions.length)

structure CheckedCompletion (D : ℕ) where
  block : CompletionBlock D
  highTable : Vector (Vector ℚ D) D
  bound : ℚ

def compileCheckedBlock {n : ℕ} (T : RoundedTargets n) (k : ℕ) (x : Fin n) :
    Option (CheckedCompletion (2^T.registerBits)) := do
  let out ← compileBlock T x
  let high ← replay (2*T.classicalBits) out.directions (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1)
  let bound := completionCertificate T x out high
  if bound ≤ 1/((2^(k+3) : ℕ) : ℚ) then some ⟨out,high,bound⟩ else none

theorem compileTargets_stored_error {n : ℕ}
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (a x : Fin n) (w : List ℚ) (hw : (T.columns.get x).get a = some w) :
    0 < P a x ∧ w.length = 2^T.registerBits ∧
      ∀ j : Fin (2^T.registerBits), |(w.getD j.val 0 : ℝ)-
        idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j| <
          1/((2^T.classicalBits : ℕ) : ℝ) := by
  obtain ⟨_,_,_,_,_,_,hcol⟩ := compileTargets_endpoint n C P k T hT
  have ha : 0 < P a x := by
    by_contra ha
    simp [hcol a x,ha] at hw
  rw [hcol a x,if_pos ha,Option.some.injEq] at hw
  subst w
  refine ⟨ha,by simp [roundedVector],?_⟩
  intro j
  rw [← List.getElem_eq_getD (h := by simpa only [roundedVector_length] using j.isLt) 0]
  exact (compileTargets_error n C P k T hT a x ha).2.2 j

theorem source_replay_certificate {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T) (x : Fin n) :
    ∃ out high, compileBlock T x = some out ∧
      replay (2*T.classicalBits) out.directions (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) = some high ∧
      out.directions.length ≤ 2*n ∧
      (∀ v, v ∈ out.directions → (1/2 : ℚ) ≤ ∑ j, (v.get j)^2) ∧
      (storedEntryError T x high : ℝ) ≤ 4*completionBudget (2^T.registerBits) T.classicalBits (2*n) ∧
      (completionCertificate T x out high : ℝ) ≤
        6*((2^T.registerBits : ℕ) : ℝ)*completionBudget (2^T.registerBits) T.classicalBits (2*n) := by
  obtain ⟨out,U,hout,hlen,hsafe,_,hlow,hcols⟩ := compileBlock_endpoint S C P hC hP k T hT x
  have hD : 1 ≤ 2^T.registerBits := Nat.one_le_pow _ 2 (by decide)
  have hnD := (compileTargets_endpoint n C P k T hT).2.2.2.2.1
  have hnonzero : ∀ v, v ∈ out.directions → (∑ j, (v.get j)^2) ≠ 0 := by
    intro v hv
    have hs := hsafe v hv
    linarith
  obtain ⟨high,hhigh⟩ := replay_exists (2*T.classicalBits) out.directions (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) hnonzero
  let A := completionBudget (2^T.registerBits) T.classicalBits (2*n)
  have hA0 : 0 ≤ A := completionBudget_nonneg _ _ _
  have hδ : 1/((2^T.classicalBits : ℕ) : ℝ) ≤ A := completionBudget_delta hD (2*n)
  have hB : replayBudget (2^T.registerBits) T.classicalBits out.directions.length ≤ A :=
    (replayBudget_le_completion _ _ _).trans (completionBudget_mono hD hlen)
  have hB2 : replayBudget (2^T.registerBits) (2*T.classicalBits) out.directions.length ≤ A :=
    (replayBudget_double _ _ _).trans hB
  have herrLow := replay_identity_error hD T.classicalBits out.directions out.table (compileBlock_replay T x out hout)
  have herrHigh := replay_identity_error hD (2*T.classicalBits) out.directions high hhigh
  have hmax : (storedEntryError T x high : ℝ) ≤ 4*A := by
    apply (storedEntryError_le T x high (4*A)).mpr
    refine ⟨by positivity,?_⟩
    intro a w hw j
    obtain ⟨ha,_,hq⟩ := compileTargets_stored_error C P k T hT a x w hw
    let aD : Fin (2^T.registerBits) := ⟨a.val,lt_of_lt_of_le a.isLt hnD⟩
    rw [currentColumn_eq high aD]
    have hcol := congrFun (hcols a ha aD rfl) j
    have hlowA := (hlow j aD).trans (completionBudget_mono hD hlen)
    rw [hcol] at hlowA
    have hlo := (herrLow j aD).trans hB
    have hhi := (herrHigh j aD).trans hB2
    have hqA := (hq j).le.trans hδ
    have h1 := abs_sub_le (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix high j aD : ℝ) (emittedProduct out.directions 1 j aD) (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table j aD : ℝ)
    rw [abs_sub_comm (emittedProduct out.directions 1 j aD) (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table j aD : ℝ)] at h1
    have h2 := abs_sub_le (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix high j aD : ℝ) (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table j aD : ℝ)
      (idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j)
    have h3 := abs_sub_le (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix high j aD : ℝ)
      (idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j) (w.getD j.val 0 : ℝ)
    rw [abs_sub_comm (idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j) (w.getD j.val 0 : ℝ)] at h3
    linarith
  refine ⟨out,high,hout,hhigh,hlen,hsafe,hmax,?_⟩
  simp only [completionCertificate,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,replayAllowance_cast]
  have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hmax hδ) hB2) (by positivity : (0 : ℝ) ≤ ((2^T.registerBits : ℕ) : ℝ))
  change _ ≤ 6*((2^T.registerBits : ℕ) : ℝ)*A
  nlinarith



theorem completionCertificate_nonneg {n : ℕ} (T : RoundedTargets n) (x : Fin n)
    (out : CompletionBlock (2^T.registerBits))
    (high : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits)) :
    0 ≤ completionCertificate T x out high := by
  have hm := ((storedEntryError_le T x high (storedEntryError T x high : ℝ)).mp (le_refl _)).1
  have hmq : 0 ≤ storedEntryError T x high := by exact_mod_cast hm
  unfold completionCertificate replayAllowance
  positivity

theorem replay_certificate_columns {n : ℕ}
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (x : Fin n) (out : CompletionBlock (2^T.registerBits))
    (high : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits))
    (hhigh : replay (2*T.classicalBits) out.directions (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) = some high)
    (a : Fin n) (ha : 0 < P a x) (aD : Fin (2^T.registerBits)) (haD : aD.val = a.val)
    (j : Fin (2^T.registerBits)) :
    ((2^T.registerBits : ℕ) : ℝ)*|emittedProduct out.directions 1 j aD-
      idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j| ≤
        (completionCertificate T x out high : ℝ) := by
  let w := roundedVector T.compression (P a x) T.classicalBits (2^T.registerBits) (finProdFinEquiv (a,x))
  have hw : (T.columns.get x).get a = some w := (compileTargets_error n C P k T hT a x ha).1
  have hq := (compileTargets_stored_error C P k T hT a x w hw).2.2 j
  have hm := ((storedEntryError_le T x high (storedEntryError T x high : ℝ)).mp (le_refl _)).2 a w hw j
  rw [← haD,currentColumn_eq high aD] at hm
  have hh := replay_identity_error (Nat.one_le_pow _ 2 (by decide)) (2*T.classicalBits) out.directions high hhigh j aD
  have ht1 := abs_sub_le (emittedProduct out.directions 1 j aD) (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix high j aD : ℝ) (w.getD j.val 0 : ℝ)
  rw [abs_sub_comm (emittedProduct out.directions 1 j aD) (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix high j aD : ℝ)] at ht1
  have ht2 := abs_sub_le (emittedProduct out.directions 1 j aD) (w.getD j.val 0 : ℝ)
    (idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j)
  have he : |emittedProduct out.directions 1 j aD-
      idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j| ≤
      (storedEntryError T x high : ℝ)+1/((2^T.classicalBits : ℕ) : ℝ)+
        replayBudget (2^T.registerBits) (2*T.classicalBits) out.directions.length := by linarith
  have hmul := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ ((2^T.registerBits : ℕ) : ℝ))
  simpa only [completionCertificate,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,replayAllowance_cast] using hmul

theorem compileCheckedBlock_endpoint {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T) (x : Fin n) :
    ∃ checked, compileCheckedBlock T k x = some checked ∧
      compileBlock T x = some checked.block ∧
      replay (2*T.classicalBits) checked.block.directions (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1) = some checked.highTable ∧
      checked.bound = completionCertificate T x checked.block checked.highTable ∧
      0 ≤ checked.bound ∧ checked.bound ≤ 1/((2^(k+3) : ℕ) : ℚ) ∧
      checked.block.directions.length ≤ 2*n ∧
      (∀ v, v ∈ checked.block.directions → (1/2 : ℚ) ≤ ∑ j, (v.get j)^2) ∧
      (emittedProduct checked.block.directions 1)ᵀ*emittedProduct checked.block.directions 1=1 ∧
      (∀ a, 0 < P a x → ∀ aD : Fin (2^T.registerBits), aD.val = a.val → ∀ j,
        ((2^T.registerBits : ℕ) : ℝ)*|emittedProduct checked.block.directions 1 j aD-
          idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j| ≤ (checked.bound : ℝ)) := by
  obtain ⟨out,high,hout,hhigh,hlen,hsafe,_,hcert⟩ := source_replay_certificate S C P hC hP k T hT x
  have hn : 0 < n := by have hlt := x.isLt; omega
  have hh := (compileTargets_endpoint n C P k T hT).2.2.2.1
  have hlim : (completionCertificate T x out high : ℝ) < 1/((2^(k+3) : ℕ) : ℝ) := by
    apply lt_of_le_of_lt hcert
    rw [hh]
    exact targetGuardBits_certificate n T.registerBits k hn
  have hlimQ : completionCertificate T x out high ≤ 1/((2^(k+3) : ℕ) : ℚ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hlim.le
  refine ⟨⟨out,high,completionCertificate T x out high⟩,?_,hout,hhigh,rfl,
    completionCertificate_nonneg T x out high,hlimQ,hlen,hsafe,?_,?_⟩
  · simp only [compileCheckedBlock,Option.bind_eq_bind,hout,Option.bind_some,hhigh,if_pos hlimQ]
  · apply emittedProduct_orthogonal out.directions 1 (by simp)
    intro v hv
    have hs := hsafe v hv
    linarith
  · intro a ha aD haD j
    exact replay_certificate_columns C P k T hT x out high hhigh a ha aD haD j



def compileCheckedBlocks {n : ℕ} (T : RoundedTargets n) (k : ℕ) :
    Vector (Option (CheckedCompletion (2^T.registerBits))) n := Vector.ofFn (compileCheckedBlock T k)

@[simp] theorem compileCheckedBlocks_get {n : ℕ} (T : RoundedTargets n) (k : ℕ) (x : Fin n) :
    (compileCheckedBlocks T k).get x = compileCheckedBlock T k x := by simp [compileCheckedBlocks,Vector.get]

theorem source_positive_column {n : ℕ} (S : General.CouplingSource (Fin n))
    (P : Fin n → Fin n → ℚ) (hP : ∀ a x, (P a x : ℝ) = S.kernel a x) (x : Fin n) :
    ∃ a, 0 < P a x := by
  by_contra h
  push Not at h
  have hs : (∑ a, S.kernel a x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro a _
    rw [← hP a x]
    exact_mod_cast h a
  rw [S.stochastic x] at hs
  norm_num at hs

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
