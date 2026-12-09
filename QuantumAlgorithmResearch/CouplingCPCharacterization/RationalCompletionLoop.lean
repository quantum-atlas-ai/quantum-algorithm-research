import QuantumAlgorithmResearch.CouplingCPCharacterization.RationalReflectionError
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
set_option backward.isDefEq.respectTransparency false
/-! Actual classical completion loop over ORIGINAL source labels. Directions
are computed once, accumulated backwards and reversed once on return. The
induction derives its reference, numerical budget and safe-direction facts;
these are not runtime certificates supplied by the caller. This module does
not yet compare the emitted rational product or its independent 2h replay. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
set_option autoImplicit false
set_option maxHeartbeats 700000
open Matrix
open scoped BigOperators

theorem targetGuardBits_scaled (n r k : ℕ) :
    2^k*(20*2^r)^(2*n)*(2^20*n^2*(2^r)^2) < 2^(targetGuardBits n r k) := by
  let D := 2^r
  let b := Nat.size (20*D-1)
  let c := Nat.size (4096*n^2*D^2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hb : 20*D ≤ 2^b := by
    have h := Nat.lt_size_self (20*D-1)
    change 20*D ≤ 2^(Nat.size (20*D-1))
    omega
  have hpow : (20*D)^(2*n) ≤ 2^(2*n*b) := by
    have h := Nat.pow_le_pow_left hb (2*n)
    simpa only [← Nat.pow_mul,Nat.mul_comm b (2*n)] using h
  have hc := Nat.lt_size_self (4096*n^2*D^2)
  have hq : 2^20*n^2*D^2 < 2^c*256 := by
    have h := Nat.mul_lt_mul_of_pos_left hc (by decide : 0 < 256)
    dsimp [c]
    nlinarith
  change 2^k*(20*D)^(2*n)*(2^20*n^2*D^2) < _
  calc
    _ ≤ 2^k*(2^(2*n*b))*(2^20*n^2*D^2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ < 2^k*(2^(2*n*b))*(2^c*256) :=
      Nat.mul_lt_mul_of_pos_left hq (by positivity)
    _ = _ := by
      change _ = 2^(k+2*n*b+c+8)
      simp only [Nat.pow_add]
      norm_num
      ring

theorem targetGuardBits_budget (n r k : ℕ) (hn : 0 < n) :
    (((20*2^r)^(2*n) : ℕ) : ℝ)/((2^(targetGuardBits n r k) : ℕ) : ℝ) <
      1/(((2^k : ℕ) : ℝ)*(2^20 : ℝ)*(n : ℝ)^2*((2^r : ℕ) : ℝ)^2) := by
  have hs := targetGuardBits_scaled n r k
  have hsR : (((2^k*(20*2^r)^(2*n)*(2^20*n^2*(2^r)^2) : ℕ) : ℝ)) <
      ((2^(targetGuardBits n r k) : ℕ) : ℝ) := by exact_mod_cast hs
  have hscale : (0 : ℝ) < ((2^(targetGuardBits n r k) : ℕ) : ℝ) := by positivity
  have hden : (0 : ℝ) < ((2^k : ℕ) : ℝ)*(2^20 : ℝ)*(n : ℝ)^2*((2^r : ℕ) : ℝ)^2 := by positivity
  apply (div_lt_div_iff₀ hscale hden).mpr
  push_cast at hsR ⊢
  nlinarith


noncomputable def completionBudget (D h t : ℕ) : ℝ :=
  (((20*D)^t : ℕ) : ℝ)/((2^h : ℕ) : ℝ)

theorem completionBudget_nonneg (D h t : ℕ) : 0 ≤ completionBudget D h t := by
  unfold completionBudget
  positivity

theorem completionBudget_mono {D h t s : ℕ} (hD : 1 ≤ D) (ht : t ≤ s) :
    completionBudget D h t ≤ completionBudget D h s := by
  apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ ((2^h : ℕ) : ℝ))
  exact_mod_cast (Nat.pow_le_pow_right (by omega : 1 ≤ 20*D) ht)

theorem completionBudget_delta {D h : ℕ} (hD : 1 ≤ D) (t : ℕ) :
    1/((2^h : ℕ) : ℝ) ≤ completionBudget D h t := by
  simpa [completionBudget] using completionBudget_mono (h := h) hD (Nat.zero_le t)

theorem completionBudget_succ (D h t : ℕ) :
    completionBudget D h (t+1) = 20*(D : ℝ)*completionBudget D h t := by
  simp only [completionBudget,Nat.pow_succ,Nat.cast_mul]
  push_cast
  ring

theorem completionBudget_step {D h t : ℕ} (hD : 1 ≤ D) (E : ℝ)
    (hE : E ≤ completionBudget D h t) :
    10*(D : ℝ)*(E+1/((2^h : ℕ) : ℝ)) ≤ completionBudget D h (t+1) := by
  rw [completionBudget_succ]
  have hδ := completionBudget_delta (h := h) hD t
  have hh := mul_le_mul_of_nonneg_left (add_le_add hE hδ) (by positivity : (0 : ℝ) ≤ 10*D)
  nlinarith

theorem targetGuardBits_small (n r k t : ℕ) (hn : 0 < n) (ht : t ≤ 2*n) :
    (((2^r : ℕ) : ℝ))*(completionBudget (2^r) (targetGuardBits n r k) t+
      1/((2^(targetGuardBits n r k) : ℕ) : ℝ)) < 1/4 := by
  let D := 2^r
  let h := targetGuardBits n r k
  let A := completionBudget D h (2*n)
  let den : ℝ := ((2^k : ℕ) : ℝ)*(2^20 : ℝ)*(n : ℝ)^2*((D : ℕ) : ℝ)^2
  have hD : 1 ≤ D := by
    have hp : 0 < D := by dsimp [D]; positivity
    omega
  have hA : A < 1/den := targetGuardBits_budget n r k hn
  have hden : 0 < den := by dsimp [den,D]; positivity
  have hlowN : 8*D ≤ 2^k*2^20*n^2*D^2 := by
    have hp : 1 ≤ 2^k*n^2*D := by
      have hpos : 0 < 2^k*n^2*D := by positivity
      omega
    have hh := Nat.mul_le_mul_left (2^20*D) hp
    nlinarith
  have hlow : 8*(D : ℝ) ≤ den := by dsimp [den]; exact_mod_cast hlowN
  have hprod : A*den < 1 := (lt_div_iff₀ hden).mp hA
  have hδ := completionBudget_delta (h := h) hD (2*n)
  have hm := completionBudget_mono (h := h) hD ht
  have hsum : completionBudget D h t+1/((2^h : ℕ) : ℝ) ≤ 2*A := by dsimp [A]; linarith
  have hleft := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 4*D)
  have hright := mul_le_mul_of_nonneg_right hlow (completionBudget_nonneg D h (2*n))
  change (D : ℝ)*_ < _
  nlinarith

structure PlannedUpdate (D : ℕ) where
  direction : DirectionStep D
  update : DirectionUpdate D

def sourcePlanStep {n : ℕ} (T : RoundedTargets n) (a x : Fin n)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits)) :
    Option (PlannedUpdate (2^T.registerBits)) :=
  (sourceDirection T a x (currentColumn M a.val)).bind (fun d =>
    (applyDirection M d T.classicalBits).map (fun out => ⟨d,out⟩))

theorem sourcePlanStep_projection {n : ℕ} (T : RoundedTargets n) (a x : Fin n)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits)) :
    (sourcePlanStep T a x M).map PlannedUpdate.update = sourceUpdate T a x M := by
  cases hd : sourceDirection T a x (currentColumn M a.val) with
  | none => simp [sourcePlanStep,sourceUpdate,hd]
  | some d => cases hu : applyDirection M d T.classicalBits <;> simp [sourcePlanStep,sourceUpdate,hd,hu]

theorem sourcePlanStep_data {n : ℕ} (T : RoundedTargets n) (a x : Fin n)
    (M : Vector (Vector ℚ (2^T.registerBits)) (2^T.registerBits))
    (p : PlannedUpdate (2^T.registerBits)) (hp : sourcePlanStep T a x M = some p) :
    sourceDirection T a x (currentColumn M a.val) = some p.direction ∧
    applyDirection M p.direction T.classicalBits = some p.update ∧
    sourceUpdate T a x M = some p.update := by
  cases hd : sourceDirection T a x (currentColumn M a.val) with
  | none => simp [sourcePlanStep,hd] at hp
  | some d =>
    cases hu : applyDirection M d T.classicalBits with
    | none => simp [sourcePlanStep,hd,hu] at hp
    | some out =>
      simp only [sourcePlanStep,hd,Option.bind_some,hu,Option.map_some,Option.some.injEq] at hp
      subst p
      exact ⟨rfl,hu,by simp [sourceUpdate,hd,hu]⟩

def pushDirections {D : ℕ} (old : List (Vector ℚ D)) (d : DirectionStep D) : List (Vector ℚ D) :=
  match d.second with
  | none => d.first :: old
  | some v => v :: d.first :: old

theorem pushDirections_length {D : ℕ} (old : List (Vector ℚ D)) (d : DirectionStep D) :
    (pushDirections old d).length = old.length+1+(if d.second.isSome then 1 else 0) := by
  cases hd : d.second <;> simp [pushDirections,hd]

theorem pushDirections_reverse {D : ℕ} (old : List (Vector ℚ D)) (d : DirectionStep D) :
    (pushDirections old d).reverse = old.reverse ++ [d.first] ++ d.second.toList := by
  cases hd : d.second <;> simp [pushDirections,hd,List.append_assoc]

structure CompletionAccum (D : ℕ) where
  table : Vector (Vector ℚ D) D
  directionsRev : List (Vector ℚ D)

structure CompletionBlock (D : ℕ) where
  table : Vector (Vector ℚ D) D
  directions : List (Vector ℚ D)

def completionStep {n : ℕ} (T : RoundedTargets n) (x a : Fin n)
    (z : CompletionAccum (2^T.registerBits)) : Option (CompletionAccum (2^T.registerBits)) :=
  match (T.columns.get x).get a with
  | none => some z
  | some _ => (sourcePlanStep T a x z.table).map (fun p =>
    ⟨p.update.resultTable,pushDirections z.directionsRev p.direction⟩)

def completionLoop {n : ℕ} (T : RoundedTargets n) (x : Fin n) :
    List (Fin n) → CompletionAccum (2^T.registerBits) → Option (CompletionAccum (2^T.registerBits))
  | [],z => some z
  | a::as,z => (completionStep T x a z).bind (completionLoop T x as)

def compileBlock {n : ℕ} (T : RoundedTargets n) (x : Fin n) : Option (CompletionBlock (2^T.registerBits)) :=
  (completionLoop T x (List.finRange n) ⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1,[]⟩).map (fun z => ⟨z.table,z.directionsRev.reverse⟩)

theorem completionStep_growth {n : ℕ} (T : RoundedTargets n) (x a : Fin n)
    (z out : CompletionAccum (2^T.registerBits)) (hout : completionStep T x a z = some out) :
    z.directionsRev.length ≤ out.directionsRev.length ∧ out.directionsRev.length ≤ z.directionsRev.length+2 := by
  cases hc : (T.columns.get x).get a with
  | none => simp [completionStep,hc] at hout; subst out; exact ⟨le_refl _,by omega⟩
  | some v =>
    cases hp : sourcePlanStep T a x z.table with
    | none => simp [completionStep,hc,hp] at hout
    | some p =>
      simp [completionStep,hc,hp] at hout
      subst out
      simp only [pushDirections_length]
      split_ifs <;> omega

theorem completionLoop_growth {n : ℕ} (T : RoundedTargets n) (x : Fin n) (as : List (Fin n))
    (z out : CompletionAccum (2^T.registerBits)) (hout : completionLoop T x as z = some out) :
    z.directionsRev.length ≤ out.directionsRev.length ∧ out.directionsRev.length ≤ z.directionsRev.length+2*as.length := by
  induction as generalizing z with
  | nil => simp [completionLoop] at hout; subst out; exact ⟨le_refl _,by simp⟩
  | cons a as ih =>
    cases hs : completionStep T x a z with
    | none => simp [completionLoop,hs] at hout
    | some q =>
      have hrest : completionLoop T x as q = some out := by simpa [completionLoop,hs] using hout
      obtain ⟨hlo,hhi⟩ := ih q hrest
      obtain ⟨hslo,hshi⟩ := completionStep_growth T x a z q hs
      simp only [List.length_cons]
      constructor <;> omega


theorem completionStep_success {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (x a : Fin n) (z : CompletionAccum (2^T.registerBits)) :
    ∃ out, completionStep T x a z = some out := by
  obtain ⟨_,_,_,_,_,_,hcol⟩ := compileTargets_endpoint n C P k T hT
  by_cases ha : 0 < P a x
  · obtain ⟨d,out,_,hup,_,_,_⟩ := sourceUpdate_endpoint S C P hC hP k T hT a x ha z.table
    have hp := sourcePlanStep_projection T a x z.table
    rw [hup] at hp
    cases hs : sourcePlanStep T a x z.table with
    | none => simp [hs] at hp
    | some p =>
      refine ⟨⟨p.update.resultTable,pushDirections z.directionsRev p.direction⟩,?_⟩
      simp [completionStep,hcol a x,ha,hs]
  · exact ⟨z,by simp [completionStep,hcol a x,ha]⟩

theorem completionLoop_success {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (x : Fin n) (as : List (Fin n)) (z : CompletionAccum (2^T.registerBits)) :
    ∃ out, completionLoop T x as z = some out := by
  induction as generalizing z with
  | nil => exact ⟨z,rfl⟩
  | cons a as ih =>
    obtain ⟨q,hq⟩ := completionStep_success S C P hC hP k T hT x a z
    obtain ⟨out,hout⟩ := ih q
    exact ⟨out,by simp [completionLoop,hq,hout]⟩

theorem compileBlock_success {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (x : Fin n) : ∃ out, compileBlock T x = some out ∧ out.directions.length ≤ 2*n := by
  obtain ⟨z,hz⟩ := completionLoop_success S C P hC hP k T hT x (List.finRange n) ⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1,[]⟩
  have hlen := (completionLoop_growth T x (List.finRange n) ⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1,[]⟩ z hz).2
  refine ⟨⟨z.table,z.directionsRev.reverse⟩,by simp [compileBlock,hz],?_⟩
  simpa using hlen


noncomputable def CompletionInvariant {n : ℕ} (T : RoundedTargets n) (P : Fin n → Fin n → ℚ)
    (x : Fin n) (done : List (Fin n)) (z : CompletionAccum (2^T.registerBits)) : Prop :=
  ∃ U : Matrix (Fin (2^T.registerBits)) (Fin (2^T.registerBits)) ℝ,
    Uᵀ*U=1 ∧
    (∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix z.table i j : ℝ)-U i j| ≤
      completionBudget (2^T.registerBits) T.classicalBits z.directionsRev.length) ∧
    (∀ b, b ∈ done → 0 < P b x → ∀ bD : Fin (2^T.registerBits), bD.val = b.val →
      (fun j => U j bD) = idealVector T.compression (P b x) (2^T.registerBits) (finProdFinEquiv (b,x))) ∧
    ∀ v, v ∈ z.directionsRev → (1/2 : ℚ) ≤ ∑ j, (v.get j)^2

theorem pushDirections_safe {D : ℕ} (old : List (Vector ℚ D)) (d : DirectionStep D)
    (hold : ∀ v, v ∈ old → (1/2 : ℚ) ≤ ∑ j, (v.get j)^2)
    (hf : (1/2 : ℚ) ≤ ∑ j, (d.first.get j)^2)
    (hs : ∀ v, d.second = some v → (1/2 : ℚ) ≤ ∑ j, (v.get j)^2) :
    ∀ v, v ∈ pushDirections old d → (1/2 : ℚ) ≤ ∑ j, (v.get j)^2 := by
  intro v hv
  cases hd : d.second with
  | none =>
    simp only [pushDirections,hd,List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hf
    · exact hold v hv
  | some w =>
    simp only [pushDirections,hd,List.mem_cons] at hv
    rcases hv with rfl | rfl | hv
    · exact hs _ hd
    · exact hf
    · exact hold v hv

theorem completionStep_invariant {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (x a : Fin n) (done : List (Fin n)) (z : CompletionAccum (2^T.registerBits))
    (hnot : a ∉ done) (hcap : z.directionsRev.length+2 ≤ 2*n)
    (hinv : CompletionInvariant T P x done z) :
    ∃ out, completionStep T x a z = some out ∧ CompletionInvariant T P x (a::done) out := by
  obtain ⟨U,hU,herr,hprior,hsafe⟩ := hinv
  obtain ⟨_,_,_,hh,_,_,hcol⟩ := compileTargets_endpoint n C P k T hT
  by_cases ha : 0 < P a x
  · have hn : 0 < n := by have hlt := x.isLt; omega
    have hD : 1 ≤ 2^T.registerBits := by
      have hp : 0 < 2^T.registerBits := by positivity
      omega
    let E := completionBudget (2^T.registerBits) T.classicalBits z.directionsRev.length
    have hsmall : (((2^T.registerBits : ℕ) : ℝ))*(E+1/((2^T.classicalBits : ℕ) : ℝ)) ≤ 1/4 := by
      dsimp [E]
      rw [hh]
      exact (targetGuardBits_small n T.registerBits k z.directionsRev.length hn (by omega)).le
    obtain ⟨aD,d,out,haD,hd,hout,_,hR,herror⟩ := sourceUpdate_entry_error S C P hC hP k T hT a x ha
      z.table U hU E (completionBudget_nonneg _ _ _) herr hsmall
    have happly : applyDirection z.table d T.classicalBits = some out := by simpa [sourceUpdate,hd] using hout
    have hplan : sourcePlanStep T a x z.table = some ⟨d,out⟩ := by simp [sourcePlanStep,hd,happly]
    let w := idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))
    let R := referenceCompletion d.plus U w aD
    let q : CompletionAccum (2^T.registerBits) := ⟨out.resultTable,pushDirections z.directionsRev d⟩
    have hstep : completionStep T x a z = some q := by simp [completionStep,hcol a x,ha,hplan,q]
    have hflag := sourceDirection_second_flag T a x _ d hd
    have hlen : q.directionsRev.length = z.directionsRev.length+1+(if d.plus then 1 else 0) := by
      dsimp [q]
      rw [pushDirections_length,hflag]
    have hb₁ := completionBudget_step (h := T.classicalBits) (t := z.directionsRev.length) hD E (le_refl _)
    have hb₂ := completionBudget_step (h := T.classicalBits) (t := z.directionsRev.length+1) hD _ hb₁
    have hgeom := sourceReference_endpoint S C P hC hP k T hT a x ha z.table U hU E herr hsmall
    obtain ⟨aE,dE,haE,hdE,_,_,_,_,hmap,_⟩ := hgeom
    have heA : aE = aD := Fin.ext (haE.trans haD.symm)
    have heD : dE = d := Option.some.inj (hdE.symm.trans hd)
    subst aE
    subst dE
    obtain ⟨ds,hds,hfs,_,_,hss⟩ := sourceDirection_endpoint S C P hC hP k T hT a x ha (currentColumn z.table a.val)
    have heS : ds = d := Option.some.inj (hds.symm.trans hd)
    subst ds
    refine ⟨q,hstep,R,hR,?_,?_,?_⟩
    · intro i j
      change |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.resultTable i j : ℝ)-referenceCompletion d.plus U w aD i j| ≤
        completionBudget (2^T.registerBits) T.classicalBits q.directionsRev.length
      rw [hlen]
      cases hp : d.plus
      · simp only [Bool.false_eq_true,if_false,add_zero]
        apply le_trans ?_ hb₁
        simpa only [hp,Bool.false_eq_true,if_false] using herror i j
      · simp only [if_true]
        apply le_trans ?_ hb₂
        simpa only [hp,if_true] using herror i j
    · intro b hb hpb bD hbD
      rcases List.mem_cons.mp hb with rfl | hbdone
      · have heB : bD = aD := Fin.ext (hbD.trans haD.symm)
        subst bD
        exact hmap
      · have hab : a ≠ b := by intro he; subst b; exact hnot hbdone
        exact sourceReference_prescribed S C P hC hP k T hT a b x ha hpb hab aD bD haD hbD U hU
          (hprior b hbdone hpb bD hbD) d.plus
    · exact pushDirections_safe z.directionsRev d hsafe hfs (fun v hv => (hss v hv).1)
  · refine ⟨z,by simp [completionStep,hcol a x,ha],U,hU,herr,?_,hsafe⟩
    intro b hb hpb bD hbD
    rcases List.mem_cons.mp hb with rfl | hb
    · exact False.elim (ha hpb)
    · exact hprior b hb hpb bD hbD


theorem completionLoop_invariant {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (x : Fin n) (todo done : List (Fin n)) (z : CompletionAccum (2^T.registerBits))
    (hnd : todo.Nodup) (hfresh : ∀ a, a ∈ todo → a ∉ done)
    (hcap : z.directionsRev.length+2*todo.length ≤ 2*n)
    (hinv : CompletionInvariant T P x done z) :
    ∃ out, completionLoop T x todo z = some out ∧ CompletionInvariant T P x (todo.reverse++done) out := by
  induction todo generalizing done z with
  | nil => exact ⟨z,rfl,by simpa using hinv⟩
  | cons a as ih =>
    obtain ⟨hnotas,hndas⟩ := List.nodup_cons.mp hnd
    have hnotdone : a ∉ done := hfresh a (by simp)
    have hcapstep : z.directionsRev.length+2 ≤ 2*n := by
      simp only [List.length_cons] at hcap
      omega
    obtain ⟨q,hq,hqi⟩ := completionStep_invariant S C P hC hP k T hT x a done z hnotdone hcapstep hinv
    have hqcap : q.directionsRev.length+2*as.length ≤ 2*n := by
      have hg := (completionStep_growth T x a z q hq).2
      simp only [List.length_cons] at hcap
      omega
    have hqfresh : ∀ b, b ∈ as → b ∉ a::done := by
      intro b hb hmem
      rcases List.mem_cons.mp hmem with he | hbd
      · subst b
        exact hnotas hb
      · exact hfresh b (by simp [hb]) hbd
    obtain ⟨out,hout,houti⟩ := ih (a::done) q hndas hqfresh hqcap hqi
    refine ⟨out,by simp [completionLoop,hq,hout],?_⟩
    simpa [List.reverse_cons,List.append_assoc] using houti

/-- Complete actual per-x loop, with no input reference/error/guard certificate. -/
theorem compileBlock_endpoint {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (x : Fin n) :
    ∃ out U, compileBlock T x = some out ∧ out.directions.length ≤ 2*n ∧
      (∀ v, v ∈ out.directions → (1/2 : ℚ) ≤ ∑ j, (v.get j)^2) ∧ Uᵀ*U=1 ∧
      (∀ i j, |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table i j : ℝ)-U i j| ≤
        completionBudget (2^T.registerBits) T.classicalBits out.directions.length) ∧
      (∀ a, 0 < P a x → ∀ aD : Fin (2^T.registerBits), aD.val = a.val →
        (fun j => U j aD) = idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x))) := by
  let z₀ : CompletionAccum (2^T.registerBits) := ⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1,[]⟩
  have hi : CompletionInvariant T P x [] z₀ := by
    refine ⟨1,by simp,?_,?_,?_⟩
    · intro i j
      have he : (Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix z₀.table i j : ℝ) = (1 : Matrix (Fin (2^T.registerBits)) (Fin (2^T.registerBits)) ℝ) i j := by
        by_cases hij : i = j <;> simp [z₀,Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix_materializeData,Matrix.one_apply,hij]
      rw [he,sub_self,abs_zero]
      exact completionBudget_nonneg _ _ _
    · intro b hb
      cases hb
    · intro v hv
      cases hv
  obtain ⟨z,hz,hzi⟩ := completionLoop_invariant S C P hC hP k T hT x (List.finRange n) [] z₀
    (List.nodup_finRange n) (by simp) (by simp [z₀]) hi
  obtain ⟨U,hU,herr,hprior,hsafe⟩ := hzi
  have hlen := (completionLoop_growth T x (List.finRange n) z₀ z hz).2
  refine ⟨⟨z.table,z.directionsRev.reverse⟩,U,by simp [compileBlock,hz,z₀],?_,?_,hU,?_,?_⟩
  · simpa [z₀] using hlen
  · intro v hv
    exact hsafe v (by simpa using hv)
  · simpa using herr
  · intro a ha aD haD
    exact hprior a (by simp) ha aD haD


/-- Actual rounded columns, with the selected numerical budget derived from
n/r/k rather than provided as a success certificate. -/
theorem compileBlock_columns {n : ℕ} (S : General.CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (x : Fin n) :
    ∃ out, compileBlock T x = some out ∧ out.directions.length ≤ 2*n ∧
      (∀ v, v ∈ out.directions → (1/2 : ℚ) ≤ ∑ j, (v.get j)^2) ∧
      (∀ a, 0 < P a x → ∀ aD : Fin (2^T.registerBits), aD.val = a.val → ∀ j,
        |(Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.tableMatrix out.table j aD : ℝ)-idealVector T.compression (P a x) (2^T.registerBits) (finProdFinEquiv (a,x)) j| <
          1/(((2^k : ℕ) : ℝ)*(2^20 : ℝ)*(n : ℝ)^2*((2^T.registerBits : ℕ) : ℝ)^2)) := by
  obtain ⟨out,U,hout,hlen,hsafe,_,herr,hcol⟩ := compileBlock_endpoint S C P hC hP k T hT x
  have hn : 0 < n := by have hlt := x.isLt; omega
  have hD : 1 ≤ 2^T.registerBits := by
    have hp : 0 < 2^T.registerBits := by positivity
    omega
  obtain ⟨_,_,_,hh,_,_,_⟩ := compileTargets_endpoint n C P k T hT
  have hbudget : completionBudget (2^T.registerBits) T.classicalBits out.directions.length <
      1/(((2^k : ℕ) : ℝ)*(2^20 : ℝ)*(n : ℝ)^2*((2^T.registerBits : ℕ) : ℝ)^2) := by
    apply lt_of_le_of_lt (completionBudget_mono hD hlen)
    rw [hh]
    exact targetGuardBits_budget n T.registerBits k hn
  refine ⟨out,hout,hlen,hsafe,?_⟩
  intro a ha aD haD j
  have hentry := congrFun (hcol a ha aD haD) j
  rw [← hentry]
  exact (herr j aD).trans_lt hbudget

def compileBlocks {n : ℕ} (T : RoundedTargets n) :
    Vector (Option (CompletionBlock (2^T.registerBits))) n := Vector.ofFn (compileBlock T)

@[simp] theorem compileBlocks_get {n : ℕ} (T : RoundedTargets n) (x : Fin n) :
    (compileBlocks T).get x = compileBlock T x := by simp [compileBlocks,Vector.get]

theorem compileBlock_length {n : ℕ} (T : RoundedTargets n) (x : Fin n)
    (out : CompletionBlock (2^T.registerBits)) (hout : compileBlock T x = some out) :
    out.directions.length ≤ 2*n := by
  cases hz : completionLoop T x (List.finRange n) ⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1,[]⟩ with
  | none => simp [compileBlock,hz] at hout
  | some z =>
    simp only [compileBlock,hz,Option.map_some,Option.some.injEq] at hout
    subst out
    simpa using (completionLoop_growth T x (List.finRange n) ⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1,[]⟩ z hz).2

theorem compileBlocks_directionCount {n : ℕ} (T : RoundedTargets n) :
    (∑ x, (((compileBlocks T).get x).map (fun out => out.directions.length)).getD 0) ≤ 2*n^2 := by
  have hb (x : Fin n) : (((compileBlocks T).get x).map (fun out => out.directions.length)).getD 0 ≤ 2*n := by
    rw [compileBlocks_get]
    cases hx : compileBlock T x with
    | none => simp
    | some out => simpa using compileBlock_length T x out hx
  have hh := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin n))) => hb x)
  simpa [pow_two,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
