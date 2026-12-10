module

public import QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.PackedArithmetic
import Mathlib.Tactic.Linarith

/-!

Shared wire layout for reversible mixed-radix seed conversion.
The forward word computes the quotient and remainder, then clears
the packed address by XORing their recombination back into it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.SeedConversion

open PackedArithmetic
open BooleanNative (Gate run)
open PrefixControl (WireValues)
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath (Reg)

def splitMap (w i : ℕ) : ℕ :=
  if i < 2*w then i
  else if i < 2*w+divNodes w then 4*w+(i-2*w)
  else 2*w+(i-(2*w+divNodes w))

def joinMap (w i : ℕ) : ℕ :=
  if i < w then 2*w+i
  else if i < 2*w then i
  else if i < 3*w then w+i
  else if i < 3*w+joinNodes w then 4*w+(i-3*w)
  else i-(3*w+joinNodes w)

theorem splitMap_inj (w x y : ℕ) (hx : x < 2*w+divNodes w+2*w)
    (hy : y < 2*w+divNodes w+2*w) : splitMap w x = splitMap w y ↔ x = y := by
  unfold splitMap
  split_ifs <;> omega

theorem joinMap_inj (w x y : ℕ) (hx : x < 3*w+joinNodes w+w)
    (hy : y < 3*w+joinNodes w+w) : joinMap w x = joinMap w y ↔ x = y := by
  unfold joinMap
  split_ifs <;> omega

/-- Data banks are packed, divisor, quotient, remainder. Both
    arithmetic kernels share one work interval after these banks. -/
def convert (w : ℕ) : List Gate :=
  (splitWord w).map (Gate.rename (splitMap w)) ++ (joinWord w).map (Gate.rename (joinMap w))

def workspace (w : ℕ) : ℕ := 4*w+max (divNodes w) (joinNodes w)

/-- The conversion uses neither a device query nor a table of valid
    packed labels. The length and reuse bound is uniform in the divisor. -/
theorem conversion_ledger (w : ℕ) :
    (convert w).length ≤ 124*w^2+51*w+12 ∧ workspace w ≤ 20*w^2+10*w+2 := by
  obtain ⟨h₀,h₁⟩ := arithmetic_length w
  obtain ⟨s₀,s₁⟩ := arithmetic_space w
  constructor
  · simp only [convert,List.length_append,List.length_map]
    nlinarith
  · unfold workspace
    have h : 4*w + joinNodes w ≤ 20*w^2+10*w+2 := by nlinarith
    by_cases hh : divNodes w ≤ joinNodes w
    · rwa [max_eq_right hh]
    · rw [max_eq_left (le_of_not_ge hh)]
      nlinarith

def bank (w offset : ℕ) (s : WireValues) : Reg w := fun j => s (offset+j.val)

noncomputable def splitState (w : ℕ) (s : WireValues) : WireValues :=
  run ((splitWord w).map (Gate.rename (splitMap w))) s

private theorem div_fits (w : ℕ) (g : Gate) (hg : g ∈ splitWord w) :
    g.fits (2*w+divNodes w+2*w) :=
  BooleanNative.compile_fits (booleanWordDivDAG w) (divSelect w) g hg

private theorem join_fits (w : ℕ) (g : Gate) (hg : g ∈ joinWord w) :
    g.fits (3*w+joinNodes w+w) :=
  BooleanNative.compile_fits (joinGraph w) (joinSelect w) g hg

private theorem splitMap_bound (w i : ℕ) (hi : i < 2*w+divNodes w+2*w) :
    splitMap w i < workspace w := by
  unfold splitMap workspace
  have := le_max_left (divNodes w) (joinNodes w)
  split_ifs <;> omega

private theorem joinMap_bound (w i : ℕ) (hi : i < 3*w+joinNodes w+w) :
    joinMap w i < workspace w := by
  unfold joinMap workspace
  have := le_max_right (divNodes w) (joinNodes w)
  split_ifs <;> omega

/-- Each addressed gate fits the four data banks and their shared
    workspace. No pass needs a second arithmetic work bank. -/
theorem conversion_fits (w : ℕ) (g : Gate) (hg : g ∈ convert w) : g.fits (workspace w) := by
  rw [convert,List.mem_append] at hg
  rcases hg with hs | hj
  · obtain ⟨op,hm,rfl⟩ := List.mem_map.mp hs
    have hp := div_fits w op hm
    cases op <;> simp only [Gate.rename,Gate.fits] at hp ⊢
    · exact splitMap_bound w _ hp
    · exact ⟨splitMap_bound w _ hp.1, splitMap_bound w _ hp.2⟩
    · exact ⟨splitMap_bound w _ hp.1, splitMap_bound w _ hp.2.1, splitMap_bound w _ hp.2.2⟩
  · obtain ⟨op,hm,rfl⟩ := List.mem_map.mp hj
    have hp := join_fits w op hm
    cases op <;> simp only [Gate.rename,Gate.fits] at hp ⊢
    · exact joinMap_bound w _ hp
    · exact ⟨joinMap_bound w _ hp.1, joinMap_bound w _ hp.2⟩
    · exact ⟨joinMap_bound w _ hp.1, joinMap_bound w _ hp.2.1, joinMap_bound w _ hp.2.2⟩

/-- Both wire translations preserve every arithmetic gate's distinct
    controls and target. -/
theorem conversion_legal (w : ℕ) (g : Gate) (hg : g ∈ convert w) : g.legal := by
  rw [convert,List.mem_append] at hg
  rcases hg with hs | hj
  · obtain ⟨op,hm,rfl⟩ := List.mem_map.mp hs
    exact BooleanNative.rename_legal _ _ (fun x hx y hy => splitMap_inj w x y hx hy) op (div_fits w op hm)
      (BooleanNative.compile_legal (booleanWordDivDAG w) (divSelect w) op hm)
  · obtain ⟨op,hm,rfl⟩ := List.mem_map.mp hj
    exact BooleanNative.rename_legal _ _ (fun x hx y hy => joinMap_inj w x y hx hy) op (join_fits w op hm)
      (BooleanNative.compile_legal (joinGraph w) (joinSelect w) op hm)

/-- Adjoint conversion restores all data and shared arithmetic
    workspace wires on every starting register. -/
theorem conversion_reverse (w : ℕ) (s : WireValues) :
    run (convert w).reverse (run (convert w) s) = s :=
  BooleanNative.run_reverse _ (conversion_legal w) s

private theorem div_one (w : ℕ) (s : WireValues)
    (hs : ∀ i, 4*w ≤ i → i < workspace w → s i = false)
    (j : ℕ) (hj : j < 2*w+divNodes w+2*w) :
    splitState w s (splitMap w j) =
      if h : 2*w+divNodes w ≤ j ∧ j < 2*w+divNodes w+2*w then
        s (splitMap w j) ^^ booleanDAGValue (booleanWordDivDAG w)
          (fun i => s (splitMap w i.val)) (divSelect w ⟨j-(2*w+divNodes w),by omega⟩)
      else s (splitMap w j) := by
  unfold splitState
  rw [BooleanNative.run_rename _ _ (fun x hx y hy => splitMap_inj w x y hx hy) _ (div_fits w) _ _ hj]
  unfold splitWord
  exact BooleanNative.compile_execute (booleanWordDivDAG w) (divSelect w) _ (by
    intro i h₀ h₁
    change i < 2*w+divNodes w at h₁
    rw [show splitMap w i = 4*w+(i-2*w) by
      simp [splitMap,show ¬i < 2*w by omega,show i < 2*w+divNodes w by exact h₁]]
    apply hs _ (by omega)
    have hh : i-2*w < divNodes w := by omega
    exact Nat.add_lt_add_left (hh.trans_le (le_max_left _ _)) _) j

private theorem split_input (w : ℕ) (s : WireValues) :
    (fun j : Fin (2*w) => s (splitMap w j.val)) =
      booleanWordAdderInput w (bank w 0 s) (bank w w s) := by
  funext j
  unfold booleanWordAdderInput
  rw [show splitMap w j.val = j.val by simp [splitMap,j.isLt]]
  split
  · simp only [bank,Nat.zero_add]
  · change s j.val = s (w+(j.val-w))
    congr 1
    omega

private theorem split_bank (w : ℕ) (s : WireValues)
    (hs : ∀ i, 4*w ≤ i → i < workspace w → s i = false)
    (hzero : ∀ i, 2*w ≤ i → i < 4*w → s i = false) (j : Fin (2*w)) :
    splitState w s (2*w+j.val) =
      booleanDAGValue (booleanWordDivDAG w) (booleanWordAdderInput w (bank w 0 s) (bank w w s))
        (divSelect w j) := by
  let i := 2*w+divNodes w+j.val
  have h₀ : i < 2*w+divNodes w+2*w := by dsimp [i]; have := j.isLt; omega
  have h₁ : splitMap w i = 2*w+j.val := by
    simp [splitMap,i,show ¬2*w+divNodes w+j.val < 2*w by omega,
      show ¬2*w+divNodes w+j.val < 2*w+divNodes w by omega]
  have h := div_one w s hs i h₀
  rw [h₁,dite_eq_left ⟨by dsimp [i]; omega,h₀⟩,split_input,hzero _ (by omega)
    (by have := j.isLt; omega),Bool.false_xor] at h
  have he : (⟨i-(2*w+divNodes w),by omega⟩ : Fin (2*w)) = j := Fin.ext (by dsimp [i]; omega)
  rw [he] at h
  exact h

private theorem split_old (w : ℕ) (s : WireValues)
    (hs : ∀ i, 4*w ≤ i → i < workspace w → s i = false)
    (i : ℕ) (hi : i < 2*w) : splitState w s i = s i := by
  have h := div_one w s hs i (by omega)
  simpa [splitMap,hi,show ¬(2*w+divNodes w ≤ i ∧ i < 2*w+divNodes w+2*w) by omega] using h

private theorem split_scratch (w : ℕ) (s : WireValues)
    (hs : ∀ i, 4*w ≤ i → i < workspace w → s i = false)
    (i : ℕ) (h₀ : 4*w ≤ i) (h₁ : i < workspace w) : splitState w s i = false := by
  have hb : s i = false := hs i h₀ h₁
  by_cases hi : i < 4*w+divNodes w
  · let j := 2*w+(i-4*w)
    have h1 : j < 2*w+divNodes w := by dsimp [j]; omega
    have h2 : splitMap w j = i := by
      have hj : ¬j < 2*w := by dsimp [j]; omega
      simp [splitMap,hj,h1,j]
      omega
    have h := div_one w s hs j (by omega)
    rw [h2,dite_eq_right (by omega),hb] at h
    exact h
  · rw [← hb,splitState]
    apply BooleanNative.run_rename_keep (splitMap w) _ _ (div_fits w)
    intro j hj
    unfold splitMap
    split_ifs <;> omega

private theorem join_one (w : ℕ) (s : WireValues)
    (hs : ∀ i, 4*w ≤ i → i < workspace w → s i = false)
    (j : ℕ) (hj : j < 3*w+joinNodes w+w) :
    run ((joinWord w).map (Gate.rename (joinMap w))) s (joinMap w j) =
      if h : 3*w+joinNodes w ≤ j ∧ j < 3*w+joinNodes w+w then
        s (joinMap w j) ^^ booleanDAGValue (joinGraph w)
          (fun i => s (joinMap w i.val)) (joinSelect w ⟨j-(3*w+joinNodes w),by omega⟩)
      else s (joinMap w j) := by
  rw [BooleanNative.run_rename _ _ (fun x hx y hy => joinMap_inj w x y hx hy) _ (join_fits w) _ _ hj]
  unfold joinWord
  exact BooleanNative.compile_execute (joinGraph w) (joinSelect w) _ (by
    intro i h₀ h₁
    change i < 3*w+joinNodes w at h₁
    have hi : joinMap w i = 4*w+(i-3*w) := by
      unfold joinMap
      split_ifs <;> omega
    rw [hi]
    apply hs _ (by omega)
    have hh : i-3*w < joinNodes w := by omega
    exact Nat.add_lt_add_left (hh.trans_le (le_max_right _ _)) _) j

/-- Conversion is independent of the device. On its clean input
    register it preserves the exact quotient and remainder produced
    by the pinned divider, with the classical divisor unchanged. -/
theorem conversion_coordinates (w : ℕ) (s : WireValues)
    (hs : ∀ i, 4*w ≤ i → i < workspace w → s i = false)
    (hzero : ∀ i, 2*w ≤ i → i < 4*w → s i = false) :
    (∀ j : Fin (2*w), run (convert w) s (2*w+j.val) =
      booleanDAGValue (booleanWordDivDAG w) (booleanWordAdderInput w (bank w 0 s) (bank w w s))
        (divSelect w j)) ∧
    ∀ j : Fin w, run (convert w) s j =
      (s j ^^ booleanDAGValue (joinGraph w)
        (fun i => splitState w s (joinMap w i.val)) (joinSelect w j)) := by
  constructor
  · intro j
    rw [convert,BooleanNative.run_append]
    change run ((joinWord w).map (Gate.rename (joinMap w))) (splitState w s) (2*w+j.val) = _
    have hj := j.isLt
    by_cases h : j.val < w
    · have hm : joinMap w j.val = 2*w+j.val := by simp [joinMap,h]
      have hh := join_one w (splitState w s) (split_scratch w s hs) j.val (by omega)
      rw [hm,dite_eq_right (by omega)] at hh
      rw [hh,split_bank w s hs hzero]
    · have hm : joinMap w (w+j.val) = 2*w+j.val := by
        unfold joinMap
        split_ifs <;> omega
      have hh := join_one w (splitState w s) (split_scratch w s hs) (w+j.val) (by omega)
      rw [hm,dite_eq_right (by omega)] at hh
      rw [hh,split_bank w s hs hzero]
  · intro j
    rw [convert,BooleanNative.run_append]
    change run ((joinWord w).map (Gate.rename (joinMap w))) (splitState w s) j = _
    let i := 3*w+joinNodes w+j.val
    have hj := j.isLt
    have hm : joinMap w i = j.val := by unfold joinMap; dsimp [i]; split_ifs <;> omega
    have hh := join_one w (splitState w s) (split_scratch w s hs) i (by dsimp [i]; omega)
    rw [hm,dite_eq_left ⟨by dsimp [i]; omega,by dsimp [i]; omega⟩,split_old w s hs _ (by omega)] at hh
    have he : (⟨i-(3*w+joinNodes w),by dsimp [i]; omega⟩ : Fin w) = j :=
      Fin.ext (by dsimp [i]; omega)
    rw [he] at hh
    exact hh

/-- The divider's result retains the vertex and label, and the
    multiplication/addition pass clears every bit of the packed word.
    In particular the packed word contains no which-label information
    during the input reflection. -/
theorem conversion_clean_address (w : ℕ) (s : WireValues)
    (hs : ∀ i, 4*w ≤ i → i < workspace w → s i = false)
    (hzero : ∀ i, 2*w ≤ i → i < 4*w → s i = false) :
    let p := booleanWordLSBValue w (bank w 0 s)
    let d := booleanWordLSBValue w (bank w w s)
    let u := run (convert w) s
    booleanWordLSBValue w (bank w (2*w) u) = p/d ∧
      booleanWordLSBValue w (bank w (3*w) u) = p%d ∧ bank w 0 u = fun _ => false := by
  let p := booleanWordLSBValue w (bank w 0 s)
  let d := booleanWordLSBValue w (bank w w s)
  let u := run (convert w) s
  let mid := splitState w s
  let jinput : Reg (3*w) := fun i => mid (joinMap w i.val)
  let digits : Reg w := fun j => booleanDAGValue (joinGraph w) jinput (joinSelect w j)
  let divOut : Reg (2*w) := fun j =>
    booleanDAGValue (booleanWordDivDAG w) (booleanWordAdderInput w (bank w 0 s) (bank w w s))
      (divSelect w j)
  have hq : bank w (2*w) u = fun j => divOut ⟨j.val,by have := j.isLt; omega⟩ := by
    funext j
    exact (conversion_coordinates w s hs hzero).1 ⟨j.val,by have := j.isLt; omega⟩
  have hr : bank w (3*w) u = fun j => divOut ⟨w+j.val,by have := j.isLt; omega⟩ := by
    funext j
    have hh := (conversion_coordinates w s hs hzero).1 ⟨w+j.val,by have := j.isLt; omega⟩
    change u (2*w+(w+j.val)) = _ at hh
    simpa only [bank,← Nat.add_assoc,show 2*w+w = 3*w by omega] using hh
  obtain ⟨hQV,hRV⟩ := split_value w (bank w 0 s) (bank w w s)
  change booleanWordLSBValue w (fun j => divOut ⟨j.val,by have := j.isLt; omega⟩) = p/d at hQV
  change booleanWordLSBValue w (fun j => divOut ⟨w+j.val,by have := j.isLt; omega⟩) =
    (p%d)%2^w at hRV
  have hlt := value_lt w (bank w 0 s)
  have h₁ : p%d < 2^w := (Nat.mod_le _ _).trans_lt hlt
  rw [Nat.mod_eq_of_lt h₁] at hRV
  refine ⟨by rw [hq,hQV],by rw [hr,hRV],?_⟩
  have hA : (fun j : Fin w => jinput (first w j)) =
      fun j => divOut ⟨j.val,by have := j.isLt; omega⟩ := by
    funext j
    change mid (joinMap w j.val) = _
    rw [show joinMap w j.val = 2*w+j.val by simp [joinMap,j.isLt]]
    exact split_bank w s hs hzero ⟨j.val,by have := j.isLt; omega⟩
  have hB : (fun j : Fin w => jinput (second w j)) = bank w w s := by
    funext j
    change mid (joinMap w (w+j.val)) = s (w+j.val)
    have hj := j.isLt
    have hm : joinMap w (w+j.val) = w+j.val := by unfold joinMap; split_ifs <;> omega
    rw [hm]
    exact split_old w s hs (w+j.val) (by omega)
  have hC : (fun j : Fin w => jinput (third w j)) =
      fun j => divOut ⟨w+j.val,by have := j.isLt; omega⟩ := by
    funext j
    change mid (joinMap w (2*w+j.val)) = _
    have hj := j.isLt
    have hm : joinMap w (2*w+j.val) = 2*w+(w+j.val) := by unfold joinMap; split_ifs <;> omega
    rw [hm]
    exact split_bank w s hs hzero ⟨w+j.val,by omega⟩
  have hv : booleanWordLSBValue w digits = p := by
    change booleanWordLSBValue w (fun j => booleanDAGValue (joinGraph w) jinput (joinSelect w j)) = _
    rw [join_value,hA,hB,hC,hQV,hRV]
    change ((p/d)*d+p%d)%2^w = p
    rw [Nat.mul_comm (p/d) d,Nat.add_comm,Nat.mod_add_div,Nat.mod_eq_of_lt hlt]
  have hd : digits = bank w 0 s := value_injective w hv
  funext j
  have hh := (conversion_coordinates w s hs hzero).2 j
  change u j = (s j ^^ digits j) at hh
  simp only [bank,Nat.zero_add]
  change u j = false
  rw [hh,hd]
  simp [bank]

/-- Conversion preserves the divisor and returns the entire reserved
    shared work interval to zero. -/
theorem conversion_work (w : ℕ) (s : WireValues)
    (hs : ∀ i, 4*w ≤ i → i < workspace w → s i = false) :
    bank w w (run (convert w) s) = bank w w s ∧
      ∀ i, 4*w ≤ i → i < workspace w → run (convert w) s i = false := by
  let f := splitState w s
  constructor
  · funext j
    have hj := j.isLt
    have hm : joinMap w (w+j.val) = w+j.val := by unfold joinMap; split_ifs <;> omega
    have h := join_one w f (split_scratch w s hs) (w+j.val) (by omega)
    rw [hm,dite_eq_right (by omega)] at h
    change run (convert w) s (w+j.val) = _
    rw [convert,BooleanNative.run_append]
    exact h.trans (split_old w s hs _ (by omega))
  · intro i h₀ h₁
    rw [convert,BooleanNative.run_append]
    change run ((joinWord w).map (Gate.rename (joinMap w))) f i = _
    have hh : f i = false := split_scratch w s hs i h₀ h₁
    by_cases hi : i < 4*w+joinNodes w
    · let j := 3*w+(i-4*w)
      have hj : j < 3*w+joinNodes w := by dsimp [j]; omega
      have hm : joinMap w j = i := by
        unfold joinMap
        split_ifs <;> dsimp [j] at * <;> omega
      have h := join_one w f (split_scratch w s hs) j (by omega)
      rw [hm,dite_eq_right (by omega),hh] at h
      exact h
    · rw [← hh]
      apply BooleanNative.run_rename_keep (joinMap w) _ _ (join_fits w)
      intro j hj
      unfold joinMap
      split_ifs <;> omega

end QuantumAlgorithmResearch.KoopmanPopulationResidualQuantumCertification.Device.SeedConversion
