import QuantumAlgorithmResearch.TrotterCommutatorTightness.LongRangeLatticeSources
import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers

/-! Closed counts consume the actual offset-major pair source list. Finite
sets and coordinate equivalences are used only for scalar counting; no source
order or endpoint orientation in the original word is changed. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TrotterLongRangeResearch

open Qatlib.Concepts.FiniteLattice (LatticeSite latticeDist latticeDist_comm)
open Matrix Qatlib.Concepts.ChannelTheory.Stinespring Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.GateVocabulary.GateVocab Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.MatrixAccess.KnownFrameSynth Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit
open scoped Classical BigOperators

def coordinatePairCount (L R : ℕ) : ℕ :=
  ∑ x : Fin L, ∑ y : Fin L, if Nat.dist x.val y.val ≤ R then 1 else 0

def orderedNearPairs (d L R : ℕ) : Finset (LatticeSite d L × LatticeSite d L) :=
  Finset.univ.filter (fun p => latticeDist p.1 p.2 ≤ R)

private theorem fin_count_lt (L R : ℕ) (hR : R ≤ L) :
    (∑ i : Fin L, if i.val < R then 1 else 0) = R := by
  induction R with
  | zero => simp
  | succ R ih =>
    have hr : R < L := by omega
    let z : Fin L := ⟨R,hr⟩
    have hterm (i : Fin L) : (if i.val < R+1 then 1 else 0) =
        (if i.val < R then 1 else 0)+(if i=z then 1 else 0) := by
      by_cases hi : i=z
      · subst i
        simp [z]
      · have hn : i.val ≠ R := by intro h; exact hi (Fin.ext h)
        by_cases hl : i.val < R
        · simp [hl,hi,show i.val < R+1 by omega]
        · simp [hl,hi,show ¬ i.val < R+1 by omega]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib,ih (by omega)]
    simp

private theorem coordinatePairCount_all (L R : ℕ) (hR : L-1 ≤ R) :
    coordinatePairCount L R = L^2 := by
  have hdist (x y : Fin L) : Nat.dist x.val y.val ≤ R := by
    have hx := x.isLt
    have hy := y.isLt
    unfold Nat.dist
    omega
  simp only [coordinatePairCount,if_pos (hdist _ _),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  ring

private theorem coordinatePairCount_succ (L R : ℕ) (hR : R ≤ L) :
    coordinatePairCount (L+1) R = coordinatePairCount L R+2*R+1 := by
  have hrow : (∑ i : Fin L, if i.val+1 ≤ R then 1 else 0) = R := by
    have ht (i : Fin L) : (if i.val+1 ≤ R then 1 else 0) = (if i.val < R then 1 else 0) := by
      congr 1
    simp_rw [ht]
    exact fin_count_lt L R hR
  unfold coordinatePairCount
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,Nat.dist_zero_left,Nat.dist_zero_right,
    Nat.dist_succ_succ,Nat.zero_le,if_true]
  rw [Finset.sum_add_distrib]
  simp_rw [hrow]
  ring

private theorem coordinatePairCount_add (L R : ℕ) (hR : R ≤ L-1) :
    coordinatePairCount L R+R*(R+1) = L*(2*R+1) := by
  induction L with
  | zero =>
    have hr : R=0 := by omega
    subst R
    simp [coordinatePairCount]
  | succ L ih =>
    have hr : R ≤ L := by omega
    by_cases he : R=L
    · subst R
      rw [coordinatePairCount_all (L+1) L (by omega)]
      ring
    · have hp : R ≤ L-1 := by omega
      rw [coordinatePairCount_succ L R hr]
      have h := ih hp
      nlinarith

/-- Exact one-coordinate ordered-neighbor count, including diagonal pairs. -/
theorem coordinatePairCount_formula (L R : ℕ) (hR : R ≤ L-1) :
    coordinatePairCount L R=L*(2*R+1)-R*(R+1) :=
  Nat.eq_sub_of_add_eq (coordinatePairCount_add L R hR)

private def nearCoordinateEquiv (d L R : ℕ) :
    {p : LatticeSite d L × LatticeSite d L // latticeDist p.1 p.2 ≤ R} ≃
      (Fin d → {p : Fin L × Fin L // Nat.dist p.1.val p.2.val ≤ R}) where
  toFun p i := ⟨(p.1.1 i,p.1.2 i),
    (Finset.le_sup (f := fun j : Fin d => Nat.dist (p.1.1 j).val (p.1.2 j).val)
      (Finset.mem_univ i)).trans p.2⟩
  invFun f := ⟨((fun i => (f i).1.1),(fun i => (f i).1.2)),by
    exact Finset.sup_le (fun i _ => (f i).2)⟩
  left_inv p := by apply Subtype.ext; apply Prod.ext <;> rfl
  right_inv f := by funext i; apply Subtype.ext; rfl

private theorem coordinate_subtype_card (L R : ℕ) :
    Fintype.card {p : Fin L × Fin L // Nat.dist p.1.val p.2.val ≤ R} = coordinatePairCount L R := by
  simp only [Fintype.card_subtype,Finset.card_filter,Fintype.sum_prod_type,coordinatePairCount]

/-- Coordinate independence is an exact finite-type equivalence, rather
than an estimate by a surrounding cube or a thermodynamic approximation. -/
theorem orderedNearPairs_card_pow (d L R : ℕ) :
    (orderedNearPairs d L R).card=(coordinatePairCount L R)^d := by
  calc
    _ = Fintype.card {p : LatticeSite d L × LatticeSite d L // latticeDist p.1 p.2 ≤ R} :=
      (Fintype.card_subtype _).symm
    _ = Fintype.card (Fin d → {p : Fin L × Fin L // Nat.dist p.1.val p.2.val ≤ R}) :=
      Fintype.card_congr (nearCoordinateEquiv d L R)
    _ = _ := by simp only [Fintype.card_fun,Fintype.card_fin,coordinate_subtype_card]

/-- The actual source list chooses exactly one direction of each distinct
retained pair. Diagonal pairs account for precisely L^d additional choices. -/
theorem orderedNearPairs_card_pairSeq (d L R : ℕ) :
    (orderedNearPairs d L R).card=2*(pairSeq d L R).length+L^d := by
  let E := (pairSeq d L R).toFinset
  let S := E.image Prod.swap
  let D := Finset.univ.image (fun x : LatticeSite d L => (x,x))
  have hswap (p : LatticeSite d L × LatticeSite d L) : p ∈ S ↔ p.swap ∈ E := by
    constructor
    · intro h
      obtain ⟨q,hq,hqp⟩ := Finset.mem_image.mp h
      have hp := congrArg Prod.swap hqp
      simpa only [Prod.swap_swap] using hp ▸ hq
    · intro h
      exact Finset.mem_image.mpr ⟨p.swap,h,Prod.swap_swap p⟩
  have hdiag (x y : LatticeSite d L) : (x,y) ∈ D ↔ x=y := by
    constructor
    · intro h
      obtain ⟨z,_,hz⟩ := Finset.mem_image.mp h
      exact (congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz)
    · intro h
      subst y
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  have hcover : orderedNearPairs d L R=(E ∪ S) ∪ D := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [orderedNearPairs,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_union,hswap,hdiag,E,List.mem_toFinset,Prod.swap_prod_mk]
    constructor
    · intro hd
      by_cases hxy : x=y
      · exact Or.inr hxy
      · exact Or.inl (pairSeq_unordered_complete R x y hxy hd).1
    · rintro ((hxy | hyx) | hxy)
      · exact ((mem_pairSeq R x y).mp hxy).2
      · simpa only [latticeDist_comm] using ((mem_pairSeq R y x).mp hyx).2
      · subst y
        simp [latticeDist]
  have hES : Disjoint E S := by
    apply Finset.disjoint_left.mpr
    intro e he hs
    exact pairSeq_no_reverse R e.1 e.2 (List.mem_toFinset.mp he)
      (List.mem_toFinset.mp ((hswap e).mp hs))
  have hD : Disjoint (E ∪ S) D := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ hE hd
    have hxy := (hdiag x y).mp hd
    subst y
    rcases Finset.mem_union.mp hE with h | h
    · exact pairSeq_no_self d L R x (List.mem_toFinset.mp h)
    · exact pairSeq_no_self d L R x (List.mem_toFinset.mp ((hswap _).mp h))
  have hS : S.card=E.card := Finset.card_image_of_injective E (by
    intro x y h
    have h' := congrArg Prod.swap h
    simpa only [Prod.swap_swap] using h')
  have hE : E.card=(pairSeq d L R).length := List.toFinset_card_of_nodup (pairSeq_nodup d L R)
  have hDC : D.card=L^d := by
    rw [Finset.card_image_of_injective _ (by intro x y h; exact congrArg Prod.fst h)]
    simp only [Finset.card_univ,LatticeSite,Fintype.card_fun,Fintype.card_fin]
  rw [hcover,Finset.card_union_of_disjoint hD,Finset.card_union_of_disjoint hES,hS,hE,hDC]
  ring

/-- Exact pair count for the original offset-major source sequence. -/
theorem pairSeq_length_closed (d L R : ℕ) (hR : R ≤ L-1) :
    2*(pairSeq d L R).length=(L*(2*R+1)-R*(R+1))^d-L^d := by
  have h := orderedNearPairs_card_pairSeq d L R
  rw [orderedNearPairs_card_pow,coordinatePairCount_formula L R hR] at h
  exact Nat.eq_sub_of_add_eq h.symm

theorem pairSeq_length_zero_dim (L R : ℕ) : (pairSeq 0 L R).length=0 := by
  have h := orderedNearPairs_card_pairSeq 0 L R
  rw [orderedNearPairs_card_pow] at h
  simp only [pow_zero] at h
  omega

theorem pairSeq_length_zero_side (d R : ℕ) : (pairSeq d 0 R).length=0 := by
  rcases d with _ | d
  · exact pairSeq_length_zero_dim 0 R
  · rw [pairSeq_zero_side (d+1) R (by omega)]
    rfl

theorem pairSeq_length_zero_cutoff (d L : ℕ) : (pairSeq d L 0).length=0 := by
  rw [pairSeq_zero_cutoff]
  rfl

/-- The actual onsite-then-pair physical source has a division-free closed
Strang visit count, preserving all original list positions. -/
theorem actualLatticeSources_twice_length (d L R : ℕ) (hR : R ≤ L-1)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    2*(actualLatticeSources d L R A B).length=L^d+(L*(2*R+1)-R*(R+1))^d := by
  rw [actualLatticeSources_length]
  have h := orderedNearPairs_card_pairSeq d L R
  rw [orderedNearPairs_card_pow,coordinatePairCount_formula L R hR] at h
  omega

/-- Exact charged length of the genuine repeated Suzuki execution, including
r=0. No matrix norm or simulation-error hypothesis is needed for counting. -/
theorem actual_lattice_word_length_closed (d L R : ℕ) (hR : R ≤ L-1)
    (A : LatticeSite d L → Matrix (Fin 2) (Fin 2) ℂ)
    (B : (LatticeSite d L × LatticeSite d L) → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (k r : ℕ) (t : ℝ) :
    (recursiveSuzukiWord ((actualLatticeSources d L R A B).map Prod.snd) k t r).length =
      r*((L^d+(L*(2*R+1)-R*(R+1))^d)*5^k) := by
  have hstage := (recursive_suzuki_length_and_mass (LatticeSite d L → Fin 2)
    ((actualLatticeSources d L R A B).map Prod.snd) k).1
  simp only [List.length_map] at hstage
  simp only [recursiveSuzukiWord,List.length_flatten,List.map_replicate,List.length_map,
    List.sum_replicate,nsmul_eq_mul]
  rw [hstage,actualLatticeSources_twice_length d L R hR A B]
  norm_cast

#print axioms coordinatePairCount
#print axioms orderedNearPairs
#print axioms coordinatePairCount_formula
#print axioms orderedNearPairs_card_pow
#print axioms orderedNearPairs_card_pairSeq
#print axioms pairSeq_length_closed
#print axioms pairSeq_length_zero_dim
#print axioms pairSeq_length_zero_side
#print axioms pairSeq_length_zero_cutoff
#print axioms actualLatticeSources_twice_length
#print axioms actual_lattice_word_length_closed
end TrotterLongRangeResearch
