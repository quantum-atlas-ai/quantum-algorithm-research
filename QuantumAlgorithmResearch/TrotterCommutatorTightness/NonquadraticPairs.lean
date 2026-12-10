import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticLabels
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Potentially nonzero ordered source pairs. Witnesses count source
positions, even when parameters make their evaluated matrices equal. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterConnectedIsingResearch (edgeLeft edgeRight)
open scoped Classical BigOperators Matrix.Norms.L2Operator

def potentialPair {N : ℕ} : SourceLabel N → SourceLabel N → Prop
  | .inl (j,b), .inl (k,c) => j=k ∧ b≠c
  | .inl (j,_), .inr e => j=edgeLeft e ∨ j=edgeRight e
  | .inr e, .inl (j,_) => j=edgeLeft e ∨ j=edgeRight e
  | .inr _, .inr _ => False

def potentialPairs (N : ℕ) : Finset (SourceLabel N × SourceLabel N) :=
  Finset.univ.filter (fun z => potentialPair z.1 z.2)

private abbrev PairWitness (N : ℕ) :=
  (Fin N × Bool) ⊕ (Fin (N-1) × Bool × Bool × Bool)

private def pairFromWitness {N : ℕ} : PairWitness N → SourceLabel N × SourceLabel N
  | .inl (j,b) => (.inl (j,b), .inl (j,!b))
  | .inr (e,side,b,direction) =>
    let j := if side then edgeRight e else edgeLeft e
    let x : SourceLabel N := .inl (j,b)
    let y : SourceLabel N := .inr e
    if direction then (y,x) else (x,y)

private theorem potentialPair_has_witness {N : ℕ} (s t : SourceLabel N)
    (h : potentialPair s t) : ∃ w : PairWitness N, pairFromWitness w = (s,t) := by
  rcases s with ⟨j,b⟩ | e <;> rcases t with ⟨k,c⟩ | f
  · change j=k ∧ b≠c at h
    rcases h with ⟨rfl,hbc⟩
    have hb : (!b)=c := by cases b <;> cases c <;> simp_all
    exact ⟨.inl (j,b), by simp only [pairFromWitness,hb]⟩
  · change j=edgeLeft f ∨ j=edgeRight f at h
    rcases h with rfl | rfl
    · exact ⟨.inr (f,false,b,false),rfl⟩
    · exact ⟨.inr (f,true,b,false),rfl⟩
  · change k=edgeLeft e ∨ k=edgeRight e at h
    rcases h with rfl | rfl
    · exact ⟨.inr (e,false,c,true),rfl⟩
    · exact ⟨.inr (e,true,c,true),rfl⟩
  · exact False.elim h

/-- At most two ordered onsite A/B pairs per site and eight ordered
endpoint/type/direction pairs per open-chain bond. -/
theorem potentialPairs_card_le (N : ℕ) :
    (potentialPairs N).card ≤ 2*N + 8*(N-1) := by
  have hs : potentialPairs N ⊆
      (Finset.univ : Finset (PairWitness N)).image pairFromWitness := by
    intro z hz
    obtain ⟨w,hw⟩ := potentialPair_has_witness z.1 z.2 (Finset.mem_filter.mp hz).2
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,hw⟩
  calc
    _ ≤ ((Finset.univ : Finset (PairWitness N)).image pairFromWitness).card :=
      Finset.card_le_card hs
    _ ≤ (Finset.univ : Finset (PairWitness N)).card := Finset.card_image_le
    _ = _ := by
      simp only [Finset.card_univ, PairWitness, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]
      ring

theorem potentialPairs_card_linear (N : ℕ) : (potentialPairs N).card ≤ 10*N := by
  have h := potentialPairs_card_le N
  omega

theorem tagged_weighted_sum {N : ℕ} (xs : List (TaggedStage N))
    (f : SourceLabel N → ℝ) :
    (xs.map (fun z => |z.1| * f z.2)).sum =
      ∑ l : SourceLabel N, originMass xs l * f l := by
  induction xs with
  | nil => simp [originMass]
  | cons z xs ih =>
    have hc (l : SourceLabel N) :
        originMass (z::xs) l = (if z.2=l then |z.1| else 0) + originMass xs l := by
      simp [originMass]
    simp only [List.map_cons, List.sum_cons, hc, add_mul, Finset.sum_add_distrib]
    rw [← ih]
    have hz : (∑ l : SourceLabel N, (if z.2=l then |z.1| else 0) * f l) =
        |z.1| * f z.2 := by simp
    rw [hz]

def potentialPairWeight {N : ℕ} (xs : List (TaggedStage N)) : ℝ :=
  (xs.map (fun a => |a.1| *
    (xs.map (fun b => |b.1| * (if potentialPair a.2 b.2 then 1 else 0))).sum)).sum

/-- Reindex only by original labels, never by equal evaluated matrices.
The list sums on the left keep every repeated stage occurrence. -/
theorem potentialPairWeight_eq_card {N : ℕ} (xs : List (TaggedStage N))
    (r : ℝ) (hr : ∀ l, originMass xs l = r) :
    potentialPairWeight xs = ((potentialPairs N).card : ℝ) * r^2 := by
  unfold potentialPairWeight
  rw [tagged_weighted_sum xs (fun s =>
    (xs.map (fun b => |b.1| * (if potentialPair s b.2 then 1 else 0))).sum)]
  have hi (s : SourceLabel N) :
      (xs.map (fun b => |b.1| * (if potentialPair s b.2 then (1 : ℝ) else 0))).sum =
        ∑ t : SourceLabel N, originMass xs t * (if potentialPair s t then 1 else 0) :=
    tagged_weighted_sum xs (fun t => if potentialPair s t then 1 else 0)
  simp_rw [hi,hr,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [← Fintype.sum_prod_type (fun z : SourceLabel N × SourceLabel N =>
    if potentialPair z.1 z.2 then r*r else 0)]
  change (∑ z : SourceLabel N × SourceLabel N,
    if potentialPair z.1 z.2 then r*r else 0) = _
  rw [← Finset.sum_filter]
  change (∑ _z ∈ potentialPairs N, r*r) = _
  simp only [Finset.sum_const,nsmul_eq_mul,pow_two]

/-- The original recursive word retains every signed occurrence. -/
theorem potentialPairWeight_taggedStages_eq (N k : ℕ) :
    potentialPairWeight (taggedStages N k) =
      ((potentialPairs N).card : ℝ) * rho k^2 :=
  potentialPairWeight_eq_card _ _ (originMass_taggedStages N k)

theorem potentialPairWeight_taggedStages_le (N k : ℕ) :
    potentialPairWeight (taggedStages N k) ≤
      ((2*N + 8*(N-1) : ℕ) : ℝ) * rho k^2 := by
  rw [potentialPairWeight_taggedStages_eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast potentialPairs_card_le N)
    (sq_nonneg _)

theorem potentialPairWeight_taggedStages_linear (N k : ℕ) :
    potentialPairWeight (taggedStages N k) ≤
      10*(N : ℝ)*(7/3 : ℝ)^(2*k) := by
  rw [potentialPairWeight_taggedStages_eq]
  have hc : ((potentialPairs N).card : ℝ) ≤ 10*(N : ℝ) := by
    exact_mod_cast potentialPairs_card_linear N
  have hp : rho k^2 ≤ (7/3 : ℝ)^(2*k) := by
    calc
      _ ≤ ((7/3 : ℝ)^k)^2 := pow_le_pow_left₀ (rho_nonneg k) (rho_le k) 2
      _ = _ := by rw [← pow_mul, Nat.mul_comm k 2]
  exact mul_le_mul hc hp (sq_nonneg _) (by positivity)

#print axioms potentialPairs_card_le
#print axioms potentialPairs_card_linear
#print axioms tagged_weighted_sum
#print axioms potentialPairWeight_eq_card
#print axioms potentialPairWeight_taggedStages_eq
#print axioms potentialPairWeight_taggedStages_le
#print axioms potentialPairWeight_taggedStages_linear
end TrotterNonquadraticResearch
