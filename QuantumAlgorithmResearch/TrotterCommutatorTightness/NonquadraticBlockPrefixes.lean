import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSuzukiBlocks
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Every actual original prefix consists of complete scaled Strang blocks
followed by one initial segment of the next original block. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open scoped Classical BigOperators

private theorem take_flatMap_uniform {α β : Type} (cs : List α) (f : α → List β)
    (L : ℕ) (hL : ∀ c ∈ cs, (f c).length = L)
    (i : Fin cs.length) (j : ℕ) (hj : j ≤ L) :
    (cs.flatMap f).take (i.val*L+j) =
      (cs.take i.val).flatMap f ++ (f (cs.get i)).take j := by
  induction cs with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using (List.take_append_of_le_length (l₁ := f c) (l₂ := cs.flatMap f)
        (i := j) (by rw [hL c (by simp)]; exact hj))
    · change (f c ++ cs.flatMap f).take ((i.val+1)*L+j) =
        (f c ++ (cs.take i.val).flatMap f) ++ (f (cs.get i)).take j
      have hc := hL c (by simp)
      have hlong : (f c).length ≤ (i.val+1)*L+j := by rw [hc]; nlinarith
      rw [List.take_append, List.take_of_length_le hlong, hc,
        show (i.val+1)*L+j-L=i.val*L+j by rw [Nat.add_mul, Nat.one_mul]; omega]
      rw [ih (fun x hx => hL x (by simp [hx])) i, List.append_assoc]

theorem taggedStages_take_block_boundary (N k : ℕ)
    (i : Fin (suzukiBlockScales k).length) (r : ℕ) (hr : r ≤ 2*(3*N-1)) :
    (taggedStages N k).take (i.val*(2*(3*N-1))+r) =
      ((suzukiBlockScales k).take i.val).flatMap
        (fun a => scaleTagged a (taggedStages N 0)) ++
      (scaleTagged ((suzukiBlockScales k).get i) (taggedStages N 0)).take r := by
  rw [taggedStages_eq_blocks]
  exact take_flatMap_uniform _ _ _ (fun a _ => scaleTagged_base_length N a) i r hr

/-- The index is an actual original stage position. Thus the empty register
needs no extra positivity hypothesis: it has no such position. -/
theorem originalPrefix_block_decomposition (N k : ℕ) (j : Fin (taggedStages N k).length) :
    ∃ i : Fin (suzukiBlockScales k).length, ∃ r : ℕ,
      r < 2*(3*N-1) ∧ j.val=i.val*(2*(3*N-1))+r ∧
      (taggedStages N k).take j.val =
        ((suzukiBlockScales k).take i.val).flatMap
          (fun a => scaleTagged a (taggedStages N 0)) ++
        (scaleTagged ((suzukiBlockScales k).get i) (taggedStages N 0)).take r := by
  let L := 2*(3*N-1)
  have hj : j.val < L*(suzukiBlockScales k).length := by
    simpa only [L, taggedStages_length, suzukiBlockScales_length] using j.isLt
  have hL : 0 < L := by
    by_contra h
    have hz : L=0 := by omega
    rw [hz, Nat.zero_mul] at hj
    omega
  have hi : j.val/L < (suzukiBlockScales k).length :=
    (Nat.div_lt_iff_lt_mul hL).mpr (by simpa only [Nat.mul_comm] using hj)
  let i : Fin (suzukiBlockScales k).length := ⟨j.val/L,hi⟩
  have hr : j.val%L < L := Nat.mod_lt _ hL
  have he : j.val=i.val*L+j.val%L := by
    dsimp only [i]
    simpa only [Nat.mul_comm] using (Nat.div_add_mod j.val L).symm
  refine ⟨i,j.val%L,hr,he,?_⟩
  exact (congrArg (fun n => (taggedStages N k).take n) he).trans
    (taggedStages_take_block_boundary N k i _ hr.le)

/-- The complete blocks and the final partial block use no more than the
original B=5^k blocks, even at the final original prefix position. -/
theorem originalPrefix_block_count (k : ℕ) (i : Fin (suzukiBlockScales k).length) :
    i.val+1 ≤ 5^k := by
  simpa only [suzukiBlockScales_length] using Nat.succ_le_of_lt i.isLt

#print axioms taggedStages_take_block_boundary
#print axioms originalPrefix_block_decomposition
#print axioms originalPrefix_block_count
end TrotterNonquadraticResearch
