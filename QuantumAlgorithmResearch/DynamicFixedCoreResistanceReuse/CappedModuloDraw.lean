module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.BoundedTicketLaw
import Mathlib.Logic.Equiv.Fin.Basic

/-!

# Tight bounded rejection from a fixed-width tape
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

variable {b : ℕ}

/-- Accept a maximal prefix tiled by the target range. Each accepted
word is decomposed into a tile and a residue, and only the residue is
returned. -/
def boundedModuloDraw (bound : ℕ) (tape : List (BitVec b)) :
    Option (Fin bound) × List (BitVec b) :=
  let (raw, reads) := boundedDraw ((2 ^ b / bound) * bound) tape
  (raw.map Fin.modNat, reads)

/-- For every positive target fitting the source word, at least half
the source words fall in complete copies of the target range. -/
theorem moduloCutoff_half (bound : ℕ) (hPos : 0 < bound) (hb : bound ≤ 2 ^ b) :
    2 ^ b ≤ 2 * ((2 ^ b / bound) * bound) := by
  have hFirst : 1 ≤ 2 ^ b / bound :=
    (Nat.le_div_iff_mul_le hPos).mpr (by simpa only [one_mul] using hb)
  have hRem := Nat.mod_lt (2 ^ b) hPos
  have hDecomp := Nat.mod_add_div (2 ^ b) bound
  have hBlock := Nat.mul_le_mul_right bound hFirst
  rw [one_mul] at hBlock
  rw [Nat.mul_comm bound (2 ^ b / bound)] at hDecomp
  omega

/-- The stopped modulo sampler has exactly uniform accepted residues.
A query consumes a prefix of its bounded tape. -/
theorem boundedModuloDraw_mean (bound : ℕ) (hPos : 0 < bound) (hb : bound ≤ 2 ^ b)
    (d : ℕ) (payoff : Option (Fin bound) → ℝ) :
    let cutoff := (2 ^ b / bound) * bound
    let reject : ℝ := ((2 ^ b - cutoff : ℕ) : ℝ) / (2 ^ b : ℝ)
    seedMean (fun s : Fin d → Fin (2 ^ b) =>
      payoff (boundedModuloDraw bound (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (s i))).1) =
      (1 - reject ^ d) * seedMean (fun i => payoff (some i)) + reject ^ d * payoff none := by
  let blocks := 2 ^ b / bound
  have hBlocks : 0 < blocks := Nat.div_pos hb hPos
  let : Nonempty (Fin blocks) := ⟨⟨0, hBlocks⟩⟩
  have hEq : seedMean (fun j : Fin (blocks * bound) => payoff (some j.modNat)) =
      seedMean (fun j : Fin bound => payoff (some j)) := by
    rw [← seedMean_equiv (finProdFinEquiv (m := blocks) (n := bound))]
    have hMod (j : Fin blocks × Fin bound) : (finProdFinEquiv j).modNat = j.2 :=
      congrArg Prod.snd (finProdFinEquiv.left_inv j)
    simp_rw [hMod]
    rw [seedMean_prod (fun (_ : Fin blocks) j => payoff (some j)), seedMean_const]
  have h := boundedDraw_mean (b := b) (blocks * bound) (Nat.mul_pos hBlocks hPos)
    (Nat.div_mul_le_self _ _) d (fun j => payoff (j.map Fin.modNat))
  simp only [Option.map_some, Option.map_none, hEq] at h
  exact h

/-- The hard cap on tape length incurs at most one bit of failure decay
per attempt. The accepted draw law holds for any event on the result. -/
theorem boundedModuloDraw_failure (bound : ℕ) (hPos : 0 < bound) (hb : bound ≤ 2 ^ b) (d : ℕ) :
    seedChance (fun s : Fin d → Fin (2 ^ b) =>
      (boundedModuloDraw bound (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (s i))).1 = none) ≤
        (1 / 2 : ℝ) ^ d := by
  classical
  let cutoff := (2 ^ b / bound) * bound
  have hCut : cutoff ≤ 2 ^ b := Nat.div_mul_le_self _ _
  have hLower : (2 : ℝ) ^ b ≤ 2 * (cutoff : ℝ) := by exact_mod_cast moduloCutoff_half (b := b) bound hPos hb
  have hFrac : (((2 ^ b - cutoff : ℕ) : ℝ) / (2 ^ b : ℝ)) ≤ 1 / 2 := by
    rw [Nat.cast_sub hCut, Nat.cast_pow, Nat.cast_ofNat]
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ b)).mpr
    linarith only [hLower]
  let f (t : Option (Fin bound)) : ℝ := @ite ℝ (t = none) (Classical.propDecidable _) 1 0
  change (seedMean fun s : Fin d → Fin (2 ^ b) =>
      f (boundedModuloDraw bound (List.ofFn fun i => (BitVec.equivFin (m := b)).symm (s i))).1) ≤ _
  rw [boundedModuloDraw_mean bound hPos hb d f]
  have : (Nonempty (Fin bound)) := ⟨⟨0, hPos⟩⟩
  simp only [f, Option.some_ne_none, ↓reduceIte, seedMean_const, mul_zero, zero_add, mul_one]
  exact pow_le_pow_left₀ (by positivity) hFrac d

theorem boundedModuloDraw_prefix (bound : ℕ) (tape : List (BitVec b)) :
    (boundedModuloDraw bound tape).2 <+: tape := by
  change (boundedDraw ((2 ^ b / bound) * bound) tape).2 <+: tape
  exact (boundedDraw_prefix _ _).1

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
