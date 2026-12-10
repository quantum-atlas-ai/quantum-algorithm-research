import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicNativeRecipe
import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicNativeControl
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Syntactic control separation for the actual rational word -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedAngle

theorem nativeGate_legal_iff {N : ℕ} (g : NativeGate N) :
    finiteWordLegal N (nativeGateCode g) = true ↔ (nativeWires g).Nodup := by
  cases g <;> simp [nativeGateCode, nativeWires, finiteWordLegal, finiteCodeLegal,
    zCode, czCode, toffoliCode, Fin.val_inj]
  all_goals tauto

theorem nativeLower_legal_iff {N : ℕ} (word : List (NativeGate N)) :
    finiteWordLegal N (nativeLower word) = true ↔ ∀ g ∈ word, (nativeWires g).Nodup := by
  simp only [nativeLower, finiteWordLegal, List.all_flatMap, List.all_eq_true]
  exact forall₂_congr (fun g _ => by simpa [finiteWordLegal, List.all_eq_true] using nativeGate_legal_iff g)

def NativeWithin {N : ℕ} (L : List (Fin N)) (word : List (NativeGate N)) : Prop :=
  ∀ g ∈ word, (nativeWires g).Subset L

@[simp] theorem nativeWithin_nil {N : ℕ} (L : List (Fin N)) : NativeWithin L [] := by
  simp [NativeWithin]

@[simp] theorem nativeWithin_cons {N : ℕ} (L : List (Fin N)) (g : NativeGate N)
    (word : List (NativeGate N)) :
    NativeWithin L (g :: word) ↔ (nativeWires g).Subset L ∧ NativeWithin L word := by
  simp [NativeWithin]

@[simp] theorem nativeWithin_append {N : ℕ} (L : List (Fin N)) (u v : List (NativeGate N)) :
    NativeWithin L (u ++ v) ↔ NativeWithin L u ∧ NativeWithin L v := by
  simp [NativeWithin, List.mem_append, or_imp, forall_and]

@[simp] theorem nativeWithin_reverse {N : ℕ} (L : List (Fin N)) (u : List (NativeGate N)) :
    NativeWithin L u.reverse ↔ NativeWithin L u := by simp [NativeWithin]

private theorem mcx_within {N : ℕ} (L : List (Fin N)) (t : Fin N) (cs ws : List (Fin N))
    (ht : t ∈ L) (hc : cs.Subset L) (hw : ws.Subset L) : NativeWithin L (nativeMCX t cs ws) := by
  cases cs with
  | nil => simpa [nativeMCX, NativeWithin, nativeWires, List.Subset] using ht
  | cons a rest =>
    cases rest with
    | nil => simpa [nativeMCX, NativeWithin, nativeWires, List.Subset] using And.intro (hc (by simp : a ∈ [a])) ht
    | cons b rest =>
      cases rest with
      | nil =>
        simp [nativeMCX, NativeWithin, nativeWires, List.Subset, hc (by simp : a ∈ [a,b]),
          hc (by simp : b ∈ [a,b]), ht]
      | cons c cs =>
        cases ws with
        | nil => simp [nativeMCX]
        | cons w ws =>
          have hr := mcx_within L t (w :: c :: cs) ws ht
            (by intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hx
                ; exact hw (by simp)
                ; exact hc (by simp [hx]))
            (by intro x hx; exact hw (by simp [hx]))
          have hatom : NativeWithin L [.ccx a b w] := by
            simp [NativeWithin, nativeWires, List.Subset,
              hc (by simp : a ∈ a :: b :: c :: cs), hc (by simp : b ∈ a :: b :: c :: cs),
              hw (by simp : w ∈ w :: ws)]
          simpa only [nativeMCX, nativeWithin_append] using And.intro (And.intro hatom hr) hatom
termination_by cs.length

private theorem negative_within {N : ℕ} (L : List (Fin N)) (xs : List (Fin N))
    (hx : xs.Subset L) : NativeWithin L (nativeNegative xs) := by
  intro g hg
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
  simpa [nativeWires, List.Subset] using hx hw

private theorem masked_within {N : ℕ} (L : List (Fin N)) (t : Fin N)
    (cs neg ws : List (Fin N)) (ht : t ∈ L) (hc : cs.Subset L)
    (hn : neg.Subset L) (hw : ws.Subset L) : NativeWithin L (nativeMasked t cs neg ws) := by
  simp only [nativeMasked, nativeWithin_append]
  exact ⟨⟨negative_within L neg hn, mcx_within L t cs ws ht hc hw⟩,
    negative_within L neg.reverse (by simpa [List.Subset] using hn)⟩

private theorem prefix_within {q N : ℕ} (L : List (Fin N)) (label : Fin q → Fin N)
    (flag : Fin N) (ws : List (Fin N)) (n : ℕ) (is : List (Fin q))
    (hl : ∀ i, label i ∈ L) (hf : flag ∈ L) (hw : ws.Subset L) :
    NativeWithin L (nativePrefix label flag ws n is) := by
  have hterm (i : Fin q) : NativeWithin L
      (nativeMasked flag (termControls label i) (termNegative label n i) ws) := by
    apply masked_within L flag _ _ ws hf _ _ hw
    · intro w h; obtain ⟨j, _, rfl⟩ := List.mem_map.mp h; exact hl j
    · intro w h; obtain ⟨j, _, rfl⟩ := List.mem_map.mp h; exact hl j
  induction is with
  | nil => simp [nativePrefix]
  | cons i is ih => cases h : n.testBit i.val <;> simp [nativePrefix, h, hterm, ih]

private theorem comparator_within {q N : ℕ} (L : List (Fin N)) (label : Fin q → Fin N)
    (flag : Fin N) (ws : List (Fin N)) (n : ℕ)
    (hl : ∀ i, label i ∈ L) (hf : flag ∈ L) (hw : ws.Subset L) :
    NativeWithin L (nativeComparator label flag ws n) := by
  unfold nativeComparator
  split
  · simpa [NativeWithin, nativeWires, List.Subset] using hf
  · exact prefix_within L label flag ws n _ hl hf hw

private theorem phase_within {N : ℕ} (L : List (Fin N)) (flag target : Fin N) (kind : Fin 4)
    (hf : flag ∈ L) (ht : target ∈ L) : NativeWithin L (nativePhase flag target kind) := by
  fin_cases kind <;> simp [nativePhase, NativeWithin, nativeWires, List.Subset, hf, ht]

private theorem interval_within {q N : ℕ} (L : List (Fin N)) (label : Fin q → Fin N)
    (flag target : Fin N) (ws : List (Fin N)) (lo hi : ℕ) (kind : Fin 4)
    (hl : ∀ i, label i ∈ L) (hf : flag ∈ L) (ht : target ∈ L) (hw : ws.Subset L) :
    NativeWithin L (nativeInterval label flag target ws lo hi kind) := by
  unfold nativeInterval
  split <;> simp [comparator_within L label flag ws _ hl hf hw, phase_within L flag target kind hf ht]

private theorem block_within {q N : ℕ} (L : List (Fin N)) (label : Fin q → Fin N)
    (flag target : Fin N) (ws : List (Fin N)) (e₀ e₁ e₂ : ℕ)
    (hl : ∀ i, label i ∈ L) (hf : flag ∈ L) (ht : target ∈ L) (hw : ws.Subset L) :
    NativeWithin L (nativeBlock label flag target ws e₀ e₁ e₂) := by
  have hfair : NativeWithin L (nativeFair label) := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    simpa [nativeWires, List.Subset] using hl i
  simp [nativeBlock, nativeSelect, hfair, interval_within L label flag target ws _ _ _ hl hf ht hw]

theorem nativeRationalRotation_within {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (flag target : Fin N) (ws : List (Fin N)) :
    NativeWithin (target :: flag :: ((List.finRange q).map label ++ ws))
      (nativeRationalRotation p negativeC negativeS label flag target ws) := by
  let L := target :: flag :: ((List.finRange q).map label ++ ws)
  have hl (i : Fin q) : label i ∈ L := by simp [L]
  have hf : flag ∈ L := by simp [L]
  have ht : target ∈ L := by simp [L]
  have hw : ws.Subset L := by intro w h; simp [L, h]
  have hminus : NativeWithin L (nativeMinus target) := by simp [nativeMinus, nativeWires, List.Subset, ht]
  have hrefl : NativeWithin L (nativeReflection label flag ws) := by
    have htest := masked_within L flag ((List.finRange q).map label)
      ((List.finRange q).map label) ws hf (by simpa [List.Subset] using hl) (by simpa [List.Subset] using hl) hw
    simp only [nativeReflection, nativeWithin_append, nativeWithin_reverse]
    exact ⟨⟨htest, by simp [nativeWires, List.Subset, hf]⟩, htest⟩
  change NativeWithin L _
  unfold nativeRationalRotation
  split_ifs <;> simp [hminus, nativeWires, List.Subset, ht,
    block_within L label flag target ws _ _ _ hl hf ht hw, hrefl]

/-- Layout and the existing literal legality proof discharge every native
separation check, including controls that temporarily hold comparison work. -/
theorem nativeRationalRotation_admissible {q N : ℕ} (p : ℚ) (negativeC negativeS : Bool)
    (label : Fin q → Fin N) (c extra flag target : Fin N) (ws : List (Fin N))
    (hd : (c :: extra :: target :: flag :: ((List.finRange q).map label ++ ws)).Nodup)
    (hw : q - 1 ≤ ws.length) :
    NativeAdmissible c extra (nativeRationalRotation p negativeC negativeS label flag target ws) := by
  have hlower : finiteWordLegal N
      (nativeLower (nativeRationalRotation p negativeC negativeS label flag target ws)) = true := by
    rw [nativeRationalRotation_lower]
    exact rationalRotationCode_legal p negativeC negativeS label flag target ws hd.of_cons.of_cons hw
  have hlegal := (nativeLower_legal_iff _).mp hlower
  have hwithin := nativeRationalRotation_within p negativeC negativeS label flag target ws
  intro g hg
  have hsub := hwithin g hg
  apply List.nodup_cons.mpr
  constructor
  · intro h
    rcases List.mem_cons.mp h with h | h
    · exact (List.nodup_cons.mp hd).1 (by simp [h])
    · exact (List.nodup_cons.mp hd).1 (by simp [hsub h])
  · apply List.nodup_cons.mpr
    exact ⟨fun h => (List.nodup_cons.mp hd.of_cons).1 (hsub h), hlegal g hg⟩

/-- Wire support of the actual masked test, independent of clean-input
semantics. This reuses the native recursion already used by the compiler. -/
theorem nativeMasked_within {N : ℕ} (L : List (Fin N)) (t : Fin N)
    (cs neg ws : List (Fin N)) (ht : t ∈ L) (hc : cs.Subset L)
    (hn : neg.Subset L) (hw : ws.Subset L) : NativeWithin L (nativeMasked t cs neg ws) :=
  masked_within L t cs neg ws ht hc hn hw

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
