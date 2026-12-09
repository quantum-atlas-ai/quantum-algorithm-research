import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleDAGExecution
import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleSearchExecution
set_option backward.isDefEq.respectTransparency false
/-! Proof-only state of the thirteen persistent auxiliary producer ports. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer

def auxRegister (i : Fin 13) : Register := reg (138 + i.val)

theorem aux_register_val (i : Fin 13) : (auxRegister i).val = 138 + i.val := by
  change (138 + i.val) % 190 = 138 + i.val
  exact Nat.mod_eq_of_lt (by have hi := i.isLt; omega)

theorem aux_register_injective : Function.Injective auxRegister := by
  intro i j he
  apply Fin.ext
  have h := congrArg Fin.val he
  rw [aux_register_val, aux_register_val] at h
  omega

def auxTape (s : SchedulePayloads) (stage : ℕ) : Fin 13 → List Bool :=
  ![if 1 ≤ stage then (s.precisions 0).bits else [],
    if 3 ≤ stage then (s.precisions 1).bits else [],
    if 4 ≤ stage then (s.precisions 2).bits else [],
    if 6 ≤ stage then (s.precisions 3).bits else [],
    if 7 ≤ stage then (s.precisions 4).bits else [],
    if 8 ≤ stage then (s.precisions 5).bits else [],
    if 2 ≤ stage then s.bracket.low.toNat.bits else [],
    if 2 ≤ stage then s.bracket.high.toNat.bits else [],
    if 2 ≤ stage then bisectionScaleTape (s.precisions 0) else [],
    if 5 ≤ stage then signedEncoding ((s.precisions 1 : ℤ) + (s.precisions 1 : ℤ)) else [],
    if 5 ≤ stage then signedEncoding ((s.precisions 1 : ℤ) + (s.precisions 1 : ℤ) + 2) else [],
    if 5 ≤ stage then signedEncoding
      ((s.precisions 1 : ℤ) + (s.precisions 1 : ℤ) + 2 + (s.precisions 2 : ℤ)) else [],
    if 9 ≤ stage then signedEncoding (8 * (s.precisions 5 : ℤ)) else []]

def HasAux (f : TapeFrame) (s : SchedulePayloads) (stage : ℕ) : Prop :=
  ∀ i : Fin 13, f (auxRegister i) = auxTape s stage i

def BaseEqual (f g : TapeFrame) : Prop :=
  ∀ r : Register, (r.val < 32 ∨ 151 ≤ r.val ∧ r.val < 158) → f r = g r

theorem base_equal_refl (f : TapeFrame) : BaseEqual f f := fun _ _ => rfl

theorem base_equal_trans (f g h : TapeFrame) (hfg : BaseEqual f g) (hgh : BaseEqual g h) :
    BaseEqual f h := fun r hr => (hfg r hr).trans (hgh r hr)

theorem has_aux_of_outside_frame (f g : TapeFrame) (s : SchedulePayloads) (stage : ℕ)
    (hframe : ∀ r, OutsideFractions r → g r = f r) (hf : HasAux f s stage) :
    HasAux g s stage := by
  intro i
  rw [hframe (auxRegister i) (Or.inr (by rw [aux_register_val]; omega))]
  exact hf i

theorem base_equal_of_outside_frame (f g b : TapeFrame)
    (hframe : ∀ r, OutsideFractions r → g r = f r) (hf : BaseEqual f b) :
    BaseEqual g b := by
  intro r hr
  have ho : OutsideFractions r := by
    rcases hr with hr | hr
    · exact Or.inl hr
    · exact Or.inr (by omega)
  rw [hframe r ho]
  exact hf r hr

theorem has_aux_update (f : TapeFrame) (s : SchedulePayloads) (before after : ℕ)
    (port : Fin 13) (bits : List Bool) (hf : HasAux f s before)
    (ha : auxTape s after = Function.update (auxTape s before) port bits) :
    HasAux (Function.update f (auxRegister port) bits) s after := by
  intro i
  rw [ha]
  by_cases hi : i = port
  · subst i
    simp only [Function.update_self]
  · have hr : auxRegister i ≠ auxRegister port := fun h => hi (aux_register_injective h)
    rw [Function.update_of_ne hr, Function.update_of_ne hi]
    exact hf i

def precisionStage : Fin 6 → ℕ := ![0, 2, 3, 5, 6, 7]

def precisionAuxPort (j : Fin 6) : Fin 13 := ⟨j.val, by have hj := j.isLt; omega⟩

theorem has_aux_precision_update (f : TapeFrame) (s : SchedulePayloads) (j : Fin 6)
    (hf : HasAux f s (precisionStage j)) :
    HasAux (Function.update f (auxRegister (precisionAuxPort j)) (s.precisions j).bits)
      s (precisionStage j + 1) := by
  apply has_aux_update f s (precisionStage j) (precisionStage j + 1)
    (precisionAuxPort j) (s.precisions j).bits hf
  funext i
  fin_cases j <;> fin_cases i <;> simp [auxTape, precisionStage, precisionAuxPort]

theorem has_aux_bracket_output (f : TapeFrame) (s : SchedulePayloads) (N D : ℕ)
    (hf : HasAux f s 1)
    (hb : bracketRecord N D (s.precisions 0) = s.bracket) :
    HasAux (bracketOutputFrame f N D (s.precisions 0)) s 2 := by
  intro i
  have hi := hf i
  fin_cases i <;>
    simp_all [bracketOutputFrame, auxTape, auxRegister, reg]

theorem has_aux_phase_output (f : TapeFrame) (s : SchedulePayloads)
    (hf : HasAux f s 4) :
    HasAux (phasePrecisionOutput f (s.precisions 1) (s.precisions 2)) s 5 := by
  intro i
  have hi := hf i
  fin_cases i <;>
    simp_all [phasePrecisionOutput, auxTape, auxRegister, reg]

theorem has_aux_retry_output (f : TapeFrame) (s : SchedulePayloads)
    (hf : HasAux f s 8) :
    HasAux (retryFuelOutput f (s.precisions 5)) s 9 := by
  intro i
  have hi := hf i
  fin_cases i <;>
    simp_all [retryFuelOutput, auxTape, auxRegister, reg]

theorem base_equal_update (f g : TapeFrame) (r : Register) (bits : List Bool)
    (hf : BaseEqual f g) (hr : (138 ≤ r.val ∧ r.val < 151) ∨ 158 ≤ r.val) :
    BaseEqual (Function.update f r bits) g := by
  intro i hi
  have hne : i ≠ r := by
    intro he
    have hv := congrArg Fin.val he
    rcases hi with hi | hi <;> rcases hr with hr | hr <;> omega
  rw [Function.update_of_ne hne]
  exact hf i hi

theorem base_equal_aux_update (f g : TapeFrame) (i : Fin 13) (bits : List Bool)
    (hf : BaseEqual f g) : BaseEqual (Function.update f (auxRegister i) bits) g := by
  apply base_equal_update f g (auxRegister i) bits hf
  left
  rw [aux_register_val]
  have hi := i.isLt
  omega

theorem base_equal_bracket_output (f g : TapeFrame) (N D k : ℕ)
    (hf : BaseEqual f g) : BaseEqual (bracketOutputFrame f N D k) g := by
  dsimp only [bracketOutputFrame]
  repeat' first | exact hf | apply base_equal_update | decide

theorem base_equal_phase_output (f g : TapeFrame) (s h : ℕ)
    (hf : BaseEqual f g) : BaseEqual (phasePrecisionOutput f s h) g := by
  dsimp only [phasePrecisionOutput]
  repeat' first | exact hf | apply base_equal_update | decide

theorem base_equal_retry_output (f g : TapeFrame) (j : ℕ)
    (hf : BaseEqual f g) : BaseEqual (retryFuelOutput f j) g := by
  dsimp only [retryFuelOutput]
  repeat' first | exact hf | apply base_equal_update | decide

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
