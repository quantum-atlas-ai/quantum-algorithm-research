import QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducerLayout
set_option backward.isDefEq.respectTransparency false
/-! Original-input initialization by the actual copy and literal-bit macros. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
noncomputable section
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
open BitStackMacro

def loadConstantsFrame (f : TapeFrame) : TapeFrame :=
  let f1 := Function.update f (reg 151) (signedEncoding 0)
  let f2 := Function.update f1 (reg 152) (signedEncoding 1)
  let f3 := Function.update f2 (reg 153) (signedEncoding 2)
  let f4 := Function.update f3 (reg 154) (signedEncoding 4)
  let f5 := Function.update f4 (reg 155) (signedEncoding 8)
  let f6 := Function.update f5 (reg 156) (signedEncoding 16)
  let f7 := Function.update f6 (reg 157) (signedEncoding 1024)
  f7

theorem load_constants_executes (f : TapeFrame)
    (hf : ∀ i : Fin 7, f (reg (151+i.val)) = []) :
    Executes loadConstants f (loadConstantsFrame f) 74 := by
  let f1 := Function.update f (reg 151) (signedEncoding 0)
  have he1 := const_signed_executes f (reg 151) 0 (hf (0 : Fin 7))
  let f2 := Function.update f1 (reg 152) (signedEncoding 1)
  have he2 := const_signed_executes f1 (reg 152) 1 (by simpa [f1,reg] using hf (1 : Fin 7))
  let f3 := Function.update f2 (reg 153) (signedEncoding 2)
  have he3 := const_signed_executes f2 (reg 153) 2 (by simpa [f2,f1,reg] using hf (2 : Fin 7))
  let f4 := Function.update f3 (reg 154) (signedEncoding 4)
  have he4 := const_signed_executes f3 (reg 154) 4 (by simpa [f3,f2,f1,reg] using hf (3 : Fin 7))
  let f5 := Function.update f4 (reg 155) (signedEncoding 8)
  have he5 := const_signed_executes f4 (reg 155) 8 (by simpa [f4,f3,f2,f1,reg] using hf (4 : Fin 7))
  let f6 := Function.update f5 (reg 156) (signedEncoding 16)
  have he6 := const_signed_executes f5 (reg 156) 16 (by simpa [f5,f4,f3,f2,f1,reg] using hf (5 : Fin 7))
  let f7 := Function.update f6 (reg 157) (signedEncoding 1024)
  have he7 := const_signed_executes f6 (reg 157) 1024 (by simpa [f6,f5,f4,f3,f2,f1,reg] using hf (6 : Fin 7))
  have he := (Executes.seq he1 (Executes.seq he2 (Executes.seq he3 (Executes.seq he4 (Executes.seq he5 (Executes.seq he6 (Executes.seq he7 (Executes.skip f7))))))))
  exact he

theorem loaded_constants_off (f : TapeFrame) (r : Register)
    (hr : r.val < 151 ∨ 158 ≤ r.val) : loadConstantsFrame f r = f r := by
  have hn (i : Fin 7) : r ≠ reg (151+i.val) := by
    intro h
    have hv := congrArg Fin.val h
    rw [register_val _ (by have hi := i.isLt; omega)] at hv
    rcases hr with hr | hr <;> omega
  simp only [loadConstantsFrame,
    Function.update_of_ne (show r ≠ reg 157 from hn (6 : Fin 7)),
    Function.update_of_ne (show r ≠ reg 156 from hn (5 : Fin 7)),
    Function.update_of_ne (show r ≠ reg 155 from hn (4 : Fin 7)),
    Function.update_of_ne (show r ≠ reg 154 from hn (3 : Fin 7)),
    Function.update_of_ne (show r ≠ reg 153 from hn (2 : Fin 7)),
    Function.update_of_ne (show r ≠ reg 152 from hn (1 : Fin 7)),
    Function.update_of_ne (show r ≠ reg 151 from hn (0 : Fin 7))]

def loadedInputFrame (A Ω T E Z : BinaryRationalInput) : TapeFrame :=
  loadConstantsFrame (parsedInputFrame A Ω T E Z)

theorem load_input_constants_executes (A Ω T E Z : BinaryRationalInput) :
    Executes loadConstants (parsedInputFrame A Ω T E Z) (loadedInputFrame A Ω T E Z) 74 := by
  apply load_constants_executes
  intro i
  exact parsed_input_outside A Ω T E Z _ (Or.inr (by
    rw [register_val _ (by have hi := i.isLt; omega)]
    omega))

def initFractionsFrame (f : TapeFrame) : TapeFrame :=
  let f1 := copyPairFrame f (reg 22) (reg 23) (reg 32) (reg 33) true
  let f2 := copyPairFrame f1 (reg 24) (reg 25) (reg 34) (reg 35) true
  let f3 := copyPairFrame f2 (reg 26) (reg 27) (reg 36) (reg 37) true
  let f4 := copyPairFrame f3 (reg 28) (reg 29) (reg 38) (reg 39) true
  let f5 := copyPairFrame f4 (reg 30) (reg 31) (reg 40) (reg 41) true
  let f6 := copyPairFrame f5 (reg 152) (reg 152) (reg 42) (reg 43) false
  let f7 := copyPairFrame f6 (reg 156) (reg 152) (reg 44) (reg 45) false
  let f8 := copyPairFrame f7 (reg 153) (reg 152) (reg 46) (reg 47) false
  let f9 := copyPairFrame f8 (reg 157) (reg 152) (reg 48) (reg 49) false
  let f10 := copyPairFrame f9 (reg 154) (reg 152) (reg 50) (reg 51) false
  f10

def initFractionsCost (f : TapeFrame) : ℕ :=
  let f1 := copyPairFrame f (reg 22) (reg 23) (reg 32) (reg 33) true
  let f2 := copyPairFrame f1 (reg 24) (reg 25) (reg 34) (reg 35) true
  let f3 := copyPairFrame f2 (reg 26) (reg 27) (reg 36) (reg 37) true
  let f4 := copyPairFrame f3 (reg 28) (reg 29) (reg 38) (reg 39) true
  let f5 := copyPairFrame f4 (reg 30) (reg 31) (reg 40) (reg 41) true
  let f6 := copyPairFrame f5 (reg 152) (reg 152) (reg 42) (reg 43) false
  let f7 := copyPairFrame f6 (reg 156) (reg 152) (reg 44) (reg 45) false
  let f8 := copyPairFrame f7 (reg 153) (reg 152) (reg 46) (reg 47) false
  let f9 := copyPairFrame f8 (reg 157) (reg 152) (reg 48) (reg 49) false
  copyPairCost f (reg 22) (reg 23) true + (copyPairCost f1 (reg 24) (reg 25) true + (copyPairCost f2 (reg 26) (reg 27) true + (copyPairCost f3 (reg 28) (reg 29) true + (copyPairCost f4 (reg 30) (reg 31) true + (copyPairCost f5 (reg 152) (reg 152) false + (copyPairCost f6 (reg 156) (reg 152) false + (copyPairCost f7 (reg 153) (reg 152) false + (copyPairCost f8 (reg 157) (reg 152) false + (copyPairCost f9 (reg 154) (reg 152) false + (1))))))))))

theorem init_fractions_executes (f : TapeFrame)
    (hf : f (reg 188) = []) (hd : ∀ i : Fin 20, f (reg (32+i.val)) = []) :
    Executes initFractions f (initFractionsFrame f) (initFractionsCost f) := by
  let f1 := copyPairFrame f (reg 22) (reg 23) (reg 32) (reg 33) true
  have he1 := copy_pair_executes f (reg 22) (reg 23) (reg 32) (reg 33) true
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [reg] using hd (0 : Fin 20)) (by simpa [reg] using hd (1 : Fin 20)) (by simpa [reg] using hf)
  let f2 := copyPairFrame f1 (reg 24) (reg 25) (reg 34) (reg 35) true
  have he2 := copy_pair_executes f1 (reg 24) (reg 25) (reg 34) (reg 35) true
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f1,copyPairFrame,reg] using hd (2 : Fin 20)) (by simpa [f1,copyPairFrame,reg] using hd (3 : Fin 20)) (by simpa [f1,copyPairFrame,reg] using hf)
  let f3 := copyPairFrame f2 (reg 26) (reg 27) (reg 36) (reg 37) true
  have he3 := copy_pair_executes f2 (reg 26) (reg 27) (reg 36) (reg 37) true
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f2,f1,copyPairFrame,reg] using hd (4 : Fin 20)) (by simpa [f2,f1,copyPairFrame,reg] using hd (5 : Fin 20)) (by simpa [f2,f1,copyPairFrame,reg] using hf)
  let f4 := copyPairFrame f3 (reg 28) (reg 29) (reg 38) (reg 39) true
  have he4 := copy_pair_executes f3 (reg 28) (reg 29) (reg 38) (reg 39) true
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f3,f2,f1,copyPairFrame,reg] using hd (6 : Fin 20)) (by simpa [f3,f2,f1,copyPairFrame,reg] using hd (7 : Fin 20)) (by simpa [f3,f2,f1,copyPairFrame,reg] using hf)
  let f5 := copyPairFrame f4 (reg 30) (reg 31) (reg 40) (reg 41) true
  have he5 := copy_pair_executes f4 (reg 30) (reg 31) (reg 40) (reg 41) true
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f4,f3,f2,f1,copyPairFrame,reg] using hd (8 : Fin 20)) (by simpa [f4,f3,f2,f1,copyPairFrame,reg] using hd (9 : Fin 20)) (by simpa [f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f6 := copyPairFrame f5 (reg 152) (reg 152) (reg 42) (reg 43) false
  have he6 := copy_pair_executes f5 (reg 152) (reg 152) (reg 42) (reg 43) false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (10 : Fin 20)) (by simpa [f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (11 : Fin 20)) (by simpa [f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f7 := copyPairFrame f6 (reg 156) (reg 152) (reg 44) (reg 45) false
  have he7 := copy_pair_executes f6 (reg 156) (reg 152) (reg 44) (reg 45) false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (12 : Fin 20)) (by simpa [f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (13 : Fin 20)) (by simpa [f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f8 := copyPairFrame f7 (reg 153) (reg 152) (reg 46) (reg 47) false
  have he8 := copy_pair_executes f7 (reg 153) (reg 152) (reg 46) (reg 47) false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (14 : Fin 20)) (by simpa [f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (15 : Fin 20)) (by simpa [f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f9 := copyPairFrame f8 (reg 157) (reg 152) (reg 48) (reg 49) false
  have he9 := copy_pair_executes f8 (reg 157) (reg 152) (reg 48) (reg 49) false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (16 : Fin 20)) (by simpa [f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (17 : Fin 20)) (by simpa [f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  let f10 := copyPairFrame f9 (reg 154) (reg 152) (reg 50) (reg 51) false
  have he10 := copy_pair_executes f9 (reg 154) (reg 152) (reg 50) (reg 51) false
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simpa [f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (18 : Fin 20)) (by simpa [f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hd (19 : Fin 20)) (by simpa [f9,f8,f7,f6,f5,f4,f3,f2,f1,copyPairFrame,reg] using hf)
  exact (Executes.seq he1 (Executes.seq he2 (Executes.seq he3 (Executes.seq he4 (Executes.seq he5 (Executes.seq he6 (Executes.seq he7 (Executes.seq he8 (Executes.seq he9 (Executes.seq he10 (Executes.skip f10)))))))))))

def initFrame (A Ω T E Z : BinaryRationalInput) : TapeFrame :=
  initFractionsFrame (loadedInputFrame A Ω T E Z)

theorem init_input_fractions_executes (A Ω T E Z : BinaryRationalInput) :
    Executes initFractions (loadedInputFrame A Ω T E Z) (initFrame A Ω T E Z)
      (initFractionsCost (loadedInputFrame A Ω T E Z)) := by
  apply init_fractions_executes
  · rw [loadedInputFrame,loaded_constants_off _ _ (Or.inr (by decide))]
    exact parsed_input_outside A Ω T E Z _ (Or.inr (by decide))
  · intro i
    rw [loadedInputFrame,loaded_constants_off _ _ (Or.inl (by
      rw [register_val _ (by have hi := i.isLt; omega)]
      omega))]
    exact parsed_input_outside A Ω T E Z _ (Or.inr (by
      rw [register_val _ (by have hi := i.isLt; omega)]
      omega))

theorem loaded_constants_at (f : TapeFrame) (i : Fin 7) :
    loadConstantsFrame f (reg (151+i.val)) =
      signedEncoding (![0,1,2,4,8,16,1024] i) := by
  fin_cases i <;> rfl

theorem loaded_input_at (A Ω T E Z : BinaryRationalInput) (i : Fin 10) :
    loadedInputFrame A Ω T E Z (reg (22+i.val)) =
      rawScheduleStructuralInputs A Ω T E Z i := by
  rw [loadedInputFrame,loaded_constants_off _ _ (Or.inl (by
    rw [register_val _ (by have hi := i.isLt; omega)]
    omega))]
  exact parsed_input_at A Ω T E Z i

theorem init_fractions_at (f : TapeFrame) (i : Fin 20) :
    initFractionsFrame f (reg (32+i.val)) =
      ![f (reg 22),false::f (reg 23),f (reg 24),false::f (reg 25),
        f (reg 26),false::f (reg 27),f (reg 28),false::f (reg 29),
        f (reg 30),false::f (reg 31),f (reg 152),f (reg 152),
        f (reg 156),f (reg 152),f (reg 153),f (reg 152),
        f (reg 157),f (reg 152),f (reg 154),f (reg 152)] i := by
  fin_cases i <;> rfl

theorem init_fractions_off (f : TapeFrame) (r : Register)
    (hr : r.val < 32 ∨ 52 ≤ r.val) : initFractionsFrame f r = f r := by
  have hn (i : Fin 20) : r ≠ reg (32+i.val) := by
    intro h
    have hv := congrArg Fin.val h
    rw [register_val _ (by have hi := i.isLt; omega)] at hv
    rcases hr with hr | hr <;> omega
  simp only [initFractionsFrame,copyPairFrame,
    Function.update_of_ne (show r ≠ reg 51 from hn (19 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 50 from hn (18 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 49 from hn (17 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 48 from hn (16 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 47 from hn (15 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 46 from hn (14 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 45 from hn (13 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 44 from hn (12 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 43 from hn (11 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 42 from hn (10 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 41 from hn (9 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 40 from hn (8 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 39 from hn (7 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 38 from hn (6 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 37 from hn (5 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 36 from hn (4 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 35 from hn (3 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 34 from hn (2 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 33 from hn (1 : Fin 20)),
    Function.update_of_ne (show r ≠ reg 32 from hn (0 : Fin 20))]

theorem init_frame_original (A Ω T E Z : BinaryRationalInput) (i : Fin 10) :
    initFrame A Ω T E Z (reg (22+i.val)) =
      rawScheduleStructuralInputs A Ω T E Z i := by
  rw [initFrame,init_fractions_off _ _ (Or.inl (by
    rw [register_val _ (by have hi := i.isLt; omega)]
    omega))]
  exact loaded_input_at A Ω T E Z i

theorem init_frame_empty (A Ω T E Z : BinaryRationalInput) (r : Register)
    (hr : r.val < 22 ∨ (52 ≤ r.val ∧ r.val < 151) ∨ 158 ≤ r.val) :
    initFrame A Ω T E Z r = [] := by
  rw [initFrame,init_fractions_off _ _ (by omega),loadedInputFrame,
    loaded_constants_off _ _ (by omega)]
  exact parsed_input_outside A Ω T E Z r (by omega)

theorem init_frame_first_twenty (A Ω T E Z : BinaryRationalInput) (i : Fin 20) :
    initFrame A Ω T E Z (reg (32+i.val)) =
      ![rawScheduleStructuralInputs A Ω T E Z 0,
        false::rawScheduleStructuralInputs A Ω T E Z 1,
        rawScheduleStructuralInputs A Ω T E Z 2,
        false::rawScheduleStructuralInputs A Ω T E Z 3,
        rawScheduleStructuralInputs A Ω T E Z 4,
        false::rawScheduleStructuralInputs A Ω T E Z 5,
        rawScheduleStructuralInputs A Ω T E Z 6,
        false::rawScheduleStructuralInputs A Ω T E Z 7,
        rawScheduleStructuralInputs A Ω T E Z 8,
        false::rawScheduleStructuralInputs A Ω T E Z 9,
        signedEncoding 1,signedEncoding 1,signedEncoding 16,signedEncoding 1,
        signedEncoding 2,signedEncoding 1,signedEncoding 1024,signedEncoding 1,
        signedEncoding 4,signedEncoding 1] i := by
  rw [initFrame,init_fractions_at]
  have hc (j : Fin 7) := loaded_constants_at (parsedInputFrame A Ω T E Z) j
  have hi (j : Fin 10) := loaded_input_at A Ω T E Z j
  fin_cases i <;> first
    | exact hi (0 : Fin 10)
    | exact congrArg (List.cons false) (hi (0 : Fin 10))
    | exact hi (1 : Fin 10)
    | exact congrArg (List.cons false) (hi (1 : Fin 10))
    | exact hi (2 : Fin 10)
    | exact congrArg (List.cons false) (hi (2 : Fin 10))
    | exact hi (3 : Fin 10)
    | exact congrArg (List.cons false) (hi (3 : Fin 10))
    | exact hi (4 : Fin 10)
    | exact congrArg (List.cons false) (hi (4 : Fin 10))
    | exact hi (5 : Fin 10)
    | exact congrArg (List.cons false) (hi (5 : Fin 10))
    | exact hi (6 : Fin 10)
    | exact congrArg (List.cons false) (hi (6 : Fin 10))
    | exact hi (7 : Fin 10)
    | exact congrArg (List.cons false) (hi (7 : Fin 10))
    | exact hi (8 : Fin 10)
    | exact congrArg (List.cons false) (hi (8 : Fin 10))
    | exact hi (9 : Fin 10)
    | exact congrArg (List.cons false) (hi (9 : Fin 10))
    | exact hc (0 : Fin 7)
    | exact hc (1 : Fin 7)
    | exact hc (2 : Fin 7)
    | exact hc (3 : Fin 7)
    | exact hc (4 : Fin 7)
    | exact hc (5 : Fin 7)
    | exact hc (6 : Fin 7)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.RawScheduleProducer
