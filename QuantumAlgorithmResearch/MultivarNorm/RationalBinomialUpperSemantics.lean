module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialUpperData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialInterfaceSemantics
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialErasure
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Erased
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
/-! # Exact values of all nine strict upper source schedules -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

-- Keep simplification from executing the arithmetic while matching projection lemmas.
attribute [local irreducible] chain emit inspect
attribute [local irreducible] ratAdd ratSub ratMul ratDiv intAdd intSub intMul floor grid root
attribute [local irreducible] source precision upper parameters assembly scalar grades program target nonzero
attribute [local irreducible] BinomialErased.ratAdd BinomialErased.ratSub BinomialErased.ratMul
  BinomialErased.ratDiv BinomialErased.intAdd BinomialErased.intSub BinomialErased.intMul
  BinomialErased.floor BinomialErased.grid BinomialErased.root Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.any
  BinomialErased.source BinomialErased.precision BinomialErased.upper BinomialErased.parameters
  BinomialErased.assembly BinomialErased.scalar BinomialErased.grades BinomialErased.program BinomialErased.target

@[simp] theorem chain_value {α β : Type} (r : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run α) (f : α → Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run β) :
    (chain r f).value = (let v := r.value; (f v).value) := by unfold chain; rfl
@[simp] theorem emit_value {α : Type} [Width α] (v : α) : (emit v).value = v := by unfold emit; rfl
@[simp] theorem inspect_value {α β : Type} [Width α] [Width β] (f : α → β) (v : α) :
    (inspect f v).value = f v := by unfold inspect; rfl

@[simp] theorem nonzero_value (q : ℚ) : (nonzero q).value = Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.BinomialErased.any q.num.natAbs.bits := by
  simp (config := { zeta := false }) only [nonzero,encode_value,any_value]

@[simp] theorem source_value (τ : ℚ) : (source τ).value = BinomialErased.source τ := by
  simp (config := { zeta := false }) only [source,BinomialErased.source,chain_value,emit_value,ratAdd_value,ratMul_value,ratDiv_value,grid_value]
  rfl
@[simp] theorem precision_value (η : ℚ) : (precision η).value = BinomialErased.precision η := by
  simp (config := { zeta := false }) only [precision,BinomialErased.precision,chain_value,emit_value,ratMul_value,ratDiv_value,grid_value]
  rfl

@[simp] theorem upper_value (c : ℚ × ℚ) (N : ℕ) : (upper c N).value = BinomialErased.upper c N := by
  simp (config := { zeta := false }) only [upper,BinomialErased.upper,chain_value,emit_value,inspect_value,
    ratAdd_value,ratMul_value,ratDiv_value,floor_value,root_value]
  rfl

@[simp] theorem parameters_value (d z : ℚ × ℚ) (D Z ε : ℚ) (N : ℕ) :
    (parameters d z D Z ε N).value = BinomialErased.parameters d z D Z ε N := by
  simp (config := { zeta := false }) only [parameters,BinomialErased.parameters,chain_value,emit_value,inspect_value,
    ratAdd_value,ratSub_value,ratMul_value,ratDiv_value,floor_value,root_value]
  rfl
@[simp] theorem assembly_value (A B D N k : ℤ) :
    (assembly A B D N k).value = BinomialErased.assembly A B D N k := by
  simp (config := { zeta := false }) only [assembly,BinomialErased.assembly,chain_value,emit_value,intAdd_value,intMul_value,intSub_value]
  rfl
@[simp] theorem scalar_value (c : ℚ × ℚ) (N : ℕ) :
    (scalar c N).value = BinomialErased.scalar c N := by
  simp (config := { zeta := false }) only [scalar,BinomialErased.scalar,chain_value,inspect_value,intMul_value,
    ratAdd_value,ratSub_value,ratMul_value,floor_value,root_value,assembly_value]
  rfl
@[simp] theorem grades_value (t : ℚ) (u : ℚ × ℚ) : (grades t u).value = BinomialErased.grades t u := by
  simp (config := { zeta := false }) only [grades,BinomialErased.grades,chain_value,inspect_value,nonzero_value]
  rfl
@[simp] theorem program_value (p : BinomialParameterValues) (M : ℕ) :
    (program p M).value = BinomialErased.program p M := by
  simp (config := { zeta := false }) only [program,BinomialErased.program,chain_value,emit_value,inspect_value,scalar_value,grades_value]
  rfl
@[simp] theorem target_value (d z : ℚ × ℚ) (τ η : ℚ) :
    (target d z τ η).value = BinomialErased.target d z τ η := by
  simp (config := { zeta := false }) only [target,BinomialErased.target,chain_value,emit_value,source_value,precision_value,
    upper_value,parameters_value,program_value]
  rfl

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
