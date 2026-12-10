module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialUpperCalculus
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialInterfaceGrid
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
/-! # Linear size maps used by the actual upper-source dependency graph -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

@[fun_prop] theorem linear_rat_num : LinearSize Rat.num := by
  refine ⟨1,?_⟩; intro q
  have h := (rational_widths q).1
  change q.num.natAbs.size ≤ 1*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+1); omega

@[fun_prop] theorem linear_rat_den : LinearSize Rat.den := by
  refine ⟨1,?_⟩; intro q
  have h := (rational_widths q).2
  change q.den.size ≤ 1*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+1); omega

@[fun_prop] theorem linear_nat_int : LinearSize (fun n : ℕ => (n : ℤ)) := by
  refine ⟨1,?_⟩; intro n; change (n : ℤ).natAbs.size ≤ 1*(n.size+1)
  simp

@[fun_prop] theorem linear_nat_rat : LinearSize (fun n : ℕ => (n : ℚ)) := by
  refine ⟨1,?_⟩; intro n
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight (n : ℚ)).size ≤ 1*(n.size+1)
  simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,one_mul]
  rcases le_total n 1 with h | h
  · rw [max_eq_right h]; norm_num
  · rw [max_eq_left h]; omega

@[fun_prop] theorem linear_rat_abs : LinearSize (fun q : ℚ => |q|) := by
  refine ⟨1,?_⟩; intro q
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight |q|).size ≤ 1*((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+1)
  rcases le_total 0 q with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight]

@[fun_prop] theorem linear_bool_and : LinearSize (fun p : Bool × Bool => Bool.and p.1 p.2) :=
  ⟨1,by intro p; change 1 ≤ 1*(1+1+1); decide⟩
@[fun_prop] theorem linear_bool_or : LinearSize (fun p : Bool × Bool => Bool.or p.1 p.2) :=
  ⟨1,by intro p; change 1 ≤ 1*(1+1+1); decide⟩

@[fun_prop] theorem linear_parameter_beta : LinearSize BinomialParameterValues.beta := by
  refine ⟨1,?_⟩; intro p
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.beta).size ≤ 1*(p.heightBits+1)
  unfold BinomialParameterValues.heightBits; omega
@[fun_prop] theorem linear_parameter_amplitude : LinearSize BinomialParameterValues.amplitude := by
  refine ⟨1,?_⟩; intro p
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.amplitude).size ≤ 1*(p.heightBits+1)
  unfold BinomialParameterValues.heightBits; omega
@[fun_prop] theorem linear_parameter_internal : LinearSize BinomialParameterValues.internal := by
  refine ⟨2,?_⟩; intro p
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.internal.1).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.internal.2).size ≤ 2*(p.heightBits+1)
  unfold BinomialParameterValues.heightBits; omega

@[fun_prop] theorem linear_parameter_coupling : LinearSize BinomialParameterValues.coupling := by
  refine ⟨2,?_⟩; intro p
  change (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.coupling.1).size+(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight p.coupling.2).size ≤ 2*(p.heightBits+1)
  unfold BinomialParameterValues.heightBits; omega

@[fun_prop] theorem linear_parameters_mk : LinearSize
    (fun p : ℚ × ℚ × (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) =>
      BinomialParameterValues.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  refine ⟨1,?_⟩; intro p
  change (BinomialParameterValues.mk _ _ _ _ _).heightBits ≤ _
  dsimp [BinomialParameterValues.heightBits,Width.width]
  omega

@[fun_prop] theorem linear_scalar_mk : LinearSize
    (fun p : ℤ × ℤ × ℤ × ℤ => BinomialScalarPacket.mk p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  refine ⟨1,?_⟩; intro p
  change width p.1+width p.2.1+width p.2.2.1+width p.2.2.2 ≤
    1*(width p.1+(width p.2.1+(width p.2.2.1+width p.2.2.2))+1)
  omega

@[fun_prop] theorem linear_program_mk : LinearSize
    (fun p : ℕ × BinomialScalarPacket × BinomialScalarPacket × BinomialScalarPacket × Bool × Bool =>
      BinomialProgramPacket.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  refine ⟨1,?_⟩; intro p
  change width p.1+width p.2.1+width p.2.2.1+width p.2.2.2.1+2 ≤
    1*(width p.1+(width p.2.1+(width p.2.2.1+(width p.2.2.2.1+(1+1))))+1)
  omega

@[fun_prop] theorem linear_target_mk : LinearSize
    (fun p : ℚ × BinomialProgramPacket => BinomialTargetPacket.mk p.1 p.2) := by
  refine ⟨1,?_⟩; intro p
  change width p.1+width p.2 ≤ 1*(width p.1+width p.2+1)
  omega

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
