import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialInterfaceGrid
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
set_option autoImplicit false
set_option warningAsError true
namespace Tests.MultivarNormInterface
open QuantumAlgorithmResearch.MultivarNorm

example : (BinomialStructural.signedAdd false true [true] [true]).value = 0 := by decide
example : (BinomialStructural.signedAdd true false [true,true] [true]).value = -2 := by decide
example : (BinomialStructural.signedAdd false true [true] [true,true]).value = -2 := by decide
example : (BinomialStructural.signedAdd false false [true] []).value =
    (BinomialStructural.signedAdd false false [true,false,false] []).value := by decide
example : (BinomialStructural.signedAdd false false [true] []).work <
    (BinomialStructural.signedAdd false false [true,false,false] []).work := by decide

example (a b : ℤ) : (BinomialStructural.intAdd a (-b)).work < (BinomialStructural.intSub a b).work := by
  simp only [BinomialStructural.intSub]
  omega
example : (BinomialStructural.ratMul (-2/3) (3/4)).value = -1/2 := by
  rw [(BinomialStructural.rational_interfaces _ _).1]; norm_num
example : (BinomialStructural.ratAdd (-2/3) (3/4)).value = 1/12 := by
  rw [(BinomialStructural.rational_interfaces _ _).2.2.1]; norm_num
example : (BinomialStructural.ratSub (-2/3) (3/4)).value = -17/12 := by
  rw [(BinomialStructural.rational_interfaces _ _).2.2.2.1]; norm_num
example (a : ℚ) : (BinomialStructural.ratDiv a 0).value = 0 := by
  rw [(BinomialStructural.rational_interfaces _ _).2.1,div_zero]
example (a : ℚ) : 0 < (BinomialStructural.ratDiv a 0).work := by
  simp only [BinomialStructural.ratDiv]
  omega
example : (BinomialStructural.ratAdd (1/(2^256)) (-1/(2^256))).value = 0 := by
  rw [(BinomialStructural.rational_interfaces _ _).2.2.1]
  ring
example (q : ℚ) : (BinomialStructural.grid q).value = ⌈q⌉₊+1 := by
  rw [BinomialStructural.grid_value,BinomialErased.grid_eq,(binomial_rat_grid_ceil q).1]
example (q : ℚ) : (BinomialStructural.floor q).value = ⌊q⌋₊ := by
  rw [BinomialStructural.floor_value,BinomialErased.floor_eq,(binomial_rat_floor_divided q).1]

-- A real composition feeds the actual squared value into division and then the positive grid.
example (η : ℚ) :
    let a := BinomialStructural.ratMul η η
    let b := BinomialStructural.ratDiv 12 a.value
    let g := BinomialStructural.grid b.value
    g.value = binomialScalarPrecisionGrid η ∧ a.cells+b.cells+g.cells ≤ a.work+b.work+g.work := by
  have ha := BinomialStructural.ratMul_bound η η
  have hb := BinomialStructural.ratDiv_bound 12 (BinomialStructural.ratMul η η).value
  have hg := BinomialStructural.grid_bound
    (BinomialStructural.ratDiv 12 (BinomialStructural.ratMul η η).value).value
  constructor
  · rw [BinomialStructural.grid_value,BinomialErased.grid_eq,(binomial_rat_grid_ceil _).1,
      (BinomialStructural.rational_interfaces _ _).2.1,(BinomialStructural.rational_interfaces _ _).1]
    simp only [binomialScalarPrecisionGrid,pow_two]
  · omega

#eval let r := BinomialStructural.intMul (-7) 8; (r.value,r.work,r.cells)
#eval let r := BinomialStructural.intAdd (-7) 8; (r.value,r.work,r.cells)
#eval let r := BinomialStructural.intSub (-7) 8; (r.value,r.work,r.cells)
#eval let r := BinomialStructural.ratMul (-2/3) (3/4); (r.value,r.work,r.cells)
#eval let r := BinomialStructural.ratDiv (-2/3) 0; (r.value,r.work,r.cells)
#eval let r := BinomialStructural.ratAdd (-2/3) (3/4); (r.value,r.work,r.cells)
#eval let r := BinomialStructural.ratSub (-2/3) (3/4); (r.value,r.work,r.cells)
#eval let r := BinomialStructural.floor (7/3); (r.value,r.work,r.cells)
#eval let r := BinomialStructural.ceil (7/3); (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.value,r.work,r.cells)
#eval let r := BinomialStructural.grid (7/3); (r.value,r.work,r.cells)
#eval let r := BinomialStructural.grid (-7/3); (r.value,r.work,r.cells)
#eval let a := BinomialStructural.ratMul (1/1000) (1/1000)
      let b := BinomialStructural.ratDiv 12 a.value
      let g := BinomialStructural.grid b.value
      (g.value,a.work+b.work+g.work,a.cells+b.cells+g.cells)

end Tests.MultivarNormInterface
