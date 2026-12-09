import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedKernelModel
set_option backward.isDefEq.respectTransparency false
/-! Executed short-quotient condition selection and guarded iteration schedules.
The condition is computed once and can be shared by every system index. No
power 2^e is built by the quotient when e is at least the numerator bit length.
The parameter fee excludes the numerical kernel, atan and host allocation. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

/-- The only constructed divisor has fewer bits than the given numerator. -/
def rhwParameterQuotient (e n : ℕ) : GaussianScanResult ℕ :=
  let scan := 16*(n.size+e.size+2)
  if n.size≤e then ⟨0,scan⟩ else
    let r := gaussianScanIntDiv (n:ℤ) (2^e)
    ⟨r.value.toNat,scan+(e+1)+r.charge+r.value.natAbs.size+1⟩

def rhwParameterMassWords (xs : List ℤ) : ℕ :=
  (xs.map (fun z => z.natAbs.size+2)).sum

/-- Each genuine ceiling quotient and addition supplies the running mass. -/
def rhwParameterMass (e : ℕ) : List ℤ → GaussianScanResult ℕ
  | [] => ⟨0,e.size+1⟩
  | z::zs =>
    let q := rhwParameterQuotient e z.natAbs
    let head := gaussianScanNatAdd q.value 1
    let tail := rhwParameterMass e zs
    let out := gaussianScanNatAdd head.value tail.value
    ⟨out.value,tail.charge+q.charge+head.charge+out.charge+
      8*(z.natAbs.size+head.value.size+tail.value.size+out.value.size+1)⟩

def rhwParameterInputWords (d : ℕ) (a : GaussianDyadicArray d) : ℕ :=
  a.precision.size+d.size+
    rhwParameterMassWords (List.ofFn (fun j : Fin (d+1) => a.coefficients[j.val].2))+16

/-- Dense word reads and K's actual products are included once. -/
def rhwParameterCondition (d : ℕ) (a : GaussianDyadicArray d) : GaussianScanResult ℕ :=
  let mass := rhwParameterMass a.precision (List.ofFn (fun j : Fin (d+1) => a.coefficients[j.val].2))
  let count := gaussianScanNatAdd d 1
  let square := gaussianScanNatMul count.value count.value
  let four := gaussianScanNatMul 4 square.value
  let prod := gaussianScanNatMul four.value mass.value
  let out := gaussianScanNatAdd 1 prod.value
  ⟨out.value,mass.charge+count.charge+square.charge+four.charge+prod.charge+out.charge+
    32*(d+1)*((d+1).size+1)+16*(d.size+out.value.size+1)⟩

structure RHWParameterValues where
  condition : ℕ
  guard : ℕ
  iterations : ℕ
  precision : ℕ
  deriving Repr, DecidableEq

/-- The actual returned K, not a reference recomputation, drives every child. -/
def rhwParameterSchedule (d k s K : ℕ) : GaussianScanResult RHWParameterValues :=
  let ks := gaussianScanNatSize K
  let four := gaussianScanNatMul 4 ks.value
  let g0 := gaussianScanNatAdd s four.value
  let g := gaussianScanNatAdd g0.value 8
  let square := gaussianScanNatMul K K
  let twice := gaussianScanNatMul 2 square.value
  let plus := gaussianScanNatAdd g.value 2
  let n := gaussianScanNatMul twice.value plus.value
  let diff := gaussianScanNatSub d k
  let count := gaussianScanNatAdd diff.value 1
  let dimension := gaussianScanNatAdd count.value count.value
  let dimensionBits := gaussianScanNatSize dimension.value
  let kb := gaussianScanNatAdd ks.value ks.value
  let p0 := gaussianScanNatAdd g.value dimensionBits.value
  let p1 := gaussianScanNatAdd p0.value kb.value
  let p := gaussianScanNatAdd p1.value 4
  ⟨⟨K,g.value,n.value,p.value⟩,
    ks.charge+four.charge+g0.charge+g.charge+square.charge+twice.charge+plus.charge+n.charge+
    diff.charge+count.charge+dimension.charge+dimensionBits.charge+kb.charge+p0.charge+p1.charge+p.charge+
    16*(d.size+k.size+s.size+K.size+g.value.size+n.value.size+p.value.size+8)⟩

def rhwParameterBudget (d k s : ℕ) (a : GaussianDyadicArray d) : ℕ :=
  (2:ℕ)^36*(rhwParameterInputWords d a+k.size+s.size+16)^3

/-- One condition scan followed by the schedule using precisely that return. -/
def rhwParameterPlan (d k s : ℕ) (a : GaussianDyadicArray d) : GaussianScanResult RHWParameterValues :=
  let c := rhwParameterCondition d a
  let p := rhwParameterSchedule d k s c.value
  ⟨p.value,c.charge+p.charge⟩

/-- The paid plan's actual K/N/p is fed directly to the charged kernel. -/
def rhwPlannedRun (d k s : ℕ) (a : GaussianDyadicArray d) : GaussianScanResult (RHWFixedResult d k) :=
  let plan := rhwParameterPlan d k s a
  let p := plan.value
  let run := rhwKernelLoop d k a p.condition p.precision p.iterations
  ⟨⟨p.condition,p.iterations,p.precision,run.value⟩,plan.charge+run.charge⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
