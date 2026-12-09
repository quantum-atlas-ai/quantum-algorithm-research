import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWParameterMass
import Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics
import Qatlib.Papers.Instantaneous08.MainResults.ConstantAction.DirectionalDeriv
open Qatlib.Papers.Instantaneous08.MainResults.ConstantAction
open Qatlib.Papers.GroverArbAmp98.MainResults.Dynamics
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem rhw_parameter_schedule_value (d k s K : ℕ) :
    (rhwParameterSchedule d k s K).value=
      ⟨K,s+4*K.size+8,2*K^2*(s+4*K.size+8+2),
        (s+4*K.size+8)+(2*(d-k+1)).size+2*K.size+4⟩ := by
  simp only [rhwParameterSchedule,gaussianScanNatSize,gaussianScanNatAdd,gaussianScanNatSub,
    gaussian_scan_nat_mul_value,pow_two,two_mul]

private theorem add_fee (x y U : ℕ) (hU : 1≤U) (hx : x.size≤16*U) (hy : y.size≤16*U) :
    (gaussianScanNatAdd x y).charge≤262144*U^2 := by
  change 4*(x.size+y.size+2)≤_
  nlinarith only [hU,hx,hy,sq_nonneg (U-1:ℤ)]

private theorem mul_fee (x y U : ℕ) (hU : 1≤U) (hx : x.size≤16*U) (hy : y.size≤16*U) :
    (gaussianScanNatMul x y).charge≤262144*U^2 := by
  have h := (gaussian_scan_nat_mul_charge x y).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show x.size+y.size+2≤34*U by omega) 2))
  nlinarith only [h,Nat.zero_le (U^2)]

private theorem schedule_bounds (d k s K : ℕ) :
  let out := rhwParameterSchedule d k s K
  let U := d.size+k.size+s.size+K.size+16
  out.value.guard.size≤16*U ∧ out.value.iterations.size≤16*U ∧ out.value.precision.size≤16*U ∧
    out.charge≤(2:ℕ)^24*U^2 := by
  let U := d.size+k.size+s.size+K.size+16
  have hU : 16≤U := by dsimp only [U]; omega
  have hU1 : 1≤U := by omega
  have hd : d.size≤U := by dsimp only [U]; omega
  have hk : k.size≤U := by dsimp only [U]; omega
  have hs : s.size≤U := by dsimp only [U]; omega
  have hK : K.size≤U := by dsimp only [U]; omega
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
  have hks : ks.value.size≤U := (rhw_kernel_size_self K.size).trans hK
  have hf : four.value.size≤U+3 := by
    rw [gaussian_scan_nat_mul_value]
    exact (rhw_kernel_nat_mul_bits _ _ 3 U (by decide) hks).trans (by omega)
  have hg0 : g0.value.size≤U+4 := (rhw_parameter_add_bits _ _ _ _ hs hf).trans (by omega)
  have hg : g.value.size≤U+5 := (rhw_parameter_add_bits _ _ _ _ hg0 (by decide : (8:ℕ).size≤4)).trans (by omega)
  have hsq : square.value.size≤2*U := by
    rw [gaussian_scan_nat_mul_value]
    exact (rhw_kernel_nat_mul_bits _ _ _ _ hK hK).trans (by omega)
  have ht : twice.value.size≤2*U+2 := by
    rw [gaussian_scan_nat_mul_value]
    exact (rhw_kernel_nat_mul_bits _ _ 2 _ (by decide) hsq).trans (by omega)
  have hplus : plus.value.size≤U+6 := (rhw_parameter_add_bits _ _ _ _ hg (by decide : (2:ℕ).size≤2)).trans (by omega)
  have hn : n.value.size≤3*U+8 := by
    rw [gaussian_scan_nat_mul_value]
    exact (rhw_kernel_nat_mul_bits _ _ _ _ ht hplus).trans (by omega)
  have hdiff : diff.value.size≤U := (Nat.size_le_size (Nat.sub_le d k)).trans hd
  have hc : count.value.size≤U+1 := rhw_parameter_succ_bits _ _ hdiff
  have hdim : dimension.value.size≤U+2 := (rhw_parameter_add_bits _ _ _ _ hc hc).trans (by omega)
  have hdb : dimensionBits.value.size≤U+2 := (rhw_kernel_size_self dimension.value.size).trans hdim
  have hkb : kb.value.size≤U+1 := (rhw_parameter_add_bits _ _ _ _ hks hks).trans (by omega)
  have hp0 : p0.value.size≤U+6 := (rhw_parameter_add_bits _ _ _ _ hg hdb).trans (by omega)
  have hp1 : p1.value.size≤U+7 := (rhw_parameter_add_bits _ _ _ _ hp0 hkb).trans (by omega)
  have hp : p.value.size≤U+8 := (rhw_parameter_add_bits _ _ _ _ hp1 (by decide : (4:ℕ).size≤3)).trans (by omega)
  refine ⟨hg.trans (by omega),hn.trans (by omega),hp.trans (by omega),?_⟩
  have fks : ks.charge≤262144*U^2 := by change K.size+1≤_; nlinarith only [hK,hU,Nat.zero_le (U^2)]
  have ff := mul_fee 4 ks.value U hU1 (by change 3≤16*U; omega) (by omega)
  have fg0 := add_fee s four.value U hU1 (by omega) (by omega)
  have fg := add_fee g0.value 8 U hU1 (by omega) (by change 4≤16*U; omega)
  have fsq := mul_fee K K U hU1 (by omega) (by omega)
  have ft := mul_fee 2 square.value U hU1 (by change 2≤16*U; omega) (by omega)
  have fplus := add_fee g.value 2 U hU1 (by omega) (by change 2≤16*U; omega)
  have fn := mul_fee twice.value plus.value U hU1 (by omega) (by omega)
  have fdiff : diff.charge≤262144*U^2 := by
    change 4*(d.size+k.size+2)≤_
    nlinarith only [hd,hk,hU,Nat.zero_le (U^2)]
  have fc := add_fee diff.value 1 U hU1 (by omega) (by change 1≤16*U; omega)
  have fdim := add_fee count.value count.value U hU1 (by omega) (by omega)
  have fdb : dimensionBits.charge≤262144*U^2 := by
    change dimension.value.size+1≤_
    nlinarith only [hdim,hU,Nat.zero_le (U^2)]
  have fkb := add_fee ks.value ks.value U hU1 (by omega) (by omega)
  have fp0 := add_fee g.value dimensionBits.value U hU1 (by omega) (by omega)
  have fp1 := add_fee p0.value kb.value U hU1 (by omega) (by omega)
  have fp := add_fee p1.value 4 U hU1 (by omega) (by change 3≤16*U; omega)
  have fcopy : 16*(d.size+k.size+s.size+K.size+g.value.size+n.value.size+p.value.size+8)≤262144*U^2 := by
    nlinarith only [hd,hk,hs,hK,hg,hn,hp,hU,Nat.zero_le (U^2)]
  change ks.charge+four.charge+g0.charge+g.charge+square.charge+twice.charge+plus.charge+n.charge+
    diff.charge+count.charge+dimension.charge+dimensionBits.charge+kb.charge+p0.charge+p1.charge+p.charge+
    16*(d.size+k.size+s.size+K.size+g.value.size+n.value.size+p.value.size+8)≤(2:ℕ)^24*U^2
  nlinarith only [fks,ff,fg0,fg,fsq,ft,fplus,fn,fdiff,fc,fdim,fdb,fkb,fp0,fp1,fp,fcopy,Nat.zero_le (U^2)]

/-- G651: guard, stop count and precision all come from the charged child calls. -/
theorem rhw_parameter_schedule_certificate : ∀ d k s K : ℕ,
  let r := rhwParameterSchedule d k s K
  let g := s+4*K.size+8
  let U := d.size+k.size+s.size+K.size+16
  r.value=⟨K,g,2*K^2*(g+2),g+(2*(d-k+1)).size+2*K.size+4⟩ ∧
    r.value.guard.size≤16*U ∧ r.value.iterations.size≤16*U ∧ r.value.precision.size≤16*U ∧
    r.charge≤(2:ℕ)^24*U^2 := by
  intro d k s K
  exact ⟨rhw_parameter_schedule_value d k s K,schedule_bounds d k s K⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
