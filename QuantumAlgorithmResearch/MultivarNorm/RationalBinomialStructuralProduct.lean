module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialStructuralBounds
/-! # Multiplication and long division including source scans and control tariffs -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

theorem mul_length (xs ys : List Bool) : (mul xs ys).value.length ≤ 2*xs.length+ys.length := by
  cases xs with
  | nil => simp [mul]
  | cons x xs => simp only [mul,add_length,length_value,List.length_cons]; omega

theorem mul_bound (xs ys : List Bool) : (mul xs ys).cells ≤ (mul xs ys).work ∧
    (mul xs ys).work ≤ 200*(xs.length+1)*(xs.length+ys.length+2)^2 := by
  induction xs with
  | nil =>
    simp only [mul,List.length_nil,zero_add,mul_one]
    refine ⟨by omega,?_⟩
    have hp : 0 < (ys.length+2)^2 := by positivity
    omega
  | cons b bs ih =>
    dsimp only [mul]
    generalize hxE : length bs = x
    generalize hyE : length ys = y
    generalize hrE : mul bs ys = r at ih ⊢
    generalize hmE : mask b ys = m
    generalize haE : add (2*x.value+y.value+1) (false::r.value) m.value false = a
    have hx := length_bound bs; rw [hxE] at hx
    have hy := length_bound ys; rw [hyE] at hy
    have hm := mask_bound b ys; rw [hmE] at hm
    have xv : x.value = bs.length := by rw [← hxE,length_value]
    have yv : y.value = ys.length := by rw [← hyE,length_value]
    have ha := add_bound (2*x.value+y.value+1) (false::r.value) m.value false
    rw [haE,xv,yv] at ha
    rw [xv,yv]
    have hw := widthWork_bound bs.length ys.length
    constructor
    · omega
    · let B := bs.length+ys.length+2
      have hB : 1 ≤ B := by dsimp [B]; omega
      have hBB : B ≤ B^2 := by nlinarith
      have xb : x.work ≤ 3*B^2 := hx.2.trans (by dsimp [B]; gcongr <;> omega)
      have yb : y.work ≤ 3*B^2 := hy.2.trans (by dsimp [B]; gcongr <;> omega)
      have mb : m.work ≤ 5*B^2 := by rw [hm.2]; dsimp [B] at hBB ⊢; omega
      have ab : a.work ≤ 60*B^2 := by
        calc
          a.work ≤ 15*(2*bs.length+ys.length+2)^2 := ha.2.2
          _ ≤ 15*(2*B)^2 := by gcongr; dsimp [B]; omega
          _ = 60*B^2 := by ring
      have wb : widthWork bs.length ys.length+2 ≤ 10*B^2 := by
        have h : 3+5*bs.length+2*ys.length+2 ≤ 10*B := by dsimp [B]; omega
        omega
      have hfinal : x.work+y.work+r.work+m.work+a.work+
          widthWork bs.length ys.length+2 ≤ 200*(bs.length+2)*(B+1)^2 := by
        calc
          _ ≤ 200*(bs.length+1)*B^2+100*B^2 := by have h := ih.2; change _ ≤ 200*(bs.length+1)*B^2 at h; omega
          _ ≤ 200*(bs.length+2)*B^2 := by nlinarith
          _ ≤ 200*(bs.length+2)*(B+1)^2 := by gcongr; omega
      simpa only [B,List.length_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hfinal

/-- The remainder length is bounded even when the divisor represents zero. -/
theorem divmod_length (ds xs : List Bool) : (divmod ds xs).value.2.length ≤ ds.length+xs.length := by
  induction xs with
  | nil => simp [divmod]
  | cons b bs ih =>
    simp only [divmod,length_value]
    split <;> simp only [subtract_length,List.length_cons] <;> omega

theorem divmod_bound (ds xs : List Bool) : (divmod ds xs).cells ≤ (divmod ds xs).work ∧
    (divmod ds xs).work ≤ 300*(xs.length+1)*(ds.length+xs.length+2)^2 := by
  induction xs with
  | nil =>
    simp only [divmod,List.length_nil,zero_add,add_zero,mul_one]
    refine ⟨by omega,?_⟩
    have hp : 0 < (ds.length+2)^2 := by positivity
    omega
  | cons b bs ih =>
    dsimp only [divmod]
    generalize hrE : divmod ds bs = r at ih ⊢
    let candidate := b::r.value.2
    generalize hxE : length candidate = x
    generalize hyE : length ds = y
    let k := max x.value y.value
    generalize hcE : compare k ds candidate true = c
    generalize hsE : subtract k candidate ds true = s
    let B := ds.length+bs.length+2
    have hrem := divmod_length ds bs; rw [hrE] at hrem
    have hcl : candidate.length+1 ≤ B := by dsimp [candidate,B]; omega
    have xv : x.value = candidate.length := by rw [← hxE,length_value]
    have yv : y.value = ds.length := by rw [← hyE,length_value]
    have hkl : k+1 ≤ B := by dsimp [k]; rw [xv,yv]; dsimp [B] at hcl ⊢; omega
    have hx := length_bound candidate; rw [hxE] at hx
    have hy := length_bound ds; rw [hyE] at hy
    have hc := compare_bound k ds candidate true; rw [hcE] at hc
    have hs := subtract_bound k candidate ds true; rw [hsE] at hs
    have hB : 1 ≤ B := by dsimp [B]; omega
    have hBB : B ≤ B^2 := by nlinarith
    have xb : x.work ≤ 3*B^2 := hx.2.trans (by gcongr)
    have yb : y.work ≤ 3*B^2 := hy.2.trans (by gcongr; dsimp [B]; omega)
    have cb : c.work ≤ 15*B^2 := hc.2.trans (by gcongr)
    have sb : s.work ≤ 17*B^2 := hs.2.2.trans (by gcongr)
    have mw : maxWork x.value y.value+5 ≤ 10*B^2 := by
      have hm := maxWork_bound x.value y.value
      dsimp [B] at hBB ⊢
      omega
    have rb : r.work ≤ 300*(bs.length+1)*B^2 := ih.2
    have final : r.work+x.work+y.work+c.work+maxWork x.value y.value+5+s.work ≤
        300*(bs.length+2)*(B+1)^2 := by
      calc
        _ ≤ 300*(bs.length+1)*B^2+100*B^2 := by omega
        _ ≤ 300*(bs.length+2)*B^2 := by nlinarith
        _ ≤ 300*(bs.length+2)*(B+1)^2 := by gcongr; omega
    split <;> constructor
    · have h := ih.1; change r.cells ≤ r.work at h; dsimp only; omega
    · exact final
    · have h := ih.1; change r.cells ≤ r.work at h; dsimp only; omega
    · dsimp only; exact (Nat.le_add_right _ _).trans final

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
