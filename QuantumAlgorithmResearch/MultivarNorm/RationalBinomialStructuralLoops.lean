module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialStructuralProduct
public import Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Data
/-! # Complete recursive-kernel source budgets, with control and cumulative cons allocation -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

private theorem div_uniform (xs ys : List Bool) (w : ℕ) (hx : xs.length ≤ w) (hy : ys.length ≤ w) :
    (divmod xs ys).work ≤ 1200*(w+1)^3 := by
  calc
    _ ≤ 300*(ys.length+1)*(xs.length+ys.length+2)^2 := (divmod_bound xs ys).2
    _ ≤ 300*(w+1)*(2*(w+1))^2 := by gcongr; omega
    _ = 1200*(w+1)^3 := by ring

private theorem mul_uniform (xs ys : List Bool) (w : ℕ) (hx : xs.length ≤ w) (hy : ys.length ≤ w) :
    (mul xs ys).work ≤ 800*(w+1)^3 := by
  calc
    _ ≤ 200*(xs.length+1)*(xs.length+ys.length+2)^2 := (mul_bound xs ys).2
    _ ≤ 200*(w+1)*(2*(w+1))^2 := by gcongr; omega
    _ = 800*(w+1)^3 := by ring

/-- No positivity assumptions: clipped remainders keep every later Euclid input within w. -/
theorem gcdRun_bound (w k : ℕ) (xs ys : List Bool) (hx : xs.length ≤ w) (hy : ys.length ≤ w) :
    (gcdRun w k xs ys).cells ≤ (gcdRun w k xs ys).work ∧
    (gcdRun w k xs ys).work ≤ 4000*(k+1)*(w+k+2)^3 := by
  induction k generalizing xs ys with
  | zero =>
    simp only [gcdRun,zero_add,add_zero,mul_one]
    refine ⟨by omega,?_⟩
    have hp : 0 < (w+2)^3 := by positivity
    omega
  | succ k ih =>
    dsimp only [gcdRun]
    generalize hyE : any ys = y
    generalize hdE : divmod ys xs = d
    generalize hrE : take w d.value.2 = r
    generalize haE : any r.value = a
    generalize heE : divmod r.value ys = e
    generalize hsE : take w e.value.2 = s
    generalize hoE : gcdRun w k r.value s.value = out
    have rl : r.value.length ≤ w := by rw [← hrE,take_value,List.length_take]; omega
    have sl : s.value.length ≤ w := by rw [← hsE,take_value,List.length_take]; omega
    have yc := any_bound ys; rw [hyE] at yc
    have dc := divmod_bound ys xs; rw [hdE] at dc
    have rc := take_bound w d.value.2; rw [hrE] at rc
    have ac := any_bound r.value; rw [haE] at ac
    have ec := divmod_bound r.value ys; rw [heE] at ec
    have sc := take_bound w e.value.2; rw [hsE] at sc
    have oc := ih r.value s.value rl sl; rw [hoE] at oc
    have dg := div_uniform ys xs w hy hx; rw [hdE] at dg
    have eg := div_uniform r.value ys w rl hy; rw [heE] at eg
    let B := w+k+3
    have hB : 1 ≤ B := by dsimp [B]; omega
    have h12 : B ≤ B^2 := by nlinarith
    have h23 : B^2 ≤ B^3 := by
      calc B^2 = B*B := by ring
           _ ≤ B*B^2 := Nat.mul_le_mul_left B h12
           _ = B^3 := by ring
    have yg : y.work ≤ 4*B^3 := by rw [yc.2]; dsimp [B] at h12 h23 ⊢; omega
    have ag : a.work ≤ 4*B^3 := by rw [ac.2]; dsimp [B] at h12 h23 ⊢; omega
    have dg' : d.work ≤ 1200*B^3 := dg.trans (by gcongr; dsimp [B]; omega)
    have eg' : e.work ≤ 1200*B^3 := eg.trans (by gcongr; dsimp [B]; omega)
    have rg : r.work ≤ 5*B^3 := by
      calc r.work ≤ 5*(w+1)^2 := rc.2
           _ ≤ 5*B^2 := by gcongr; dsimp [B]; omega
           _ ≤ 5*B^3 := Nat.mul_le_mul_left 5 h23
    have sg : s.work ≤ 5*B^3 := by
      calc s.work ≤ 5*(w+1)^2 := sc.2
           _ ≤ 5*B^2 := by gcongr; dsimp [B]; omega
           _ ≤ 5*B^3 := Nat.mul_le_mul_left 5 h23
    have cg : 6+(k+1).size ≤ 10*B^3 := by
      have hs := size_le (k+1); dsimp [B] at h12 h23 ⊢; omega
    have og : out.work ≤ 4000*(k+1)*B^3 := oc.2.trans (by gcongr; dsimp [B]; omega)
    have final : y.work+d.work+r.work+a.work+e.work+s.work+out.work+6+(k+1).size ≤
        4000*(k+2)*B^3 := by nlinarith only [yg,dg',rg,ag,eg',sg,cg,og]
    split
    · split
      · constructor
        · dsimp only; omega
        · exact final
      · constructor
        · dsimp only; omega
        · change _ ≤ 4000*(k+2)*B^3; dsimp only; omega
    · constructor
      · dsimp only; omega
      · change _ ≤ 4000*(k+2)*B^3; dsimp only; omega

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

namespace QuantumAlgorithmResearch.MultivarNorm.BinomialStructural

private def rootStep (ns a p : List Bool) : Qatlib.Concepts.FinitePrecision.ComputableInput.SavedTable.Run (List Bool × List Bool) :=
  let b := p.tail
  let al := length a
  let bl := length b
  let c := add (max al.value bl.value) a b false
  let s := mul c.value c.value
  let sl := length s.value
  let nl := length ns
  let cmp := compare (max sl.value nl.value) s.value ns true
  ⟨(if cmp.value then c.value else a,b),
    al.work+bl.work+c.work+s.work+sl.work+nl.work+cmp.work+
      maxWork al.value bl.value+maxWork sl.value nl.value+4,
    al.cells+bl.cells+c.cells+s.cells+sl.cells+nl.cells+cmp.cells⟩

private theorem rootStep_bound (ns : List Bool) (w : ℕ) (a p : List Bool)
    (hn : ns.length ≤ w) (ha : a.length ≤ w) (hp : p.length ≤ w) :
    let s := rootStep ns a p
    s.value.1.length ≤ w+1 ∧ s.value.2 = p.tail ∧ s.cells ≤ s.work ∧ s.work ≤ 2000*(w+2)^3 := by
    dsimp only [rootStep]
    let b := p.tail
    generalize halE : length a = al
    generalize hblE : length b = bl
    generalize hcE : add (max al.value bl.value) a b false = c
    generalize hsE : mul c.value c.value = s
    generalize hslE : length s.value = sl
    generalize hnlE : length ns = nl
    generalize hmE : compare (max sl.value nl.value) s.value ns true = cmp
    have alv : al.value = a.length := by rw [← halE,length_value]
    have blv : bl.value = b.length := by rw [← hblE,length_value]
    have slv : sl.value = s.value.length := by rw [← hslE,length_value]
    have nlv : nl.value = ns.length := by rw [← hnlE,length_value]
    have blen : b.length ≤ w := by dsimp [b]; simp only [List.length_tail]; omega
    have clen : c.value.length ≤ w+1 := by
      have h := add_length (max al.value bl.value) a b false
      rw [hcE,alv,blv] at h
      omega
    have slen : s.value.length ≤ 3*(w+1) := by
      have h := mul_length c.value c.value; rw [hsE] at h; omega
    have ac := length_bound a; rw [halE] at ac
    have bc := length_bound b; rw [hblE] at bc
    have cc := add_bound (max al.value bl.value) a b false; rw [hcE] at cc
    have sc := mul_bound c.value c.value; rw [hsE] at sc
    have lc := length_bound s.value; rw [hslE] at lc
    have nc := length_bound ns; rw [hnlE] at nc
    have mc := compare_bound (max sl.value nl.value) s.value ns true; rw [hmE] at mc
    have next : (if cmp.value then c.value else a).length ≤ w+1 := by split <;> omega
    have sg0 := mul_uniform c.value c.value (w+1) clen clen
    rw [hsE] at sg0
    clear halE hblE hcE hsE hslE hnlE hmE
    let B := w+2
    have hB : 1 ≤ B := by dsimp [B]; omega
    have h12 : B ≤ B^2 := by nlinarith
    have h23 : B^2 ≤ B^3 := by
      calc B^2 = B*B := by ring
           _ ≤ B*B^2 := Nat.mul_le_mul_left B h12
           _ = B^3 := by ring
    have promote {n g c : ℕ} (hl : n ≤ B) (hg : g ≤ c*n^2) : g ≤ c*B^3 := by
      calc g ≤ c*n^2 := hg
           _ ≤ c*B^2 := by gcongr
           _ ≤ c*B^3 := Nat.mul_le_mul_left c h23
    have ag : al.work ≤ 3*B^3 := promote (by dsimp [B]; omega) ac.2
    have bg : bl.work ≤ 3*B^3 := promote (by dsimp [B]; omega) bc.2
    have cg : c.work ≤ 15*B^3 := promote (by rw [alv,blv]; dsimp [B]; omega) cc.2.2
    have sg : s.work ≤ 800*B^3 := sg0
    have lg : sl.work ≤ 48*B^3 := by
      calc sl.work ≤ 3*(s.value.length+1)^2 := lc.2
           _ ≤ 3*(4*B)^2 := by gcongr; dsimp [B]; omega
           _ = 48*B^2 := by ring
           _ ≤ 48*B^3 := Nat.mul_le_mul_left 48 h23
    have ng : nl.work ≤ 3*B^3 := promote (by dsimp [B]; omega) nc.2
    have mg : cmp.work ≤ 240*B^3 := by
      calc cmp.work ≤ 15*(max sl.value nl.value+1)^2 := mc.2
           _ ≤ 15*(4*B)^2 := by gcongr; rw [slv,nlv]; dsimp [B]; omega
           _ = 240*B^2 := by ring
           _ ≤ 240*B^3 := Nat.mul_le_mul_left 240 h23
    have control : maxWork al.value bl.value+maxWork sl.value nl.value+4 ≤ 20*B^3 := by
      have h1 := maxWork_bound al.value bl.value
      have h2 := maxWork_bound sl.value nl.value
      dsimp [B] at h12 h23 ⊢; omega
    refine ⟨next,rfl,?_,?_⟩
    · omega
    · change _ ≤ 2000*B^3
      omega

private theorem rootRun_step (ns : List Bool) (k : ℕ) (a p : List Bool) :
    rootRun ns (k+1) a p =
      let s := rootStep ns a p
      let r := rootRun ns k s.value.1 s.value.2
      ⟨r.value,s.work+r.work+1+(k+1).size,s.cells+r.cells⟩ := by
  simp only [rootRun,rootStep]
  congr 1; omega

/-- One stored bit may be gained per iteration; no high-zero trimming is assumed. -/
theorem rootRun_bound (ns : List Bool) (k w : ℕ) (a p : List Bool)
    (hn : ns.length ≤ w) (ha : a.length ≤ w) (hp : p.length ≤ w) :
    (rootRun ns k a p).cells ≤ (rootRun ns k a p).work ∧
    (rootRun ns k a p).work ≤ 10000*(k+1)*(w+k+2)^3 := by
  induction k generalizing w a p with
  | zero =>
    simp only [rootRun,zero_add,add_zero,mul_one]
    refine ⟨by omega,?_⟩
    have h : 0 < (w+2)^3 := by positivity
    omega
  | succ k ih =>
    rw [rootRun_step]
    generalize hsE : rootStep ns a p = s
    dsimp only
    have hs := rootStep_bound ns w a p hn ha hp; rw [hsE] at hs
    have pl : s.value.2.length ≤ w+1 := by rw [hs.2.1]; simp only [List.length_tail]; omega
    have hr := ih (w+1) s.value.1 s.value.2 (by omega) hs.1 pl
    generalize hrE : rootRun ns k s.value.1 s.value.2 = r at hr ⊢
    let B := w+k+3
    have hB : 1 ≤ B := by dsimp [B]; omega
    have h13 : B ≤ B^3 := by simpa only [pow_one] using Nat.pow_le_pow_right hB (by decide : 1 ≤ 3)
    have sg : s.work ≤ 2000*B^3 := hs.2.2.2.trans (by gcongr; dsimp [B]; omega)
    have rg : r.work ≤ 10000*(k+1)*B^3 := by
      simpa only [B,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr.2
    have cg : 1+(k+1).size ≤ 2*B^3 := by have h := size_le (k+1); dsimp [B] at h13 ⊢; omega
    constructor
    · omega
    · change s.work+r.work+1+(k+1).size ≤ 10000*(k+2)*B^3
      nlinarith only [sg,rg,cg]

/-- Uniform source-tariff budget, including both input-length scans and cumulative cons cells. -/
theorem gcd_bound (w : ℕ) (xs ys : List Bool) (hx : xs.length ≤ w) (hy : ys.length ≤ w) :
    (gcd xs ys).cells ≤ (gcd xs ys).work ∧ (gcd xs ys).work ≤ 1000000*(w+1)^4 := by
  dsimp only [gcd]
  generalize hxE : length xs = x
  generalize hyE : length ys = y
  let k := max x.value y.value
  generalize hrE : gcdRun k k xs ys = r
  have xv : x.value = xs.length := by rw [← hxE,length_value]
  have yv : y.value = ys.length := by rw [← hyE,length_value]
  have xk : xs.length ≤ k := by dsimp [k]; rw [xv,yv]; exact le_max_left _ _
  have yk : ys.length ≤ k := by dsimp [k]; rw [xv,yv]; exact le_max_right _ _
  have kw : k ≤ w := by dsimp [k]; rw [xv,yv]; omega
  have xc := length_bound xs; rw [hxE] at xc
  have yc := length_bound ys; rw [hyE] at yc
  have rc := gcdRun_bound k k xs ys xk yk; rw [hrE] at rc
  let B := w+1
  have hB : 1 ≤ B := by dsimp [B]; omega
  have h24 : B^2 ≤ B^4 := Nat.pow_le_pow_right hB (by decide)
  have h14 : B ≤ B^4 := by simpa only [pow_one] using Nat.pow_le_pow_right hB (by decide : 1 ≤ 4)
  have xg : x.work ≤ 3*B^4 := (xc.2.trans (by gcongr; dsimp [B]; omega)).trans (Nat.mul_le_mul_left 3 h24)
  have yg : y.work ≤ 3*B^4 := (yc.2.trans (by gcongr; dsimp [B]; omega)).trans (Nat.mul_le_mul_left 3 h24)
  have rg : r.work ≤ 32000*B^4 := by
    calc r.work ≤ 4000*(k+1)*(k+k+2)^3 := rc.2
         _ = 32000*(k+1)^4 := by ring
         _ ≤ 32000*B^4 := by gcongr; dsimp [B]; omega
  have mg : maxWork x.value y.value+1 ≤ 2*B^4 := by
    have h := maxWork_bound x.value y.value
    dsimp [B] at h14 ⊢; omega
  constructor
  · omega
  · change _ ≤ 1000000*B^4; omega

/-- Root setup is not free: length, replicate, append and the singleton allocation are counted. -/
theorem rootBits_bound (ns : List Bool) :
    (rootBits ns).cells ≤ (rootBits ns).work ∧
    (rootBits ns).work ≤ 1000000*(ns.length+1)^4 := by
  dsimp only [rootBits]
  generalize hnE : length ns = n
  generalize hpE : replicate n.value false = p
  generalize hiE : append p.value [true] = init
  generalize hrE : rootRun ns n.value [] init.value = r
  have nv : n.value = ns.length := by rw [← hnE,length_value]
  have pl : p.value.length = ns.length := by rw [← hpE,replicate_value,List.length_replicate,nv]
  have il : init.value.length = ns.length+1 := by rw [← hiE,append_value,List.length_append,pl]; rfl
  have nc := length_bound ns; rw [hnE] at nc
  have pc := replicate_bound n.value false; rw [hpE,nv] at pc
  have ic := append_bound p.value [true]; rw [hiE,pl] at ic
  have rc := rootRun_bound ns n.value (ns.length+1) [] init.value (by omega) (by simp) (by omega)
  rw [hrE,nv] at rc
  let B := ns.length+1
  have hB : 1 ≤ B := by dsimp [B]; omega
  have h24 : B^2 ≤ B^4 := Nat.pow_le_pow_right hB (by decide)
  have h14 : B ≤ B^4 := by simpa only [pow_one] using Nat.pow_le_pow_right hB (by decide : 1 ≤ 4)
  have ng : n.work ≤ 3*B^4 := nc.2.trans (Nat.mul_le_mul_left 3 h24)
  have pg : p.work ≤ 5*B^4 := pc.2.2.trans (Nat.mul_le_mul_left 5 h24)
  have ig : init.work+2 ≤ 3*B^4 := by rw [ic.2]; dsimp [B] at h14 ⊢; omega
  have rg : r.work ≤ 270000*B^4 := by
    calc r.work ≤ 10000*(ns.length+1)*(ns.length+1+ns.length+2)^3 := rc.2
         _ ≤ 10000*B*(3*B)^3 := by gcongr; dsimp [B]; omega
         _ = 270000*B^4 := by ring
  constructor
  · omega
  · change _ ≤ 1000000*B^4; omega

end QuantumAlgorithmResearch.MultivarNorm.BinomialStructural
