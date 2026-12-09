import QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSourceCore
import QuantumAlgorithmResearch.CouplingCPCharacterization.PrefixApproximation
import QuantumAlgorithmResearch.CouplingCPCharacterization.ScaffoldSemantics
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord

/-! # Exact columns of the same contextual prefix
The private recipe below is a proof normal form. Its expansion is checked
against the actual finite-code slices; it is not a new unit-cost gate model.
-/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
open Matrix FixedWord
open scoped BigOperators

private inductive Atom where
  | x (t : Fin 11)
  | h (t : Fin 11)
  | cx (c t : Fin 11)
  | ccx (a b t : Fin 11)
  | ch (c t : Fin 11)
  deriving DecidableEq

private def atomCode : Atom → List FiniteGateCode
  | .x t => [.x t.val]
  | .h t => [.h t.val]
  | .cx c t => [.cx c.val t.val]
  | .ccx a b t => toffoliCode a.val b.val t.val
  | .ch c t => controlledHCode c.val t.val

private def atomLegal : Atom → Bool
  | .cx c t | .ch c t => decide (c ≠ t)
  | .ccx a b t => decide (a ≠ b ∧ a ≠ t ∧ b ≠ t)
  | _ => true

private def mx (controls : List (Fin 11 × Bool)) (t : Fin 11) : List Atom :=
  let neg := (controls.filter (fun p => !p.2)).map (fun p => Atom.x p.1)
  let body := match controls.map Prod.fst with
    | [] => [Atom.x t]
    | [c] => [Atom.cx c t]
    | [a,b] => [Atom.ccx a b t]
    | [a,b,c] => [Atom.ccx a b 8,Atom.ccx 8 c t,Atom.ccx a b 8]
    | [a,b,c,d] => [Atom.ccx a b 8,Atom.ccx 8 c 9,Atom.ccx 9 d t,
        Atom.ccx 8 c 9,Atom.ccx a b 8]
    | _ => []
  neg ++ body ++ neg.reverse

private def mh (controls : List (Fin 11 × Bool)) (t : Fin 11) : List Atom :=
  match controls with
  | [(c,true)] => [Atom.ch c t]
  | [(c,false)] => [Atom.x c,Atom.ch c t,Atom.x c]
  | _ => mx controls 8 ++ [Atom.ch 8 t] ++ mx controls 8

private def cswap (c a b : Fin 11) : List Atom :=
  [Atom.ccx c a b,Atom.ccx c b a,Atom.ccx c a b]

private def recipePart (site : Bool) (i : Fin 5) : List Atom :=
  let sl : Fin 11 := if site then 2 else 0
  let sh : Fin 11 := if site then 3 else 1
  let nl : Fin 11 := if site then 0 else 2
  let nh : Fin 11 := if site then 1 else 3
  let c1 := [(7,true),(6,true),(sl,true),(sh,false)]
  let c2 := [(7,true),(6,true),(sl,false),(sh,true)]
  match i.val with
  | 0 => mx [(nl,false),(nh,true)] 7 ++ mh [(7,true),(sh,false)] sl ++
      cswap 7 sl 5 ++ cswap 7 sh 6 ++ mx [(7,true),(6,true)] 5 ++
      mh [(7,true)] sh ++ mh [(7,true),(sh,false)] sl ++
      [Atom.cx 5 6] ++ mx c1 5
  | 1 => mx c1 5
  | 2 => [Atom.cx 5 6,Atom.cx 5 6] ++ mx c2 5
  | 3 => mx c2 5
  | _ => [Atom.cx 5 6] ++ mh [(7,false)] 6 ++ mx [(7,false),(6,true)] 5 ++
      mx [(nl,false),(nh,true)] 7 ++ (if site then [Atom.x 4] else []) ++ [Atom.h 4]

private theorem recipePart_exact (site : Bool) (i : Fin 5) :
    (recipePart site i).flatMap atomCode = prefixPart site i := by
  cases site <;> fin_cases i <;> decide +kernel

private theorem recipePart_legal (site : Bool) (i : Fin 5) :
    ((recipePart site i).all atomLegal) = true := by
  cases site <;> fin_cases i <;> decide +kernel

/-- Exact real coefficients in the basis `1,sqrt 2,sqrt 3,sqrt 2*sqrt 3`. -/
private structure Coeff where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq

private def cz : Coeff := ⟨0,0,0,0⟩
private def co : Coeff := ⟨1,0,0,0⟩
private def ca (x y : Coeff) : Coeff := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
private def cn (x : Coeff) : Coeff := ⟨-x.a,-x.b,-x.c,-x.d⟩
private def half (x : Coeff) : Coeff := ⟨x.a/2,x.b/2,x.c/2,x.d/2⟩
private def hscale (x : Coeff) : Coeff := ⟨x.b,x.a/2,x.d,x.c/2⟩
private def rscale (x : Coeff) : Coeff := ⟨3*x.c/2,3*x.d/2,x.a/2,x.b/2⟩

private noncomputable def cv (x : Coeff) : ℂ :=
  (x.a : ℂ)+(x.b : ℂ)*(Real.sqrt 2 : ℂ)+
    ((x.c : ℂ)+(x.d : ℂ)*(Real.sqrt 2 : ℂ))*(Real.sqrt 3 : ℂ)

private theorem cv_zero : cv cz = 0 := by norm_num [cv,cz]
private theorem cv_one : cv co = 1 := by norm_num [cv,co]
private theorem cv_add (x y : Coeff) : cv (ca x y) = cv x + cv y := by
  simp [cv,ca]; ring
private theorem cv_neg (x : Coeff) : cv (cn x) = -cv x := by
  simp [cv,cn]; ring
private theorem cv_half (x : Coeff) : cv (half x) = cv x / 2 := by
  simp [cv,half]; ring
private theorem cv_hscale (x : Coeff) :
    cv (hscale x) = (Real.sqrt 2 : ℂ) / 2 * cv x := by
  simp [cv,hscale]
  ring_nf
  norm_num [sqrt2_sq]
  ring
private theorem cv_rscale (x : Coeff) :
    cv (rscale x) = (Real.sqrt 3 : ℂ) / 2 * cv x := by
  have h3 : (Real.sqrt 3 : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [cv,rscale]
  ring_nf
  norm_num [h3]
  ring

private abbrev Sparse := List (Reg 11 × Coeff)
private noncomputable def sv (v : Sparse) : Qatlib.Foundations.PureStateMath.QState (Reg 11) :=
  (v.map (fun p => cv p.2 • Qatlib.Foundations.PureStateMath.Ket p.1)).sum

private def sameReg (x y : Reg 11) : Bool := decide (List.ofFn x = List.ofFn y)
private theorem sameReg_true (x y : Reg 11) : sameReg x y = true ↔ x = y := by
  simp only [sameReg, decide_eq_true_eq]
  exact List.ofFn_injective.eq_iff

private def insert (p : Reg 11 × Coeff) : Sparse → Sparse
  | [] => if p.2 = cz then [] else [p]
  | q::qs => if sameReg p.1 q.1 then
      let c := ca p.2 q.2
      if c = cz then qs else (q.1,c)::qs
    else q :: insert p qs

private def collect (v : Sparse) : Sparse := v.foldr insert []

private theorem sv_cons (p : Reg 11 × Coeff) (v : Sparse) :
    sv (p::v) = cv p.2 • Qatlib.Foundations.PureStateMath.Ket p.1 + sv v := rfl
private theorem sv_nil : sv [] = 0 := rfl
private theorem sv_append (v w : Sparse) : sv (v++w) = sv v + sv w := by
  simp [sv,List.map_append,List.sum_append]

private theorem sv_insert (p : Reg 11 × Coeff) (v : Sparse) :
    sv (insert p v) = cv p.2 • Qatlib.Foundations.PureStateMath.Ket p.1 + sv v := by
  induction v with
  | nil =>
    simp only [insert,sv_nil]
    split_ifs with h
    · simp [h,cv_zero,sv_nil]
    · simp [sv,cv]
  | cons q qs ih =>
    simp only [insert]
    split_ifs with h hz
    · have he := (sameReg_true p.1 q.1).mp h
      have hc : cv p.2 + cv q.2 = 0 := by rw [← cv_add,hz,cv_zero]
      rw [sv_cons,he,← add_assoc,← add_smul,hc,zero_smul,zero_add]
    · have he := (sameReg_true p.1 q.1).mp h
      rw [sv_cons,sv_cons,cv_add,he,add_smul]
      abel
    · rw [sv_cons,ih,sv_cons]
      abel

private theorem sv_collect (v : Sparse) : sv (collect v) = sv v := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    change sv (insert p (collect v)) = sv (p::v)
    rw [sv_insert,ih,sv_cons]

private def basisH (t : Fin 11) (p : Reg 11 × Coeff) : Sparse :=
  [(Function.update p.1 t false,hscale p.2),
   (Function.update p.1 t true,if p.1 t then cn (hscale p.2) else hscale p.2)]

private def basisAct (g : Atom) (p : Reg 11 × Coeff) : Sparse :=
  match g with
  | .x t => [(Function.update p.1 t (!(p.1 t)),p.2)]
  | .h t => basisH t p
  | .cx c t => [(Function.update p.1 t (p.1 t ^^ p.1 c),p.2)]
  | .ccx a b t => [(Function.update p.1 t (p.1 t ^^ (p.1 a && p.1 b)),p.2)]
  | .ch c t => if p.1 c then basisH t p else [p]

private def sparseStep (v : Sparse) (g : Atom) : Sparse := collect (v.flatMap (basisAct g))
private def sparseRun (word : List Atom) (v : Sparse) : Sparse := word.foldl sparseStep v

private def basisRotate (adj : Bool) (p : Reg 11 × Coeff) : Sparse :=
  [(p.1,half p.2),
   (Function.update p.1 5 (!(p.1 5)),
    if p.1 5 ^^ adj then cn (rscale p.2) else rscale p.2)]
private def sparseRotate (adj : Bool) (v : Sparse) : Sparse :=
  collect (v.flatMap (basisRotate adj))

private def evaluated (site : Bool) (a : GibbsEdge.State) : Sparse :=
  let s0 := sparseRun (recipePart site 0) [(encode a site 0,co)]
  let s1 := sparseRun (recipePart site 1) (sparseRotate false s0)
  let s2 := sparseRun (recipePart site 2) (sparseRotate true s1)
  let s3 := sparseRun (recipePart site 3) (sparseRotate true s2)
  sparseRun (recipePart site 4) (sparseRotate false s3)

private theorem sqrt_two_inverse : (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) / 2 := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    intro h
    have hsq := sqrt2_sq
    rw [h] at hsq
    norm_num at hsq
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  calc
    (Real.sqrt 2 : ℂ)⁻¹ * 2 =
      (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
        rw [← pow_two,sqrt2_sq]
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hs,one_mul]

private theorem basisH_sound (t : Fin 11) (p : Reg 11 × Coeff) :
    ApplyGate (wireGate 11 t Hadamard) (cv p.2 • Qatlib.Foundations.PureStateMath.Ket p.1) = sv (basisH t p) := by
  rw [reflectionApplyGate_smul,applyGate_wireGate_ket]
  cases h : p.1 t <;>
    simp [basisH,sv,cv_hscale,cv_neg,Hadamard,sqrt_two_inverse,h,smul_add,smul_smul]
  all_goals funext y; simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]; ring

private theorem wireX_basis (t : Fin 11) (x : Reg 11) :
    ApplyGate (wireGate 11 t PauliX) (Qatlib.Foundations.PureStateMath.Ket x) = Qatlib.Foundations.PureStateMath.Ket (Function.update x t (!(x t))) := by
  rw [applyGate_wireGate_ket]
  cases h : x t <;> simp [PauliX,permMatrix]

private theorem singleton_matrix (g : FiniteGateCode) :
    finiteCodeWordMatrix 11 [g] = finiteCodeMatrix 11 g := by
  rw [finite_phase_word_cons]
  exact Matrix.one_mul _

private theorem basisAct_sound (g : Atom) (hg : atomLegal g = true)
    (p : Reg 11 × Coeff) :
    ApplyGate (finiteCodeWordMatrix 11 (atomCode g)) (cv p.2 • Qatlib.Foundations.PureStateMath.Ket p.1) =
      sv (basisAct g p) := by
  cases g with
  | x t =>
    simp only [atomCode,singleton_matrix,finiteCodeMatrix,dif_pos t.isLt]
    rw [reflectionApplyGate_smul,wireX_basis]
    simp [basisAct,sv]
  | h t =>
    simp only [atomCode,singleton_matrix,finiteCodeMatrix,dif_pos t.isLt,basisAct]
    exact basisH_sound t p
  | cx c t =>
    have hct : c ≠ t := by simpa [atomLegal] using hg
    have hcv : c.val ≠ t.val := fun h => hct (Fin.ext h)
    simp only [atomCode,singleton_matrix,finiteCodeMatrix,
      dif_pos (show c.val < 11 ∧ t.val < 11 ∧ c.val ≠ t.val from ⟨c.isLt,t.isLt,hcv⟩)]
    rw [reflectionApplyGate_smul,applyGate_cnotGate_ket 11 c t hct]
    simp [basisAct,sv]
  | ccx a b t =>
    have h : a ≠ b ∧ a ≠ t ∧ b ≠ t := by simpa [atomLegal] using hg
    have hk := toffoliCode_run 11 a b t h.1 h.2.1 h.2.2 p.1
    rw [finite_phase_word_run] at hk
    rw [reflectionApplyGate_smul]
    change cv p.2 • ApplyGate (finiteCodeWordMatrix 11 (toffoliCode a.val b.val t.val)) (Qatlib.Foundations.PureStateMath.Ket p.1) = _
    rw [hk]
    simp [basisAct,sv]
  | ch c t =>
    have hct : c ≠ t := by simpa [atomLegal] using hg
    have hk := controlledHCode_run 11 c t hct p.1
    rw [finite_phase_word_run] at hk
    rw [reflectionApplyGate_smul]
    change cv p.2 • ApplyGate (finiteCodeWordMatrix 11 (controlledHCode c.val t.val)) (Qatlib.Foundations.PureStateMath.Ket p.1) = _
    rw [hk]
    cases h : p.1 c
    · simp [basisAct,h,sv]
    · simp only [h,if_true,basisAct]
      rw [← basisH_sound]
      rw [reflectionApplyGate_smul,applyGate_wireGate_ket]
      simp [add_comm,smul_add]

private theorem sparseStep_sound (g : Atom) (hg : atomLegal g = true) (v : Sparse) :
    ApplyGate (finiteCodeWordMatrix 11 (atomCode g)) (sv v) = sv (sparseStep v g) := by
  unfold sparseStep
  rw [sv_collect]
  induction v with
  | nil => simp [sv,ApplyGate]
  | cons p v ih =>
    rw [sv_cons,reflectionApplyGate_add,basisAct_sound g hg p,ih,List.flatMap_cons,sv_append]

private theorem sparseRun_sound (word : List Atom) (hw : word.all atomLegal = true)
    (v : Sparse) :
    ApplyGate (finiteCodeWordMatrix 11 (word.flatMap atomCode)) (sv v) =
      sv (sparseRun word v) := by
  induction word generalizing v with
  | nil => simp [sparseRun,finiteCodeWordMatrix,ApplyGate]
  | cons g word ih =>
    have hh : atomLegal g = true ∧ word.all atomLegal = true := by simpa using hw
    simp only [List.flatMap_cons,finiteWordMatrix_append,applyGate_mul,sparseRun,List.foldl_cons]
    rw [sparseStep_sound g hh.1]
    exact ih hh.2 (sparseStep v g)

private theorem recipePart_sound (site : Bool) (i : Fin 5) (v : Sparse) :
    ApplyGate (finiteCodeWordMatrix 11 (prefixPart site i)) (sv v) =
      sv (sparseRun (recipePart site i) v) := by
  rw [← recipePart_exact]
  exact sparseRun_sound _ (recipePart_legal site i) v

private theorem basisRotate_sound (adj : Bool) (p : Reg 11 × Coeff) :
    ApplyGate (wireGate 11 5 (if adj then trineTarget.conjTranspose else trineTarget))
      (cv p.2 • Qatlib.Foundations.PureStateMath.Ket p.1) = sv (basisRotate adj p) := by
  rw [reflectionApplyGate_smul,applyGate_wireGate_ket]
  cases h : p.1 5 <;> cases adj
  all_goals
    have hfix := Function.update_eq_self (5 : Fin 11) p.1
    simp only [h] at hfix
    simp [basisRotate,sv,cv_half,cv_rscale,cv_neg,trineTarget,
      Matrix.conjTranspose_apply,h,smul_add,smul_smul,hfix]
    funext y
    simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring

private theorem sparseRotate_sound (adj : Bool) (v : Sparse) :
    ApplyGate (wireGate 11 5 (if adj then trineTarget.conjTranspose else trineTarget)) (sv v) =
      sv (sparseRotate adj v) := by
  unfold sparseRotate
  rw [sv_collect]
  induction v with
  | nil => simp [sv,ApplyGate]
  | cons p v ih =>
    rw [sv_cons,reflectionApplyGate_add,basisRotate_sound,ih,List.flatMap_cons,sv_append]

private theorem evaluated_sound (site : Bool) (a : GibbsEdge.State) :
    ApplyGate (idealPrefix site) (Qatlib.Foundations.PureStateMath.Ket (encode a site 0)) = sv (evaluated site a) := by
  have hinput : Qatlib.Foundations.PureStateMath.Ket (encode a site 0) = sv [(encode a site 0,co)] := by
    simp [sv,cv_one]
  rw [hinput]
  simp only [idealPrefix,prefixFactors,List.prod_cons,List.prod_nil,Matrix.mul_one,applyGate_mul,
    wireGate_conjTranspose,recipePart_sound]
  rw [show wireGate 11 5 trineTarget =
    wireGate 11 5 (if false then trineTarget.conjTranspose else trineTarget) from rfl,
    sparseRotate_sound]
  rw [recipePart_sound]
  rw [show wireGate 11 5 trineTarget.conjTranspose =
    wireGate 11 5 (if true then trineTarget.conjTranspose else trineTarget) from rfl,
    sparseRotate_sound,recipePart_sound]
  rw [sparseRotate_sound true,recipePart_sound,sparseRotate_sound false,recipePart_sound]
  rfl

private def psiCoeff (x : GibbsEdge.State) : Coeff := if x = 0 then hscale co else half co
private def plane1Coeff (x : GibbsEdge.State) : Coeff :=
  if x = 0 then cn (half (hscale co)) else if x = 1 then half co else cn (half (half co))
private def plane2Coeff (x : GibbsEdge.State) : Coeff :=
  if x = 0 then cn (rscale (hscale co)) else if x = 1 then cz else half (rscale co)
private def signedHalf (a : GibbsEdge.State) (c : Coeff) : Coeff :=
  if a = 1 then half c else if a = 2 then cn (half c) else cz
private def baseCoeff (r : Fin 4) (x a : GibbsEdge.State) : Coeff :=
  if x < 3 ∧ a < 3 then
    if r = 0 then (if a = 0 then cz else half (psiCoeff x))
    else if r = 1 then signedHalf a (plane1Coeff x)
    else if r = 2 then signedHalf a (plane2Coeff x)
    else if a = 0 then hscale (psiCoeff x) else cz
  else if x = a ∧ ¬x < 3 ∧ (r = 0 ∨ r = 3) then half co else cz

private theorem baseCoeff_value (r : Fin 4) (x a : GibbsEdge.State) :
    cv (baseCoeff r x a) = GibbsEdge.baseKraus r x a / (Real.sqrt 2 : ℂ) := by
  have hc : (Real.sqrt 2 : ℂ)^3 = 2 * (Real.sqrt 2 : ℂ) := by
    rw [pow_succ,sqrt2_sq]
  fin_cases r <;> fin_cases x <;> fin_cases a <;>
    norm_num [baseCoeff,psiCoeff,plane1Coeff,plane2Coeff,signedHalf,cv,cz,co,
      half,hscale,rscale,cn,GibbsEdge.baseKraus,GibbsEdge.psi,GibbsEdge.minus,
      GibbsEdge.planeOne,GibbsEdge.planeTwo,GibbsEdge.small,Fin.ext_iff,Fin.lt_def,Fin.le_def,
      div_eq_mul_inv,sqrt_two_inverse] <;>
    ring_nf <;> norm_num [sqrt2_sq,hc] <;> ring

private def outputCoeff (site : Bool) (r : Fin 4) (x a : GibbsEdge.State) : Coeff :=
  baseCoeff r (GibbsEdge.atSite site x) (GibbsEdge.atSite site a)

private theorem outputCoeff_value (site : Bool) (r : Fin 4) (x a : GibbsEdge.State) :
    cv (outputCoeff site r x a) = GibbsEdge.kraus site r x a / (Real.sqrt 2 : ℂ) :=
  baseCoeff_value r _ _

private def expected (site : Bool) (a : GibbsEdge.State) : Sparse :=
  (List.ofFn (fun x : GibbsEdge.State =>
    (List.ofFn (fun env : Fin 4 =>
      [(encode x false env,outputCoeff site env x a),
       (encode x true env,outputCoeff site env x a)])).flatten)).flatten

private theorem sv_flatten (v : List Sparse) : sv v.flatten = (v.map sv).sum := by
  induction v with
  | nil => rfl
  | cons s v ih => simp only [List.flatten_cons,sv_append,ih,List.map_cons,List.sum_cons]

private theorem expected_value (site : Bool) (a : GibbsEdge.State) :
    sv (expected site a) =
      ∑ x : GibbsEdge.State, ∑ env : Fin 4, ∑ label : Bool,
        (GibbsEdge.kraus site env x a / (Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (encode x label env) := by
  rw [expected,sv_flatten,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [Function.comp_def]
  rw [sv_flatten,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro env _
  dsimp only [Function.comp_def]
  simp only [sv_cons,sv_nil,outputCoeff_value,Fintype.sum_bool,add_zero]
  abel

private def negateSparse (v : Sparse) : Sparse := v.map (fun p => (p.1,cn p.2))
private theorem sv_negate (v : Sparse) : sv (negateSparse v) = -sv v := by
  induction v with
  | nil => simp [negateSparse,sv]
  | cons p v ih =>
    change sv ((p.1,cn p.2)::negateSparse v) = -sv (p::v)
    rw [sv_cons,sv_cons,cv_neg,neg_smul,ih]
    abel

private def columnCheck (site : Bool) (a : GibbsEdge.State) : Bool :=
  (collect (evaluated site a ++ negateSparse (expected site a))).isEmpty

private theorem columns_checked (site : Bool) (a : GibbsEdge.State) :
    columnCheck site a = true := by
  cases site <;> fin_cases a <;> decide +kernel

/-- The complete clean columns, with amplitudes and all workspace cleanup retained. -/
theorem contextual_columns (site : Bool) (a : GibbsEdge.State) :
    ApplyGate (idealPrefix site) (Qatlib.Foundations.PureStateMath.Ket (encode a site 0)) =
      ∑ x : GibbsEdge.State, ∑ env : Fin 4, ∑ label : Bool,
        (GibbsEdge.kraus site env x a / (Real.sqrt 2 : ℂ)) • Qatlib.Foundations.PureStateMath.Ket (encode x label env) := by
  rw [evaluated_sound,← expected_value]
  have hc := columns_checked site a
  change (collect (evaluated site a ++ negateSparse (expected site a))).isEmpty = true at hc
  have hz : collect (evaluated site a ++ negateSparse (expected site a)) = [] :=
    List.isEmpty_iff.mp hc
  have hv := congrArg sv hz
  rw [sv_collect,sv_append,sv_negate,sv_nil] at hv
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hv)

end QuantumAlgorithmResearch.CouplingCPCharacterization.ContextualSource
