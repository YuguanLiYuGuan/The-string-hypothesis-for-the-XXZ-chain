import XXZ.PhaseFourDetFixedEndpoints

noncomputable section
open Complex Finset
namespace XXZ.Step68.Selected
open Step70.Volume Step70.Volume.Series Step68.Shift
variable {d e : ℕ} {η t u φ ψ : ℂ}

/-! If the two exponential shifts coincide, the logarithmic
derivative vanishes after cancellation, including at zero.
Otherwise both derivatives are taken on the real axis. -/
theorem value_exp (w : ℂ) : value w=(exp w+1)/(exp w-1) := by
  rw [value,cosh,sinh,div_div_div_cancel_right₀ (by norm_num : (2:ℂ)≠0),
    ←mul_div_mul_right _ _ (exp_ne_zero (w/2)),add_mul,sub_mul,←exp_add,←exp_add,
    neg_add_cancel,exp_zero,show w/2+w/2=w by ring]

theorem regular_pole (t u b y : ℂ) (ht : t.im=0) (hu : (b*u).im=0)
    (hy : y.re=0) (h : exp (-y)≠1) : pole b y u ≠ exp t := by
  intro he
  let w := b*u+t
  have hw : w.im=0 := by simp [w,ht,hu]
  have he' : exp (-y)=exp w := by
    rw [show -y=-(b*u+y)+b*u by ring,exp_add,←pole,he,←exp_add,add_comm]
  have hp := congrArg norm he'
  rw [norm_exp,norm_exp,neg_re,hy,neg_zero,Real.exp_eq_exp] at hp
  have h₀ : w=0 := by apply Complex.ext <;> simp [hw,hp.symm]
  exact h (he'.trans (by rw [h₀,exp_zero]))

theorem ratio_slope (w b a c u : ℂ) (ha : pole b a u ≠ exp w)
    (hc : pole b c u ≠ exp w) :
    logDeriv (factor w b a c) u =
      b/2*value (w+b*u+a)-b/2*value (w+b*u+c) := by
  have hh (y : ℂ) : HasDerivAt (fun s => (w+b*s+y)/2) (b/2) u := by
    simpa using ((((hasDerivAt_id' u).const_mul b).const_add w).add_const y).div_const (2:ℂ)
  have hd (y) : DifferentiableAt ℂ (numerator w b y) u := (hh y).csinh.differentiableAt
  have he (y) : logDeriv (numerator w b y) u = b/2*value (w+b*u+y) := by
    rw [logDeriv_apply,show deriv (numerator w b y) u = cosh ((w+b*u+y)/2)*(b/2) from
      (hh y).csinh.deriv,numerator,value]
    ring
  rw [factor,logDeriv_div u (Series.regular _ _ _ _ ha).1 (Series.regular _ _ _ _ hc).1
    (hd _) (hd _),he,he]

/-- Use a constant quotient for a removed factor of (7). -/
def safe (y : ℂ) := if exp (-y)=1 then Real.pi*Complex.I else y

theorem safe_re {y : ℂ} (h : y.re=0) : (safe y).re=0 := by
  unfold safe
  split <;> simp [h]

theorem safe_ne (y : ℂ) : exp (-safe y)≠1 := by
  unfold safe
  split
  · rw [exp_neg,exp_pi_mul_I]
    norm_num
  assumption

theorem pair_exp (η φ ψ m b : ℂ) (hφ : exp (2*φ)=1) (hψ : exp (2*ψ)=1)
    (hb : b=1 ∨ b=-1) :
    exp (-(φ+b*ψ-m*η))*exp (-(φ+b*ψ+m*η))=1 := by
  rw [←exp_add,show -(φ+b*ψ-m*η)+-(φ+b*ψ+m*η)=-(2*φ)-(b*(2*ψ)) by ring,
    exp_sub,exp_neg,hφ]
  rcases hb with rfl|rfl <;> simp [exp_neg,hψ]

theorem safe_ratio (t u b a c : ℂ) (ht : t.im=0) (hu : (b*u).im=0)
    (ha : a.re=0) (hc : c.re=0) (he : exp (-a)*exp (-c)=1) :
    logDeriv (factor t b (safe a) (safe c)) u =
      b/2*value (t+b*u+a)-b/2*value (t+b*u+c) := by
  rw [ratio_slope _ _ _ _ _ (regular_pole _ _ _ _ ht hu (safe_re ha) (safe_ne a))
    (regular_pole _ _ _ _ ht hu (safe_re hc) (safe_ne c))]
  by_cases h : exp (-a)=1
  · have h' : exp (-c)=1 := by rwa [h,one_mul] at he
    have a₁ : exp a=1 := by simpa only [exp_neg,inv_inv,inv_one] using congrArg Inv.inv h
    have c₁ : exp c=1 := by simpa only [exp_neg,inv_inv,inv_one] using congrArg Inv.inv h'
    simp only [safe,h,h',ite_true,sub_self,value_exp,exp_add,a₁,c₁]
  have h' : exp (-c)≠1 := by intro hh;apply h;rwa [hh,mul_one] at he
  rw [safe,safe,ite_eq_right h,ite_eq_right h']

theorem distant {S : Type} [Finite S] (f : S → ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, 4*δ ≤ ‖exp (-safe (f i))-1‖ := by
  classical
  let _ := Fintype.ofFinite S
  let A := insert (1:ℝ) (univ.image fun i => ‖exp (-safe (f i))-1‖)
  have hn : A.Nonempty := ⟨1,mem_insert_self _ _⟩
  have hp : 0 < A.min' hn := by
    have hm := min'_mem A hn
    rcases mem_insert.mp hm with h|h
    · rw [h];norm_num
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    rw [←hi]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (safe_ne _))
  refine ⟨A.min' hn/4,by positivity,fun i => ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact min'_le A _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))

end XXZ.Step68.Selected

end

noncomputable section
open Complex Finset
namespace XXZ.Step68.Selected
open Step70.Volume Step70.Volume.Series Step68.Shift
variable {d e : ℕ} {η t u φ ψ : ℂ}

/-! The labels in S are the string species at a fixed rational
angle. The centre variables may coincide. Both orientations and both
endpoints of each adjacent pair of shifts are retained. -/
structure Species (S : Type) where
  η : ℂ
  length : S → ℕ
  phase : S → ℂ
  imaginary : η.re=0
  pure : ∀ i, (phase i).re=0
  parity : ∀ i, exp (2*phase i)=1

namespace Species
variable {S : Type} (v : Species S)

abbrev Term := Σ a : S × S, Fin (min (v.length a.1) (v.length a.2)) × Bool × Bool

def σ (a : v.Term) : ℂ := if a.2.2.1 then 1 else -1

def m (a : v.Term) :=
  order (v.length a.1.1) (v.length a.1.2) a.2.1.val - if a.2.2.2 then 0 else 2

def θ (a : v.Term) (e : Bool) :=
  v.phase a.1.1+v.σ a*v.phase a.1.2 + (if e then -v.m a else v.m a)*v.η

theorem signs (a : v.Term) : v.σ a=1 ∨ v.σ a=-1 := by
  unfold σ
  split <;> simp

theorem θ_pure (a : v.Term) (e : Bool) : (v.θ a e).re=0 := by
  have hh : (v.m a).im=0 := by
    cases h : a.2.2.2 <;> simp [m,order,h]
  rcases v.signs a with h|h <;> cases e <;> simp [θ,h,hh,v.pure,v.imaginary]

theorem θ_pair (a : v.Term) :
    exp (-(v.θ a true))*exp (-(v.θ a false))=1 := by
  simp only [θ,ite_true,Bool.false_eq_true,ite_false,neg_mul,←sub_eq_add_neg]
  exact pair_exp _ _ _ _ _ (v.parity _) (v.parity _) (v.signs a)

theorem δ_exists [Finite S] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a e, 4*δ ≤ ‖exp (-safe (v.θ a e))-1‖ := by
  obtain ⟨δ,hδ,h⟩ := distant (fun z : v.Term × Bool => v.θ z.1 z.2)
  exact ⟨δ,hδ,fun a e => h (a,e)⟩

def response (a : v.Term) (t u : ℂ) :=
  summand v.η t u (v.phase a.1.1) (v.phase a.1.2) (v.σ a) (-v.m a) -
    summand v.η t u (v.phase a.1.1) (v.phase a.1.2) (v.σ a) (v.m a)

theorem response_sum (i j : S) (t u : ℂ) :
    (∑ b, v.response ⟨(i,j),b⟩ t u) =
      interaction v.η t u (v.phase i) (v.phase j) (v.length i) (v.length j) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,interaction,border,response,σ,m,
    Bool.false_eq_true,ite_true,ite_false,sub_zero]

variable {A : Type} [Fintype S] [DecidableEq S]
  {N : ℕ} {H δ : ℝ}

def samples (label : A → S) (t : A → ℝ) (hl : ∀ i, 0 ≤ t i)
    (hn : ∀ i, t i < N) (hu : ∀ i, t i ≤ H)
    (hd : ∀ a e, 4*δ ≤ ‖exp (-safe (v.θ a e))-1‖) :
    Factors A A v.Term N H δ where
  w := t
  u i := t i
  b a j := if label j=a.1.2 then v.σ a else 0
  plus a _ := safe (v.θ a true)
  minus a _ := safe (v.θ a false)
  mask a i := if label i=a.1.1 then 1 else 0
  indices := univ
  lower := hl
  upper := hn
  centres i := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hl i)];apply hu
  bounded _ _ _ := by split <;> simp
  real a _ j := by rcases v.signs a with h|h <;> split <;> simp [h]
  shift a _ j y hy := by
    rcases hy with rfl|hy
    · exact ⟨safe_re (v.θ_pure _ _),hd a true⟩
    change y=safe (v.θ a false) at hy
    rw [hy]
    exact ⟨safe_re (v.θ_pure _ _),hd a false⟩

omit [Fintype S] [DecidableEq S] in
theorem piece (a : v.Term) (t u : ℝ) :
    logDeriv (factor t (v.σ a) (safe (v.θ a true)) (safe (v.θ a false))) u =
      v.response a t u := by
  have hu : (v.σ a*(u:ℂ)).im=0 := by rcases v.signs a with h|h <;> simp [h]
  rw [safe_ratio _ _ _ _ _ (ofReal_im _) hu (v.θ_pure _ _) (v.θ_pure _ _) (v.θ_pair a)]
  simp only [response,summand,θ,ite_true,Bool.false_eq_true,ite_false,add_assoc]

omit [Fintype S] [DecidableEq S] in
theorem inactive (a : v.Term) (t u : ℝ) :
    logDeriv (factor t 0 (safe (v.θ a true)) (safe (v.θ a false))) u = 0 := by
  rw [safe_ratio _ _ _ _ _ (ofReal_im _) (by simp) (v.θ_pure _ _) (v.θ_pure _ _) (v.θ_pair a)]
  simp

theorem samples_mat (label : A → S) (t : A → ℝ) (hl : ∀ i, 0 ≤ t i)
    (hn : ∀ i, t i < N) (hu : ∀ i, t i ≤ H)
    (hd : ∀ a e, 4*δ ≤ ‖exp (-safe (v.θ a e))-1‖) (i j : A) :
    (v.samples label t hl hn hu hd).mat i j =
      interaction v.η (t i) (t j) (v.phase (label i)) (v.phase (label j))
        (v.length (label i)) (v.length (label j)) := by
  let F (a : v.Term) :=
    (if label i=a.1.1 then 1 else 0) *
    logDeriv (factor (t i) (if label j=a.1.2 then v.σ a else 0)
      (safe (v.θ a true)) (safe (v.θ a false))) (t j)
  rw [Factors.mat,Matrix.sum_apply]
  change (∑ a : v.Term, F a) = _
  rw [Fintype.sum_sigma,Fintype.sum_eq_single (label i,label j)]
  · rw [←v.response_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [F,ite_true,one_mul,v.piece]
  rintro ⟨s,r⟩ h
  refine sum_eq_zero fun b _ => ?_
  by_cases hi : label i=s
  · have hj : label j≠r := by intro he;apply h;rw [hi,he]
    simp only [F,hi,hj,ite_true,ite_false,v.inactive,mul_zero]
  simp only [F,hi,ite_false,zero_mul]

end Species

end XXZ.Step68.Selected
